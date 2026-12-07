#!/usr/bin/env bash
# Full evaluator bootstrap; participants only need their problems/<id> package.
# Builds the pinned verification tools (comparator, lean4export, timer-kernel)
# and reports where the judge will find them. Idempotent.
# A problem whose lean-toolchain is one of toolchain.additional in
# evaluation/config.json is judged with a second tool set built for that Lean,
# under $TOOLS_DIR/<lean tag>/.
#
# Env:
#   TOOLS_DIR   where to clone/build comparator + lean4export (default: ../repro)
set -euo pipefail

PREPARE_DEPENDENCIES=1
case "${1:-}" in
  --tools-only) PREPARE_DEPENDENCIES=0; shift ;;
  --help|-h) echo "Usage: bash scripts/setup.sh [--tools-only]"; exit 0 ;;
esac
if [ "$#" -ne 0 ]; then
  echo "Unknown setup argument: $1" >&2
  exit 2
fi

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"   # lean-kernel-challenge/
CFG="$HERE/evaluation/config.json"
TOOLS_DIR="${TOOLS_DIR:-$(cd "$HERE/.." && pwd)/repro}"

jqget() { python3 -c "import json,sys;print(json.load(open('$CFG'))['toolchain']['$1'])"; }
COMPARATOR_REV="$(jqget comparator_rev)"
LEAN4EXPORT_REV="$(jqget lean4export_rev)"

command -v elan >/dev/null || { echo "ERROR: elan (Lean toolchain manager) not found. Install from https://github.com/leanprover/elan"; exit 1; }
command -v gtimeout >/dev/null || echo "WARN: gtimeout not found (macOS: brew install coreutils). Needed by the landrun/timeout shim path."

mkdir -p "$TOOLS_DIR"

clone_build() {
  local name="$1" url="$2" rev="$3" target="$4" patch="${5:-}"   # patch optional (set -u safe)
  # Optional: tool directory, Lean toolchain and a second patch, for an additional toolchain.
  local base="${6:-$TOOLS_DIR}" toolchain="${7:-}" patch2="${8:-}"
  local dir="$base/$name"
  if [ ! -d "$dir/.git" ]; then git clone "$url" "$dir"; fi
  ( cd "$dir"
    # Existing tool checkouts may predate a newly pinned revision. Fetch that exact
    # commit (only when it is not already local, so offline re-runs keep working),
    # then hard-reset so a previously applied patch cannot survive in the index or
    # worktree — `git apply` stages nothing, but an interrupted run or an older
    # `--3way` apply may have; `checkout -- .` restores from the index and would
    # keep it, breaking both same-pin re-runs and in-place upgrades.
    git cat-file -e "$rev^{commit}" 2>/dev/null || git fetch --quiet origin "$rev"
    git reset --hard --quiet
    git checkout --quiet "$rev"
    for p in "$patch" "$patch2"; do
      if [ -n "$p" ]; then
        echo "   applying $p"
        git apply "$HERE/$p" || { echo "ERROR: failed to apply $p"; exit 1; }
      fi
    done
    # Tool tags may lag the challenge toolchain (e.g. v4.33.0 tools on v4.33.1).
    # Build them with the challenge Lean so .olean headers match problem workspaces.
    if [ -n "$toolchain" ]; then
      printf '%s\n' "$toolchain" > lean-toolchain
      # The local-lean4export patch changes the dependency; let Lake write a new manifest.
      if [ -n "$patch2" ]; then rm -f lake-manifest.json; fi
    else
      cp "$HERE/lean-toolchain" lean-toolchain
    fi
    lake build "$target" )
}

echo "== building comparator @ $COMPARATOR_REV (+ emit-export patch) =="
# The Lean Kernel Challenge requires comparator to emit the exact export it verified,
# so the judge can time that immutable file (closes the comparator→timed-export TOCTOU).
clone_build comparator https://github.com/leanprover/comparator.git "$COMPARATOR_REV" comparator evaluation/patches/comparator-emit-export.patch
echo "== building lean4export @ $LEAN4EXPORT_REV =="
clone_build lean4export https://github.com/leanprover/lean4export.git "$LEAN4EXPORT_REV" lean4export

echo "== building timer-kernel =="
( cd "$HERE/evaluation/judge/timer-kernel" && lake build )

# Additional toolchains: the same three tools, built with that Lean. The external
# comparator and lean4export stopped at Lean 4.35/4.36, so lean4export takes a
# small compatibility patch, and comparator and the timer build against that
# patched checkout instead of fetching their own copy.
ADDITIONAL_TOOLCHAINS="$(python3 - "$CFG" <<'PY'
import json, sys
for item in json.load(open(sys.argv[1]))["toolchain"].get("additional", {}).values():
    print("\t".join((item["lean"], item["comparator_rev"], item["lean4export_rev"],
                     item.get("lean4export_patch", ""))))
PY
)"
while IFS="$(printf '\t')" read -r toolchain comparator_rev lean4export_rev lean4export_patch <&3; do
  [ -n "$toolchain" ] || continue
  tag="${toolchain##*:}"
  base="$TOOLS_DIR/$tag"
  mkdir -p "$base"
  echo "== [$tag] building lean4export @ $lean4export_rev =="
  clone_build lean4export https://github.com/leanprover/lean4export.git "$lean4export_rev" lean4export \
    "$lean4export_patch" "$base" "$toolchain"
  echo "== [$tag] building comparator @ $comparator_rev (+ emit-export patch) =="
  clone_build comparator https://github.com/leanprover/comparator.git "$comparator_rev" comparator \
    evaluation/patches/comparator-emit-export.patch "$base" "$toolchain" \
    evaluation/patches/comparator-local-lean4export.patch
  echo "== [$tag] building timer-kernel =="
  mkdir -p "$base/timer-kernel"
  cp "$HERE/evaluation/judge/timer-kernel/Main.lean" "$HERE/evaluation/judge/timer-kernel/timer_control.c" \
    "$base/timer-kernel/"
  python3 - "$HERE/evaluation/judge/timer-kernel/lakefile.lean" "$base/timer-kernel/lakefile.lean" <<'PY'
import re, sys
source = open(sys.argv[1], encoding="utf-8").read()
local, count = re.subn(r'require lean4export from git\s*\n\s*"[^"]+" @\s*\n\s*"[0-9a-f]{40}"',
                       'require lean4export from "../lean4export"', source)
if count != 1:
    sys.exit("timer-kernel lakefile: lean4export requirement not found")
open(sys.argv[2], "w", encoding="utf-8").write(local)
PY
  printf '%s\n' "$toolchain" > "$base/timer-kernel/lean-toolchain"
  ( cd "$base/timer-kernel" && rm -f lake-manifest.json && lake build )
done 3<<<"$ADDITIONAL_TOOLCHAINS"

if [ "$PREPARE_DEPENDENCIES" -eq 1 ]; then
  echo "== preparing pinned problem dependency closures =="
  python3 "$HERE/scripts/prepare_problem_dependencies.py"
fi

cat <<EOF

Setup complete. Point the judge at the tools with:
  export COMPARATOR_BIN=$TOOLS_DIR/comparator/.lake/build/bin/comparator
  export LEAN4EXPORT_BIN=$TOOLS_DIR/lean4export/.lake/build/bin
  export TIMER_BIN=$HERE/evaluation/judge/timer-kernel/.lake/build/bin/kernel
  export TOOLS_DIR=$TOOLS_DIR    # tools for additional toolchains: \$TOOLS_DIR/<lean tag>/
(Defaults already resolve to $TOOLS_DIR when it is the sibling 'repro/' dir.)
EOF
if [ "$PREPARE_DEPENDENCIES" -eq 1 ]; then
  echo "Smoke test: python3 scripts/run_harness.py --quick --only keccak256"
fi
