#!/usr/bin/env python3
"""Keep the Markdown guides in sync with the machine-readable constants.

Sources of truth:

* ``evaluation/config.json`` — judge budgets, submission size, sandbox
  resources, toolchain and tool pins;
* ``evaluation/problems/<id>/config.json`` — per-problem memory and groups;
* ``Dockerfile`` and ``scripts/run_isolated.sh`` — the container's Ubuntu
  release and process limit, which those two files hardcode.

Every value quoted by a guide sits between markers on one line::

    <!-- c:KEY[ FORMAT] -->quoted text<!-- /c -->

``KEY`` is a dotted path into the namespace printed by ``--list``; ``FORMAT``
selects the spelling (``comma``, ``words``, ``gib`` ...).  Markers never
contain ``|`` (GFM tables split cells on it), never sit inside code spans or
fenced blocks (HTML is literal text there), and never start a line (CommonMark
turns such a line into an HTML block); ``--check`` rejects all four.  A passage that must contain
such text (the fenced deadline formula) is generated whole between block
markers on their own lines::

    <!-- c:block NAME -->
    ...generated lines...
    <!-- /c -->

Without options the script rewrites the quoted text in place; ``--check``
only reports drift and exits 1.  Both modes also assert the pins that cannot
read JSON: the Dockerfile, ``scripts/run_isolated.sh``, ``judge.py`` and the
``lean-toolchain`` files.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
from pathlib import Path
import re
import sys

from problem_layout import EVALUATION_PROBLEMS


ROOT = Path(__file__).resolve().parents[1]
INLINE = re.compile(r"<!-- c:([^\s>]+)(?: (\w+))? -->(.*?)<!-- /c -->")
BLOCK = re.compile(r"(<!-- c:block (\w+) -->\n)(.*?)(\n<!-- /c -->)", re.DOTALL)
SKIP_DIRS = {".git", ".lake", "results", "repro", "prebuilt-tools", "__pycache__"}
WORDS = ("zero one two three four five six seven eight nine ten eleven twelve "
         "thirteen fourteen fifteen sixteen seventeen eighteen nineteen twenty").split()


# --------------------------------------------------------------------- formats
def _or_list(values, suffix_each: str, suffix_all: str) -> str:
    items = [f"{v}{suffix_each}" for v in values]
    if len(items) > 2:
        items[-1] = "or " + items[-1]
        return ", ".join(items) + suffix_all
    return " or ".join(items) + suffix_all


def format_value(value, fmt: str | None) -> str:
    fmt = fmt or "plain"
    if fmt == "plain":
        return str(value)
    if fmt == "comma":
        return f"{value:,}"
    if fmt == "words":
        return WORDS[value]
    if fmt == "percent":
        return f"{round(value * 100):d}%"
    if fmt == "s":
        return f"{value} s"
    if fmt == "seconds":
        return f"{value} seconds"
    if fmt == "duration":
        hours, rest = divmod(value, 3600)
        minutes, seconds = divmod(rest, 60)
        parts = [f"{hours} h"] if hours else []
        parts += [f"{minutes} min"] if minutes else []
        parts += [f"{seconds} s"] if seconds or not parts else []
        return " ".join(parts)
    if fmt == "mib":  # bytes
        return f"{value // 1_048_576} MiB"
    if fmt == "mib_gib":  # MiB
        return f"{value} MiB ({value // 1024} GiB)"
    if fmt == "gib":  # MiB
        return f"{value // 1024} GiB"
    if fmt == "pow2code":
        exponent = value.bit_length() - 1
        if 1 << exponent != value:
            raise ValueError(f"{value} is not a power of two")
        return f"`2^{exponent}`"
    if fmt == "or_list_s":  # 30, 60, or 120 s
        return _or_list(value, "", " s")
    if fmt == "or_list_second":  # 30-, 60-, or 120-second
        return _or_list(value, "-", "second")
    if fmt == "date_long":
        date = dt.date.fromisoformat(value)
        return f"{date:%B} {date.day}, {date.year}"
    if fmt == "lean_version":  # leanprover/lean4:v4.37.0 -> 4.37.0
        return value.rsplit(":v", 1)[1]
    if fmt == "lean_release":  # the same, without a release-candidate suffix
        return value.rsplit(":v", 1)[1].split("-", 1)[0]
    if fmt == "lean_tag":  # -> v4.37.0
        return value.rsplit(":", 1)[1]
    if fmt == "code7":  # `3927ad3`
        return f"`{value[:7]}`"
    raise KeyError(f"unknown format: {fmt}")


# ------------------------------------------------------------------- namespace
def container_environment(root: Path = ROOT) -> dict:
    """The Ubuntu release and process limit hardcoded by the image and the wrapper."""
    releases = set(re.findall(r"^FROM ubuntu:(\S+)", (root / "Dockerfile").read_text(), re.M))
    limit = re.search(r'^PIDS_LIMIT="\$\{JUDGE_PIDS_LIMIT:-(\d+)\}"',
                      (root / "scripts/run_isolated.sh").read_text(), re.M)
    if len(releases) != 1 or limit is None:
        raise ValueError("cannot read one Ubuntu release from Dockerfile and the process "
                         "limit from scripts/run_isolated.sh")
    return {"ubuntu": releases.pop(), "pids_limit": int(limit.group(1))}


def load_namespace(root: Path = ROOT) -> dict:
    config = json.loads((root / "evaluation" / "config.json").read_text())
    problems = {}
    for path in sorted((root / "evaluation" / "problems").glob("*/config.json")):
        problems[path.parent.name] = json.loads(path.read_text())["evaluation"]
    judge = config["judge"]

    def stage_total(problem: str) -> int:
        """Named-stage total from the maintainer guide's formula."""
        per_case = sum(
            group["sampling"]["count"]
            * (judge["case_build_export_timeout_seconds"]
               + judge["case_audit_timeout_seconds"]
               + judge["timing_reps"] * group["limits"]["timeout_seconds"])
            for group in problems[problem].get("groups", []))
        return (judge["comparator_timeout_seconds"] + judge["audit_timeout_seconds"]
                + judge["timing_reps"] * judge["correctness_replay_timeout_seconds"] + per_case)

    memories = {policy["memory_mb"] for policy in problems.values()}
    if len(memories) != 1:
        raise ValueError("the problems no longer share one memory limit; "
                         "reword the guides before changing this script")
    namespace = {
        "judge": judge,
        "sandbox": config["sandbox"],
        "toolchain": config["toolchain"],
        "problems": problems,
        "environment": container_environment(root),
        "derived": {
            "stage_total": {name: stage_total(name) for name in problems},
            "case_count": {name: sum(g["sampling"]["count"] for g in policy.get("groups", []))
                           for name, policy in problems.items()},
            "target_replay_limits": sorted({g["limits"]["timeout_seconds"]
                                            for policy in problems.values()
                                            for g in policy.get("groups", [])}),
            "memory_mb": {"all": next(iter(memories))},
        },
    }
    return namespace


def deadline_formula(namespace: dict) -> str:
    """The fenced named-stage formula in the maintainer guide."""
    judge = namespace["judge"]
    reps = judge["timing_reps"]
    return (
        "```text\n"
        f"{judge['comparator_timeout_seconds']} comparator + {judge['audit_timeout_seconds']} "
        f"correctness audit + {reps} × {judge['correctness_replay_timeout_seconds']} correctness replay\n"
        f"+ sum_over_cases({judge['case_build_export_timeout_seconds']} shared build/export + "
        f"{judge['case_audit_timeout_seconds']} shared case audits + {reps} × group_target_limit)\n"
        "```")


#: Block-marker generators by name.
GENERATORS = {"deadline_formula": deadline_formula}


def lookup(namespace: dict, key: str):
    node = namespace
    for part in key.split("."):
        node = node[int(part)] if isinstance(node, list) else node[part]
    return node


def flatten(node, prefix: str = ""):
    if isinstance(node, dict):
        for key, value in node.items():
            yield from flatten(value, f"{prefix}{key}.")
    elif isinstance(node, list) and node and isinstance(node[0], dict):
        for index, value in enumerate(node):
            yield from flatten(value, f"{prefix}{index}.")
    else:
        yield prefix[:-1], node


# ------------------------------------------------------------------ pins in code
def _expect(text: str, needle: str, where: str, what: str, problems: list[str]) -> None:
    if needle not in text:
        problems.append(f"{where}: {what} (expected {needle!r})")


def check_pins(namespace: dict, root: Path = ROOT) -> list[str]:
    problems: list[str] = []
    toolchain = namespace["toolchain"]["lean"]
    tag = format_value(toolchain, "lean_tag")
    sandbox = namespace["sandbox"]

    _expect((root / "evaluation/judge/judge.py").read_text(),
            f'CHECKER_ID = f"official-kernel-replay {tag} ', "evaluation/judge/judge.py",
            "CHECKER_ID must name the toolchain from evaluation/config.json", problems)
    dockerfile = (root / "Dockerfile").read_text()
    _expect(dockerfile, f"ARG LEAN_TOOLCHAIN={toolchain}", "Dockerfile",
            "ARG LEAN_TOOLCHAIN must match toolchain.lean", problems)
    additional = [item["lean"] for item in namespace["toolchain"].get("additional", {}).values()]
    _expect(dockerfile, f'ARG ADDITIONAL_LEAN_TOOLCHAINS="{" ".join(additional)}"', "Dockerfile",
            "ARG ADDITIONAL_LEAN_TOOLCHAINS must list toolchain.additional", problems)
    ubuntu = namespace["environment"]["ubuntu"]
    if dockerfile.count(f"FROM ubuntu:{ubuntu}") != 2:
        problems.append(f"Dockerfile: both stages must use FROM ubuntu:{ubuntu}")
    wrapper = (root / "scripts/run_isolated.sh").read_text()
    for name, key, value in (("CPUS", "sandbox.cpus", sandbox["cpus"]),
                             ("PIDS_LIMIT", "environment.pids_limit", namespace["environment"]["pids_limit"])):
        _expect(wrapper, f'"${{JUDGE_{name}:-{value}}}"', "scripts/run_isolated.sh",
                f"default {name} must match {key}", problems)
        _expect(wrapper, f'[[ "${name}" == "{value}" ]]', "scripts/run_isolated.sh",
                f"official {name} assertion must match {key}", problems)
    for path in (root / "lean-toolchain", root / "evaluation/judge/timer-kernel/lean-toolchain"):
        if path.read_text().strip() != toolchain:
            problems.append(f"{path.relative_to(root)}: toolchain pin differs from toolchain.lean")
    # A problem pins toolchain.lean or one of toolchain.additional; its participant package
    # pins the same Lean as its evaluator directory.
    allowed = {toolchain, *additional}
    for path in sorted(root.glob("evaluation/problems/*/lean-toolchain")):
        if path.parent.name not in EVALUATION_PROBLEMS:
            continue  # a withdrawn problem that remains on disk is not checked
        pin = path.read_text().strip()
        if pin not in allowed:
            problems.append(f"{path.relative_to(root)}: toolchain pin is not listed in "
                            "evaluation/config.json")
        participant = root / "problems" / path.parent.name / "lean-toolchain"
        if not participant.is_file() or participant.read_text().strip() != pin:
            problems.append(f"{participant.relative_to(root)}: toolchain pin differs from "
                            f"{path.relative_to(root)}")
    return problems


# --------------------------------------------------------------------- markdown
def markdown_files(root: Path = ROOT) -> list[Path]:
    files = []
    for path in root.rglob("*.md"):
        if not SKIP_DIRS.intersection(path.relative_to(root).parts):
            files.append(path)
    return sorted(files)


def _in_code_span(text: str, position: int) -> bool:
    """True when ``position`` sits inside a backtick span on its line."""
    line_start = text.rfind("\n", 0, position) + 1
    return text.count("`", line_start, position) % 2 == 1


def placement_errors(namespace: dict, relative, text: str) -> list[str]:
    """Marker placements that Markdown would render literally or as an HTML block."""
    errors: list[str] = []
    block_spans = [(m.start(), m.end()) for m in BLOCK.finditer(text)]
    opened = {m.start() for m in INLINE.finditer(text)} | {start for start, _ in block_spans}
    in_fence = False
    offset = 0
    for number, line in enumerate(text.split("\n"), 1):
        inside_block = any(start <= offset < end for start, end in block_spans)
        stripped = line.lstrip()
        if stripped.startswith("```") and not inside_block:
            in_fence = not in_fence
        for column in (m.start() for m in re.finditer(r"<!-- c:", line)):
            where = f"{relative}:{number}"
            marker = INLINE.match(line, column)
            if _in_code_span(line, column):
                # A literal mention of the syntax in prose is fine; a real key is not.
                try:
                    marker and lookup(namespace, marker.group(1))
                except (KeyError, IndexError, ValueError):
                    continue
                if marker:
                    errors.append(f"{where}: marker inside a code span renders literally")
                continue
            head = line[column:line.find("-->", column) if line.find("-->", column) > 0 else len(line)]
            if in_fence and not inside_block:
                errors.append(f"{where}: marker inside a fenced block renders literally")
            elif "|" in head:
                errors.append(f"{where}: '|' inside a marker splits GFM table cells")
            elif offset + column not in opened:
                errors.append(f"{where}: marker is not closed on the same line or names no generator")
            elif column == len(line) - len(stripped) and not stripped.startswith("<!-- c:block "):
                errors.append(f"{where}: inline marker at the start of a line becomes an HTML block; "
                              "put a word before it")
        offset += len(line) + 1
    return errors


def synchronize(namespace: dict, root: Path = ROOT, *, check: bool = False) -> tuple[list[str], list[str], int]:
    """Return (drift messages, placement errors, number of marked sites)."""
    drift: list[str] = []
    placement: list[str] = []
    sites = 0
    for path in markdown_files(root):
        text = path.read_text()
        relative = path.relative_to(root)
        errors = placement_errors(namespace, relative, text)
        if errors:
            placement.extend(errors)
            continue

        def replace(match: re.Match) -> str:
            nonlocal sites
            if _in_code_span(text, match.start()):
                return match.group(0)  # a literal mention of the syntax
            sites += 1
            key, fmt, current = match.groups()
            wanted = format_value(lookup(namespace, key), fmt)
            if wanted != current:
                line = text.count("\n", 0, match.start()) + 1
                drift.append(f"{relative}:{line}: {key}: guide has {current!r}, constants give {wanted!r}")
            return f"<!-- c:{key}{' ' + fmt if fmt else ''} -->{wanted}<!-- /c -->"

        inlined = INLINE.sub(replace, text)

        def replace_block(match: re.Match) -> str:
            nonlocal sites
            sites += 1
            head, name, current, tail = match.groups()
            wanted = GENERATORS[name](namespace)
            if wanted != current:
                line = inlined.count("\n", 0, match.start()) + 1
                drift.append(f"{relative}:{line}: block {name}: generated passage differs from its sources")
            return f"{head}{wanted}{tail}"

        updated = BLOCK.sub(replace_block, inlined)
        if updated != text and not check:
            path.write_text(updated)
    return drift, placement, sites


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true", help="report drift without writing anything")
    parser.add_argument("--list", action="store_true", help="print every key and value, then exit")
    args = parser.parse_args(argv)
    try:
        namespace = load_namespace()
        if args.list:
            for key, value in flatten(namespace):
                print(f"{key} = {value!r}")
            return 0
        drift, placement, sites = synchronize(namespace, check=args.check)
        pins = check_pins(namespace)
    except (OSError, ValueError, KeyError, IndexError, json.JSONDecodeError) as exc:
        print(f"sync_constants: {exc}", file=sys.stderr)
        return 1
    for message in drift:
        print(("rewrote " if not args.check else "drift   ") + message)
    for message in placement:
        print("marker  " + message)
    for message in pins:
        print("pin     " + message)
    if pins or placement or (drift and args.check):
        return 1
    if args.check:
        print(f"Guides match the constants at {sites} marked sites; code pins agree.")
    else:
        print(f"Rewrote {len(drift)} of {sites} marked sites; code pins agree.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
