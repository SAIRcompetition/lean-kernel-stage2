# Stage 2 — Evaluation

See [Problems and Scoring](problems/README.md#scoring) for test plans and ranking,
and the [maintainer guide](../evaluation/maintainers.md) for deployment.

## Specification and implementation

In a computation problem, the judge checks `impl_correct : ∀ n, impl n = spec n`
for every natural-number input, not just test cases. `impl` must also be total and
kernel-reducible to an output literal under [R2 and R3](overview.md#rules).
The specification fixes the result, not the algorithm; the evaluator measures
`impl`. For example, the [Keccak-256 example](../examples/keccak256/Submission.lean)
keeps the 25 lanes in a structure instead of the specification's list.

In a proof problem, the judge checks `main : Statement` against the fixed
statement in `Spec.lean`; the evaluator measures the proof.

## Evaluation process

1. **Build and verify correctness.** Check the file, locked interface, permitted
   axioms, and universal proof. Only a pass is **Accepted**.
2. **Replay verification.** Replay the verified definitions and proof three times.
   Report the median instruction count as **correctness replay**. All three must
   finish. In a computation problem it is verification only and does not affect
   ranking; in a proof problem it is the score (below).
3. **Prepare each case.** For official input `n` and exact output `v`, generate,
   kernel-check, and export `impl n = v` against the frozen compiled submission,
   without re-elaborating contestant source. Check its binding to the verified
   implementation, input, and target, then its axioms.
4. **Measure computation.** In three separate processes, count only the target
   declaration's kernel check, which reduces `impl n` and compares it with `v`.
5. **Report and rank.** Report each selected case's outcome and median
   **computation replay** count. Rank complete passes by the sum `T` of these
   medians, lowest first; equal totals tie.

Steps 3–5 apply to the computation problem. A proof problem has no cases:
step 2's replay of the checked export (the complete closure of `main` plus a
small fixed set of core declarations that every submission shares) is the score
`P`, ranked lowest first; equal values tie.

Audits and replays use the same immutable export. The generated `Eq.refl v`
forces the kernel to reduce `impl n` to `v` during preparation and each replay;
a contestant-supplied single-answer proof cannot replace it.

**Verdicts:** `accepted` means correctness passed, but failed cases or incomplete
verification leave it unranked. `rejected` means validation, correctness, or a
rule failed; `retry` requires another attempt; `error` requires organizer review.
Infrastructure failures are not contestant performance failures.

Check and case limits are independent:

- The correctness comparator gets <!-- c:judge.comparator_timeout_seconds seconds -->600 seconds<!-- /c -->, its axiom audit <!-- c:judge.audit_timeout_seconds seconds -->60 seconds<!-- /c -->, and
  each correctness replay <!-- c:judge.correctness_replay_timeout_seconds seconds -->300 seconds<!-- /c -->.
  Each target replay gets its group's <!-- c:derived.target_replay_limits or_list_second -->30-, 60-, or 120-second<!-- /c --> limit.
  All replay limits apply per repetition. Build/export share <!-- c:judge.case_build_export_timeout_seconds seconds -->600 seconds<!-- /c --> per case;
  binding/axiom audits share a separate <!-- c:judge.case_audit_timeout_seconds seconds -->300 seconds<!-- /c --> per case,
  with the axiom audit receiving the remainder.
- Comparator timeout fails correctness; correctness-audit timeout is an
  infrastructure error. Correctness-replay timeout leaves an Accepted entry
  unranked (in a proof problem this is the scored replay).
- An attested comparator or correctness-audit memory kill rejects. The same in
  correctness replay leaves the entry Accepted but unranked; in case
  build/export, case axiom audit, or target replay it marks that case
  `resource-limit`. Memory classification requires an increased cgroup OOM
  counter, not SIGKILL alone.
- Export binding must finish before timing. Failure, timeout, or memory exhaustion
  stops the run with `error` for review and re-evaluation; an unfinished check
  does not prove implementation change.
- Later cases continue after a case failure. Fatal evaluator failures require
  review and re-evaluation, with unattempted cases recorded as such. Timeout
  alone does not establish a reducibility violation.

A cohort fixes inputs, seed commitment and answers (computation problems only),
specification, dependencies,
ranking, repetitions, budgets, resources, toolchain, executor, and measurement
boundaries. Changes require a new cohort and full rescore; never mix cohorts or
metrics. Official runs use a secret `PERF_SEED`, rotated per cohort and passed
once through judge stdin, never to contestant-controlled Lean processes.
Unseeded runs are for local development.

Overall deadlines must cover all stage budgets, setup, reference preparation,
and overhead without shortening or omitting cases. Budget changes require a
rebuilt image and aligned platform consumers; see the
[maintainer guide](../evaluation/maintainers.md#stage-budgets-and-task-deadlines).
These limits do not imply hosted adoption or guarantee every valid proof finishes.

## Environment

The current evaluation Lean version is **<!-- c:toolchain.additional.frontier.lean lean_version -->4.37.0-rc1<!-- /c -->**. Each problem is built,
checked and measured with the verification tools built for its own Lean. Lean
is updated continuously. If a new version is released during the stage and an
upgrade is needed, we will upgrade to the latest Lean version. Final evaluation
uses the latest Lean version at that time.

| Component | Configuration |
| --- | --- |
| Lean | **<!-- c:toolchain.lean lean_version -->4.33.1<!-- /c -->** for keccak256, shannon, bft and birthday; **<!-- c:toolchain.additional.frontier.lean lean_version -->4.37.0-rc1<!-- /c -->** for shamir-bgw, ggm and ot-complete |
| Libraries | Mathlib pinned **<!-- c:toolchain.lean lean_tag -->v4.33.1<!-- /c -->** for bft and birthday (birthday also pins VCVio); cslib-frontier, with CSLib and Mathlib **<!-- c:toolchain.additional.frontier.lean lean_tag -->v4.37.0-rc1<!-- /c -->**, for shamir-bgw, ggm and ot-complete; core Lean for the other two |
| Official OS / metric | Linux PMU host with cgroup v2 and Landlock; Ubuntu <!-- c:environment.ubuntu -->24.04<!-- /c --> container; kernel instruction counts |
| CPU allocation | <!-- c:sandbox.cpus -->2<!-- /c --> CPUs per evaluation job |
| Memory | Provisional <!-- c:derived.memory_mb.all gib -->4 GiB<!-- /c --> for every problem; no extra swap |
| Process limit | <!-- c:environment.pids_limit -->512<!-- /c --> per container |
| Isolation | Non-root container, networking disabled, read-only submission files |
| Tools | Comparator <!-- c:toolchain.comparator_rev code7 -->`3927ad3`<!-- /c --> with the [emit-export patch](../evaluation/patches/comparator-emit-export.patch); lean4export <!-- c:toolchain.lean4export_rev code7 -->`15f6055`<!-- /c -->; Lean's `Lean.Replay`. For the problems on Lean <!-- c:toolchain.additional.frontier.lean lean_version -->4.37.0-rc1<!-- /c -->: comparator <!-- c:toolchain.additional.frontier.comparator_rev code7 -->`865edc1`<!-- /c --> with the same patch and the [local-lean4export patch](../evaluation/patches/comparator-local-lean4export.patch); lean4export <!-- c:toolchain.additional.frontier.lean4export_rev code7 -->`26cd00e`<!-- /c --> with the [Lean 4.37 patch](../evaluation/patches/lean4export-lean-v4.37.patch) |

**The official CPU model and full hardware specification are not yet published.**
Production-host validation is pending. The wrapper verifies memory and swap
against the fixed problem configuration and records the host identity.
Attempting to escape the environment or exploit the judge leads to disqualification.

[Tool pins](../evaluation/config.json) and dependency locks fix the software.
Official timing uses in-container `local-v2`, `kernel-replay-v2`,
`full-closure-replay-v1` correctness, `target-declaration-replay-v1`
computation, and a recorded target-proof encoding. Remote `KTP/3` is
non-official validation bound to the problem memory limit.

## Local quick start

Install Python 3.9+, Git, [elan](https://github.com/leanprover/elan), and a C/C++
toolchain; on macOS, GNU coreutils. From the repository root:

```bash
bash evaluation/setup.sh --problem keccak256
python3 evaluation/run.py --problem keccak256
```

Replace `keccak256` with your problem ID. For a computation problem this checks
correctness and kernel computation for `problems/<id>/Submission.lean` on the
**full unseeded public plan**, with one wall-time measurement per case. For a
proof problem it checks the proof and replays it once; the starter's `sorry` is
rejected, so pass a complete proof with `--submission` (for example
`examples/<id>/Submission.lean`, with `--timeout 300` for a slow proof). Neither
gives official PMU counts, isolation, or rankings.

See the [local evaluator guide](../evaluation/README.md) for custom submissions,
timeouts, and results, or [maintainer deployment](../evaluation/maintainers.md)
for official-host setup. Evaluation is optional in the
[participant workflow](problems/README.md#quick-start).
