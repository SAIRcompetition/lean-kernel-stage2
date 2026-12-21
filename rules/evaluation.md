# Stage 2 — Evaluation

## Rules

- **R1 — Format.** Submit only `Submission.lean`; do not modify fixed workspace files.
  Submitted code must be human-readable. Compressed data and bytecode are not allowed.
- **R2 — Computation.** Use only locked dependencies. In computation problems, use a total implementation
  that kernel-reduces to its output literal. `partial` and `unsafe` are prohibited.
  Precomputed answer lookup tables and hardcoded input-specific answers are
  discouraged, whether stored as data or encoded in conditional branches.
  Stage 1 results showed that methods using precomputed lookup tables
  generalize poorly.
- **R3 — Correctness.** In computation problems, prove `∀ n, impl n = spec n` in Lean;
  passing tests is not enough. In proof problems, prove `Statement`.
- **R4 — Proof restrictions.** `sorry`, `admit`, `native_decide`, and unapproved
  axioms cause rejection.
- **R5 — Ranking.** In computation problems, only computation instruction counts
  affect rank. In proof problems, only the instruction count of checking the proof
  affects rank.

All submissions must satisfy the [resource limits](#environment).

## Specification and implementation

In a computation problem, the judge checks `impl_correct : ∀ n, impl n = spec n`
for every natural-number input, not just test cases. `impl` must also be total and
kernel-reducible to an output literal under [R2 and R3](#rules).
The specification fixes the result, not the algorithm; the evaluator measures
`impl`.

In a proof problem, the judge checks `main : Statement` against the fixed
statement in `Spec.lean`; the evaluator measures the proof.

## Evaluation process

For a **computation problem**:

1. **Build and verify correctness.** Check the file, locked interface, permitted
   axioms, and universal proof. Only a pass is **Accepted**.
2. **Replay verification.** Replay the verified definitions and proof three times.
   Report the median instruction count as **correctness replay — verification only**.
   All three must finish; their counts do not affect ranking.
3. **Prepare each case.** For official input `n` and exact output `v`, generate,
   kernel-check, and export `impl n = v` against the frozen compiled submission,
   without re-elaborating contestant source. Check its binding to the verified
   implementation, input, and target, then its axioms.
4. **Measure computation.** In three separate processes, count only the target
   declaration's kernel check, which reduces `impl n` and compares it with `v`.
5. **Report and rank.** Report each selected case's outcome and median
   **computation replay** count. Rank complete passes by the sum `T` of these
   medians, lowest first; equal totals tie.

Audits and replays use the same immutable export. The generated `Eq.refl v`
forces the kernel to reduce `impl n` to `v` during preparation and each replay;
a contestant-supplied single-answer proof cannot replace it.

For a **proof problem**, which has no test cases:

1. **Build and verify correctness.** Check the file, locked interface, permitted
   axioms, and proof of `Statement`. Only a pass is **Accepted**.
2. **Replay and rank.** Replay the checked export three times: the complete
   closure of `main` plus a small fixed set of core declarations that every
   submission shares. All three must finish. Rank by the median instruction
   count `P`, lowest first; equal values tie.

## Leaderboards

A computation problem has two leaderboards and a proof problem has one. The
**real-time leaderboard** uses the input sizes given on the problem page. The
**extended leaderboard** uses larger inputs to evaluate generalization. It is
evaluated after the submission deadline. Its input sizes are not published
before the deadline, so teams cannot optimize for a specific input range. Both
leaderboards count. See [Scoring](problems/README.md#scoring).

Standings during the stage are provisional and are published in daily editions.
Each edition freezes its scope at 00:00 UTC: for every team and problem, the
latest formal entry accepted before that instant (an entry at exactly 00:00 UTC
belongs to the next edition).
The edition is labeled by that UTC date and publishes at 08:00 UTC once every
entry in scope has a terminal outcome. If it is not complete by then, the
previous complete edition stays up with a delay notice; partial results are never
shown. Only rankable results appear: a rejected or unscored entry has no row and
does not restore an older submission. Final evaluation runs separately after the
deadline.

## Environment

Lean and Mathlib are currently pinned to **<!-- c:toolchain.lean lean_version -->4.37.0<!-- /c -->**. Lean
is updated continuously. If a new version is released during the stage and an
upgrade is needed, we will upgrade to the latest Lean version. Final evaluation
may use a newer Lean version.

Official evaluation runs on a Linux host in an Ubuntu <!-- c:environment.ubuntu -->24.04<!-- /c --> container.
Each evaluation job gets <!-- c:sandbox.cpus -->2<!-- /c --> CPUs. Each problem has a provisional memory
limit of <!-- c:derived.memory_mb.all gib -->4 GiB<!-- /c -->, with no extra swap. Scores are kernel instruction
counts.

## Local quick start

Install Python 3.9+, Git, [elan](https://github.com/leanprover/elan), and a C/C++
toolchain; on macOS, GNU coreutils. From the repository root:

```bash
bash evaluation/setup.sh --problem keccak256
python3 evaluation/run.py --problem keccak256
```

Replace `keccak256` with your problem ID. For a computation problem this checks
correctness and kernel computation for `problems/<id>/Submission.lean` on the
**full unseeded public plan** (the real-time leaderboard's sizes), with one
wall-time measurement per case. For a
proof problem it checks the proof and replays it once; the starter's `sorry` is
rejected, so pass a complete proof with `--submission` (for example
`examples/<id>/Submission.lean`, with `--timeout 300` for a slow proof). Neither
gives official PMU counts, isolation, or rankings.

See the [local evaluator guide](../evaluation/README.md) for custom submissions,
timeouts, and results, or [maintainer deployment](../evaluation/maintainers.md)
for official-host setup. Evaluation is optional in the
[participant workflow](problems/README.md#quick-start).
