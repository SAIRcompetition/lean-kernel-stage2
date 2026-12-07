# Lean Kernel Challenge

*A multi-stage competition on improving the performance of verified computation
in the Lean 4 kernel.*

## Co-organizers

The Lean Kernel Challenge is co-organized by (in alphabetical order by surname):

- Joachim Breitner
- Leonardo de Moura
- Kim Morrison
- Terence Tao

The co-organizing institutions are [Lean FRO](https://lean-fro.org/) and the
[SAIR Foundation](https://sair.foundation/).

<p align="center">
  <a href="https://lean-fro.org/"><img src="assets/lean-fro-logo.svg" alt="Lean FRO" width="260"></a>
  &nbsp;&nbsp;&nbsp;&nbsp;
  <a href="https://sair.foundation/"><img src="assets/sair-foundation-logo.png" alt="SAIR Foundation" width="260"></a>
</p>

## Background

The Lean Kernel Challenge brings the community together to develop faster algorithms
and better representations for verified computation. Through these collective
contributions, the competition aims to support Lean's development and benefit
Lean users worldwide.

Verified computation uses the Lean kernel to check computational results as part
of a proof. Stage 1 is the first, experimental stage of the series, beginning with
fundamental problems. Later stages will cover a broader range of mathematical and
scientific fields and more complex problems.

Stage 2 focuses on cryptography. Frontier AI labs have recently made progress in
cryptography. This brings potential risks to information security. Formal
verification in cryptography is still thin compared with other areas of
mathematics and computer science. There is also a lot of room to optimize how
the Lean kernel checks proofs and computations in this field. Stage 2 is
designed around this.

The Lean Kernel Challenge is inspired by the
[Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena), and we thank
its contributors. Lean Kernel Arena benchmarks alternative Lean proof checkers;
the Lean Kernel Challenge focuses on algorithms and representations for verified
computation, beginning in Stage 1 with fixed tasks evaluated by a fixed Lean kernel.

## Problems

Stage 2 has seven problems, each with a fixed Lean specification: one
**computation problem** and six **proof problems**. See
[Problems and Scoring](problems/README.md) for the problem statements,
submission format, and scoring. We welcome the community to supply
problems; see [Problem Suggestions](problem-suggestion.md).

## Submission

For each problem, submit one **`Submission.lean`** file. See the
[submission requirements](problems/README.md#submission) and the
[quick start](../README.md#quick-start).

You may update formal submissions before the cutoff. For each team and problem,
the latest formal entry by recorded submission time is selected, not the best result.
Rejected, unscored, or failed entries do not restore older submissions;
post-deadline entries cannot replace the selection.

## Rules

- **R1 — Format.** Submit only `Submission.lean`; do not modify fixed workspace files.
  Submitted code must be human-readable. Compressed data and bytecode are not allowed.
- **R2 — Computation.** Use only locked dependencies. In computation problems, use a total implementation
  that kernel-reduces to its output literal. `partial` and `unsafe` are prohibited.
  Precomputed answer lookup tables and hardcoded input-specific answers are
  prohibited, whether stored as data or encoded in conditional branches.
- **R3 — Correctness.** In computation problems, prove `∀ n, impl n = spec n` in Lean;
  passing tests is not enough. In proof problems, prove `Statement`.
- **R4 — Proof restrictions.** `sorry`, `admit`, `native_decide`, and unapproved
  axioms cause rejection.
- **R5 — Ranking.** In computation problems, only computation instruction counts
  affect rank. In proof problems, only the instruction count of checking the proof
  affects rank.

The challenge seeks faster algorithms, better representations, and cheaper proofs
for verified computation in the Lean kernel. Submissions that violate this purpose, including
attempts to obtain scores through precomputed answers or manipulation of the
evaluation process, are prohibited. All submissions must satisfy the
[resource limits](evaluation.md#evaluation-process).
Inputs follow each problem's published policy.

## Evaluation

A submission is **Accepted** when its interface, proof, and axiom checks
pass. Each problem has its own leaderboard, ranked by kernel instruction count,
lowest first. See [Scoring](problems/README.md#scoring).

Daily standings are provisional and not real-time. Each edition freezes its
scope at 00:00 UTC: for every team and problem, the latest formal entry accepted
before that instant (an entry at exactly 00:00 UTC belongs to the next edition).
The edition is labeled by that UTC date and publishes at 08:00 UTC once every
entry in scope has a terminal outcome. If it is not complete by then, the
previous complete edition stays up with a delay notice; partial results are never
shown. Only rankable results appear: a rejected or unscored entry has no row and
does not restore an older submission. Final evaluation runs separately after the
deadline. See [Evaluation](evaluation.md) for measurement,
environment, limits, and local setup. Official use requires
[deployment and host validation](../evaluation/maintainers.md);
local wall-time results are not official rankings.

## Key Dates

- Stage 2 pre-launch; registration, team formation, and problem suggestions open: **December 11, 2026**
- Problem suggestions close; Stage 2 official launch, submissions open: **January 5, 2027**
- Stage 2 submission deadline: **March 14, 2027, 23:59 AoE (UTC−12)**

## Registration & Teams

Register individually or as a team on [SAIR](https://competition.sair.foundation/).
Participants must have a SAIR account, complete the required profile information,
and agree to the SAIR competition terms before registering for Stage 2.

## Official Repository & Playground

The official repository is
[SAIRcompetition/lean-kernel-stage2](https://github.com/SAIRcompetition/lean-kernel-stage2).
The SAIR Playground and submission system open together on
[SAIR](https://competition.sair.foundation/) at the Stage 2 official launch.
Playground runs and edits do not constitute or replace a formal submission.

Playground Standard mode allows **2 runs per day**, resetting at 00:00 UTC.
Before launch, organizers will clarify whether this limit applies per team or
per team/problem, whether formal submissions share the Standard allowance, and
how failures or cancellations affect usage.

## Team Participation and Anti-Cheating Policy

- Each individual or organization can participate in only one team.
- Teams must register members and sponsors in advance.
- If coordinated cheating is detected (including sockpuppet teams), all related teams will be disqualified.

## Experimental Status

Stage 2 of the Lean Kernel Challenge is experimental. Participants are
responsible for any computing costs they incur while developing, testing,
submitting, or otherwise participating in Stage 2. The co-organizers do not
reimburse these costs.

## Community Feedback

Community feedback and contributions are welcome. Join the
[SAIR Foundation Zulip community](https://zulip.sair.foundation/) for discussion
and collaboration.
