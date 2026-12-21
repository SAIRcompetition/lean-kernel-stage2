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
of a proof. Stage 1 began with fundamental computational problems.

Stage 2 includes nine initial problems and problems supplied by the community.
See [Problem Suggestions](problem-suggestion.md). The initial problems include
more problems in cryptography. Cryptography is important for information
security, but formal verification in this field is still thin.

The Lean Kernel Challenge is inspired by the
[Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena), and we thank
its contributors. Lean Kernel Arena benchmarks alternative Lean proof checkers;
the Lean Kernel Challenge focuses on algorithms and representations for verified
computation.

## Key Dates

- Stage 2 official launch. Registration, team formation, problem suggestions, and submissions for the initial problems open: **December 21, 2026**
- Real-time leaderboard starts updating and SAIR Playground opens: **December 24, 2026**
- Problem suggestions close: **January 15, 2027**
- Submissions open for Community Problems: **January 20, 2027**
- Stage 2 submission deadline: **March 20, 2027, 23:59 AoE (UTC−12)**

The community problems are chosen from the suggestions and published by
January 20, 2027, which leaves two months to work on every problem.

## Problems

Stage 2 has nine initial problems, each with a fixed Lean specification: four
computation problems and five proof problems. See
[Problems and Scoring](problems/README.md) for the problem statements,
submission format, and scoring.

The community can suggest both computation problems and proof problems. See
[Problem Suggestions](problem-suggestion.md).

## Submission

For each problem, submit one `Submission.lean` file. See the
[submission requirements](problems/README.md#submission) and the
[quick start](../README.md#quick-start).

You may update your submissions before the submission deadline. For each team and
problem, the latest formal entry by recorded submission time is selected, not the best result.
Rejected, unscored, or failed entries do not restore older submissions;
post-deadline entries cannot replace the selection.

## Rules

The challenge seeks faster algorithms, better representations, and cheaper proofs
for verified computation in the Lean kernel. Submissions that violate this purpose, including
attempts to obtain scores through manipulation of the evaluation process, are
prohibited.

Submit only `Submission.lean`. Prove correctness in Lean. Passing tests is not
enough. Only kernel instruction counts affect rank. See
[Rules](evaluation.md#rules) for the full rules.

## Evaluation

A submission is accepted when its interface, proof, and axiom checks pass.
Leaderboards rank by kernel instruction count, lowest first. A computation
problem has two leaderboards, real-time and extended, and a proof problem has
one. Both leaderboards count. See [Evaluation](evaluation.md) for the process,
environment, and local setup.

## Registration & Teams

Register individually or as a team on [SAIR](https://competition.sair.foundation/).
Participants must have a SAIR account, complete the required profile information,
and agree to the SAIR competition terms before registering for Stage 2.

## Open Math OS

We encourage teams to apply for and use
[Open Math OS](https://www.openmathmodel.org/). Teams can use its open models
to take part in the competition. Open Math OS comes with a computing cloud that
runs 24/7, with Lean 4.37.0 preinstalled. We also encourage teams to share with
the community their experience of using Open Math OS in this competition.

## Official Repository & Playground

The official repository is
[SAIRcompetition/lean-kernel-stage2](https://github.com/SAIRcompetition/lean-kernel-stage2).
The submission system opens on [SAIR](https://competition.sair.foundation/) at
the Stage 2 official launch. The SAIR Playground opens on December 24, 2026.
Playground runs and edits do not constitute or replace a formal submission.

Playground allows 2 runs per day, resetting at 00:00 UTC.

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
