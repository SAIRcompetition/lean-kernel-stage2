# Lean Kernel Challenge

*A multi-stage competition on improving the performance of verified computation
in the Lean 4 kernel.*

Stage 2 is the second stage of the series. This page covers its
registration, schedule, and participation policies.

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
of a proof. Stage 1 began with fundamental computational problems. Stage 2 has
one computation problem and six proof problems. Later stages will cover a
broader range of mathematical and scientific fields and more complex problems.

Stage 2 focuses on cryptography. Frontier AI labs have recently made progress in
cryptography. This brings potential risks to information security. Formal
verification in cryptography is still thin compared with other areas of
mathematics and computer science. There is also a lot of room to optimize how
the Lean kernel checks proofs and computations in this field. Stage 2 is
designed around this.

## Stage 2 Task

For each problem, the organizers provide a trusted Lean specification.

In a computation problem, as in Stage 1, participants submit an optimized
implementation and a machine-checked proof that it matches the specification on
every input. In a proof problem, participants submit a machine-checked proof of
a fixed theorem.

A submission is Accepted after correctness verification. Each problem has its own
leaderboard. A computation problem reports each test case's computation
instruction count; complete results rank by the sum of these counts, lowest
first, and correctness-proof checking does not contribute to ranking. A proof
problem ranks by the instruction count of checking the proof in the Lean kernel,
lowest first.

The problems will be published at the Stage 2 official launch. We welcome the
community to supply problems; see [Supply Problems](#supply-problems).

## Supply Problems

The community is welcome to supply problems for the Lean Kernel Challenge, both
computation problems and proof problems. See
[Problem Suggestions](problem-suggestion.md) for how to suggest one.

## Key Dates

- Stage 2 pre-launch; registration, team formation, and problem suggestions open: **December 11, 2026**
- Problem suggestions close; Stage 2 official launch, submissions open: **January 5, 2027**
- Stage 2 submission deadline: **March 14, 2027, 23:59 AoE (UTC−12)**

## Registration & Teams

Stage 2 registration and team management take place on
[SAIR](https://competition.sair.foundation/). Participants must have a SAIR
account, complete the required profile information, and agree to the SAIR
competition terms before registering. They may compete individually or form a
team on SAIR.

## Official Repository & Playground

The official repository, SAIR Playground, and submission system will be available
on [SAIR](https://competition.sair.foundation/) from the Stage 2 official launch.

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
