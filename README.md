# Lean Kernel Challenge — Stage 2

*The Lean Kernel Challenge is a multi-stage competition on improving the
performance of verified computation in the Lean 4 kernel.*

## Co-organizers

The Lean Kernel Challenge is co-organized by (in alphabetical order by surname):

- Joachim Breitner
- Leonardo de Moura
- Kim Morrison
- Terence Tao

The co-organizing institutions are [Lean FRO](https://lean-fro.org/) and the
[SAIR Foundation](https://sair.foundation/).

## Background

Stage 1 began with fundamental computational problems. Stage 2 includes nine
initial problems and problems supplied by the community. See
[Problem Suggestions](rules/problem-suggestion.md). The initial problems include
more problems in cryptography. Cryptography is important for information
security, but formal verification in this field is still thin.

Stage 2 keeps Stage 1's framework and changes the problems. The initial
problems are four computation problems and five proof problems.

## Key dates

- Stage 2 official launch. Registration, team formation, problem suggestions, and submissions for the initial problems open: **December 21, 2026**
- Real-time leaderboard starts updating and SAIR Playground opens: **December 24, 2026**
- Problem suggestions close: **January 15, 2027**
- Submissions open for Community Problems: **January 20, 2027**
- Stage 2 submission deadline: **March 20, 2027, 23:59 AoE (UTC−12)**

The community problems are chosen from the suggestions and published by
January 20, 2027, which leaves two months to work on every problem.

## Quick start

Install [elan](https://github.com/leanprover/elan). For **bft**,
**shamir-bgw**, **ggm**, **ot-complete**, **divisorsum**, **tau** and
**bell**, which use pinned libraries,
also install Git and Python 3.9+, and run `python3 setup.py` in the problem
folder before `lake build`. Other problems need no separate setup.

Choose a [problem](rules/problems/README.md). For example, from the repository root:

```bash
cd problems/keccak256
lake build
```

Replace `keccak256` with your problem ID. Edit only `Submission.lean`, then
repeat `lake build`. Keep `Spec.lean` and environment files unchanged. Submit
only `Submission.lean` through [SAIR](https://competition.sair.foundation/)
when submissions open.

Computation starters include an implementation and proof, but may exceed
performance limits; proof starters contain `sorry`, which `lake build` reports
as an error until you replace it.
`lake build` checks code and proofs, not official acceptance or performance.
No evaluator or Docker is required.

### Optional kernel evaluation

From the repository root:

```bash
bash evaluation/setup.sh --problem keccak256
python3 evaluation/run.py --problem keccak256 --submission problems/keccak256/Submission.lean
```

Replace `keccak256` in both commands; for a proof problem, pass a complete proof
(the starter's `sorry` is rejected), for example `examples/<id>/Submission.lean`.
Local evaluation of a computation problem uses the complete unseeded public plan
with one wall-time measurement per case; a proof problem gets one full replay.
Neither is official scoring.
It is unsandboxed: run only code you trust. See [local evaluation](evaluation/README.md)
for prerequisites and results, or [deployment](evaluation/maintainers.md) for
isolated reproduction.

## Problems and rules

- [Problems and scoring](rules/problems/README.md): the problem statements,
  submission format, and scoring.
- [Competition overview](rules/overview.md): rules, registration, and policies.
- [Evaluation](rules/evaluation.md): how submissions are checked and measured.
- [Examples](examples/README.md): one worked example per problem.

## Repository layout

- `problems/<id>/`: participant packages.
- `evaluation/`: evaluator, fixed problem workspaces, and reproduction guide.
- `rules/`: competition policies and problem statements.
- `examples/<id>/Submission.lean`: complete worked examples.
- `scripts/`: setup, evaluation, and reporting utilities.
- `tests/harness_manifest.json`: expected example results for the image-build check.
- `results/`: local generated artifacts, not tracked by Git.
