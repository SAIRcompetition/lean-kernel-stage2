# Dirichlet divisor problem — participant workspace

Edit `Submission.lean` and prove `∀ n, impl n = divisorSumSpec n`. See the
[problem statement](../../rules/problems/divisorsum.md) for the specification,
examples, test groups, and scoring.

## Quick start

Install [elan](https://github.com/leanprover/elan), Git, and Python 3.9+. From
the repository root:

```bash
cd problems/divisorsum
python3 setup.py
lake build
```

This package uses Lean 4.37.0; elan installs it on first use. Setup prepares
pinned Mathlib dependencies and initially needs network access.
Keep `Spec.lean` and the environment files unchanged; submit only
`Submission.lean`. `lake build` checks compilation and proofs, not official
acceptance or performance. For optional local evaluation, see the
[evaluator guide](../../evaluation/README.md). The starter is not guaranteed to
pass every performance case.
