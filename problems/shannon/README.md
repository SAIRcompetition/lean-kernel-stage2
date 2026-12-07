# Shannon's perfect secrecy theorem — participant workspace

Edit `Submission.lean` and prove `theorem main : Statement`. See the
[problem statement](../../rules/problems/shannon.md) for the theorem, the Lean
statement, and scoring.

## Quick start

Install [elan](https://github.com/leanprover/elan), then run from the repository
root:

```bash
cd problems/shannon
lake build
```

This package uses core Lean and needs no separate setup. Keep `Spec.lean` and
the environment files unchanged; submit only `Submission.lean`. Warnings are
errors in this package, so the starter's `sorry` makes `lake build` fail until
the proof is complete. `lake build` checks the proof, not official acceptance or
score. For optional local evaluation, see the
[evaluator guide](../../evaluation/README.md). A complete example proof is in
[`examples/shannon/Submission.lean`](../../examples/shannon/Submission.lean).
