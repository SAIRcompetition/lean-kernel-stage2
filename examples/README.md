# Example submissions

Each problem has one complete example in `<problem>/Submission.lean`: an
implementation and universal proof for a computation problem, a proof of
`Statement` for a proof problem. Examples may exceed performance limits.

- [Dirichlet divisor problem](divisorsum/Submission.lean)
- [Ramanujan's tau function](tau/Submission.lean)
- [Bell numbers modulo a prime](bell/Submission.lean)
- [Keccak-256](keccak256/Submission.lean)
- [Byzantine fault tolerance](bft/Submission.lean)
- [Shannon's perfect secrecy theorem](shannon/Submission.lean)
- [Shamir sharing and the BGW multiplication gate](shamir-bgw/Submission.lean)
- [Goldreich–Goldwasser–Micali](ggm/Submission.lean)
- [Oblivious transfer completeness](ot-complete/Submission.lean)

## Use an example

Examples are single files, not standalone Lean packages. Back up your work,
then copy an example to `problems/<id>/Submission.lean`. Keep `Spec.lean` and
environment files unchanged and follow the [quick start](../README.md#quick-start).

Or evaluate it without replacing your code, from the repository root:

```bash
bash evaluation/setup.sh --problem keccak256
python3 evaluation/run.py --problem keccak256 --submission examples/keccak256/Submission.lean
```

Replace `keccak256` with your problem ID. This checks correctness and kernel wall time,
not official scores. See [local evaluation](../evaluation/README.md) and
[problem statements](../rules/problems/README.md).
