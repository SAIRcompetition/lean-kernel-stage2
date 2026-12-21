# Dirichlet divisor problem (`divisorsum`)

*Stage 2 initial problem.*

## Problem Statement

Given a non-negative integer `n`, compute the divisor summatory function

```text
D(n) = d(1) + d(2) + ... + d(n), with D(0) = 0,
```

where `d(k)` is the number of positive divisors of `k`. Equivalently, `D(n)` is
the number of pairs `(a, b)` of positive integers with `a * b ≤ n`. The trusted
function is `divisorSumSpec` in [`Spec.lean`](../../evaluation/problems/divisorsum/Spec.lean):
the sum over `Finset.Ioc 0 n` of Mathlib's `ArithmeticFunction.sigma 0`, the
number of divisors.

## Input

One argument `n : Nat`, the inclusive summation bound. The judge calls
`impl n` directly; there is no standard input or input file.

## Output

Return the exact `D(n)` as a `Nat`, without printing.

## Examples

| Input `n` | Output `impl n` |
| ---: | ---: |
| 0 | 0 |
| 1 | 1 |
| 2 | 3 |
| 4 | 8 |
| 10 | 27 |
| 1000 | 7069 |

For `n = 4`, the divisor counts of 1, 2, 3 and 4 are 1, 2, 2 and 3, which add
up to 8.

## Constraints and Scoring

The [test plan](../../evaluation/problems/divisorsum/config.json) selects two distinct
inputs per group, for <!-- c:derived.case_count.divisorsum words -->six<!-- /c --> hidden cases:

| Group | Inclusive input range | Hidden cases | Target watchdog per repetition |
| --- | ---: | ---: | ---: |
| D1 | <!-- c:problems.divisorsum.groups.0.sampling.min comma -->100,000,000<!-- /c -->–<!-- c:problems.divisorsum.groups.0.sampling.max comma -->1,000,000,000<!-- /c --> | <!-- c:problems.divisorsum.groups.0.sampling.count -->2<!-- /c --> | <!-- c:problems.divisorsum.groups.0.limits.timeout_seconds s -->30 s<!-- /c --> |
| D2 | <!-- c:problems.divisorsum.groups.1.sampling.min comma -->10,000,000,000<!-- /c -->–<!-- c:problems.divisorsum.groups.1.sampling.max comma -->100,000,000,000<!-- /c --> | <!-- c:problems.divisorsum.groups.1.sampling.count -->2<!-- /c --> | <!-- c:problems.divisorsum.groups.1.limits.timeout_seconds s -->60 s<!-- /c --> |
| D3 | <!-- c:problems.divisorsum.groups.2.sampling.min comma -->1,000,000,000,000<!-- /c -->–<!-- c:problems.divisorsum.groups.2.sampling.max comma -->5,000,000,000,000<!-- /c --> | <!-- c:problems.divisorsum.groups.2.sampling.count -->2<!-- /c --> | <!-- c:problems.divisorsum.groups.2.limits.timeout_seconds s -->120 s<!-- /c --> |

Each group uses `geometric_range`: two distinct, increasing values with
deterministic <!-- c:problems.divisorsum.groups.0.sampling.jitter percent -->15%<!-- /c --> seed-derived jitter inward from the endpoints. Unseeded local
plans use the endpoints; official values remain hidden during evaluation.

These are the input sizes of the real-time leaderboard. The extended
leaderboard uses larger inputs, whose sizes are not published before the
submission deadline. See [Scoring](README.md#scoring).

Memory: **<!-- c:problems.divisorsum.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#environment) apply.

## Submission Requirements

Submit one `Submission.lean` with these declarations inside `namespace Submission`:

```text
impl : Nat → Nat
impl_correct : ∀ n, impl n = divisorSumSpec n
```

Prove equality for **every `n : Nat`**, including zero and inputs outside the
test ranges. This problem uses Mathlib; the permitted modules are the import
closure of `Spec.lean`, which imports `Mathlib.NumberTheory.ArithmeticFunction.Misc`,
and the [shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

Start from the [starter](../../problems/divisorsum/Submission.lean). A
[complete example](../../examples/divisorsum/Submission.lean) is also provided.

Install `elan`, Git, and Python 3.9+, then run from the repository root:

```bash
cd problems/divisorsum
python3 setup.py
lake build
```

Setup prepares the pinned dependencies. Edit only `Submission.lean`.
`lake build` checks compilation and proofs, not official acceptance or performance.
See the [participant guide](../../problems/divisorsum/README.md) and
[optional kernel evaluation](../../evaluation/README.md).

## Existing Formalizations

| Item | Library | Link |
| --- | --- | --- |
| Definition | Mathlib | [`ArithmeticFunction.sigma`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean#L148) |
| Theorem | Mathlib | [`ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean#L441) |
