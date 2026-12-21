# Bell numbers modulo a prime (`bell`)

*Stage 2 initial problem.*

## Problem Statement

Given a non-negative integer `n`, set

```text
p = n >>> 64,   m = n &&& (2^64 - 1),   so   n = p * 2^64 + m  with  m < 2^64,
```

and compute `B(m) mod p`, where `B(m)` is the `m`-th Bell number, the number of
partitions of an `m`-element set:

```text
B(0) = 1,   B(m + 1) = C(m, 0) B(m) + C(m, 1) B(m - 1) + ... + C(m, m) B(0).
```

The trusted function is `bellSpec` in
[`Spec.lean`](../../evaluation/problems/bell/Spec.lean):
`Nat.bell (n &&& 0xFFFFFFFFFFFFFFFF) % (n >>> 64)`, with Mathlib's `Nat.bell`.

## Input

One argument `n : Nat` that packs the modulus `p` and the index `m` as
`n = p * 2^64 + m`. The modulus is part of the input: each test group below
fixes one prime `p`. The judge calls `impl n` directly; there is no standard
input or input file.

## Output

Return `Nat.bell m % p` as a `Nat`, without printing. With Lean's `%`, `p = 0`
gives `B(m)` itself.

## Examples

| Input `n` | `p` | `m` | Output `impl n` |
| ---: | ---: | ---: | ---: |
| 10 | 0 | 10 | 115975 |
| 129127208515966861322 | 7 | 10 | 6 |
| 18613999338263061037333 | 1009 | 1234567890123456789 | 109 |
| 36949828379640231886848 | 2003 | 1000000000000000000 | 786 |
| 73807423038911916015616 | 4001 | 2000000000000000000 | 715 |

For `n = 7 * 2^64 + 10`, `B(10) = 115975 = 7 * 16567 + 6`.

## Constraints and Scoring

The [test plan](../../evaluation/problems/bell/config.json) selects two distinct
inputs per group, for <!-- c:derived.case_count.bell words -->six<!-- /c --> hidden cases:

| Group | Prime `p` | Inclusive range of `m` | Hidden cases | Target watchdog per repetition |
| --- | ---: | ---: | ---: | ---: |
| B1 | 1009 | 1,000,000,000,000,000,000–2,000,000,000,000,000,000 | <!-- c:problems.bell.groups.0.sampling.count -->2<!-- /c --> | <!-- c:problems.bell.groups.0.limits.timeout_seconds s -->30 s<!-- /c --> |
| B2 | 2003 | 1,000,000,000,000,000,000–2,000,000,000,000,000,000 | <!-- c:problems.bell.groups.1.sampling.count -->2<!-- /c --> | <!-- c:problems.bell.groups.1.limits.timeout_seconds s -->60 s<!-- /c --> |
| B3 | 4001 | 1,000,000,000,000,000,000–2,000,000,000,000,000,000 | <!-- c:problems.bell.groups.2.sampling.count -->2<!-- /c --> | <!-- c:problems.bell.groups.2.limits.timeout_seconds s -->120 s<!-- /c --> |

Each group uses `uniform_int` on `n` from `p * 2^64 + 10^18` to
`p * 2^64 + 2 * 10^18`: two distinct values drawn from the evaluation seed.
Unseeded local plans use a fixed draw; official values remain hidden during
evaluation.

These are the input sizes of the real-time leaderboard. The extended
leaderboard uses larger inputs, whose sizes are not published before the
submission deadline. See [Scoring](README.md#scoring).

Memory: **<!-- c:problems.bell.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#environment) apply.

## Submission Requirements

Submit one `Submission.lean` with these declarations inside `namespace Submission`:

```text
impl : Nat → Nat
impl_correct : ∀ n, impl n = bellSpec n
```

Prove equality for **every `n : Nat`**, including `p = 0`, `p = 1`, composite
`p` and inputs outside the test ranges; for those, `impl` may fall back to the
specification. This problem uses Mathlib; the permitted modules are the import
closure of `Spec.lean`, which also imports `Mathlib.FieldTheory.Finite.Basic` so
that polynomials, `ZMod p` and Fermat's little theorem are available. The
[shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

Start from the [starter](../../problems/bell/Submission.lean). A
[complete example](../../examples/bell/Submission.lean) is also provided.

Install `elan`, Git, and Python 3.9+, then run from the repository root:

```bash
cd problems/bell
python3 setup.py
lake build
```

Setup prepares the pinned dependencies. Edit only `Submission.lean`.
`lake build` checks compilation and proofs, not official acceptance or performance.
See the [participant guide](../../problems/bell/README.md) and
[optional kernel evaluation](../../evaluation/README.md).

## Existing Formalizations

| Item | Library | Link |
| --- | --- | --- |
| Definition | Mathlib | [`Nat.bell`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/Enumerative/Bell.lean#L198) |
| Theorem | Mathlib | [`Nat.bell_succ`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/Enumerative/Bell.lean#L202) |
