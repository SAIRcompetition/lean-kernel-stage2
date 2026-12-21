# Keccak-256 (`keccak256`)

*Stage 2 initial problem.*

## Problem Statement

Compute a seeded chain in which each step applies Keccak-256 to the previous
32-byte digest. The trusted core-Lean function is `keccak256Spec` in
[`Spec.lean`](../../evaluation/problems/keccak256/Spec.lean).

Keccak-256 is the original Keccak padding used by Ethereum (domain byte
`0x01`), not FIPS 202 SHA3-256 (domain byte `0x06`), which gives different
digests.

## Input

The judge calls `impl n` with `n : Nat`, decoded as:

```text
n     = (steps << 32) | seed
steps = n >>> 32
seed  = n &&& 0xffffffff
```

All bits above the low 32 bits belong to `steps`. Starting from `seed`, apply

```text
x' = (1664525 * x + 1013904223) mod 2^32
```

eight times; the successive values, each written as four big-endian bytes,
form the 32 initial digest bytes. Seed expansion happens once; subsequent steps
hash only the preceding digest. Zero steps returns this digest unchanged.

Each step hashes the previous digest's 32 bytes, not text or an arbitrary
message. With rate 1088 bits (136 bytes) and capacity 512 bits, its single
padded block is:

```text
32 digest bytes, 0x01, 102 zero bytes, 0x80
```

Read as 17 little-endian 64-bit lanes, this block is
`4 digest lanes, 0x01, eleven zero lanes, 0x8000000000000000`. Every step
XORs it into the all-zero 25-lane state, applies Keccak-f[1600] once (24 rounds
with the round constants and rotation offsets from FIPS 202), and takes the
first 32 bytes of the state, lanes 0 to 3 little-endian, as the new digest.

## Output

Return the final digest as a `Nat`, with its 32 bytes in big-endian order (the
usual hex reading of the digest):

```text
encode(b0,b1,...,b31)
  = b0*2^248 + b1*2^240 + ... + b30*2^8 + b31.
```

## Examples

```text
Input n:
4294967297

Output:
111485409419029591888025150974844223755365236137663647338116582439964663492178
```

Here `4294967297 = (1 << 32) | 1`: hash the seed-1 initial digest once, then
encode the result as a big-endian `Nat`.

## Constraints and Scoring

The [test plan](../../evaluation/problems/keccak256/config.json) selects two distinct
32-bit seeds per group, for <!-- c:derived.case_count.keccak256 words -->six<!-- /c --> hidden cases:

| Group | Chain steps | Hidden cases | Target watchdog per repetition |
| --- | ---: | ---: | ---: |
| H1 | <!-- c:problems.keccak256.groups.0.sampling.scale -->2<!-- /c --> | <!-- c:problems.keccak256.groups.0.sampling.count -->2<!-- /c --> | <!-- c:problems.keccak256.groups.0.limits.timeout_seconds s -->30 s<!-- /c --> |
| H2 | <!-- c:problems.keccak256.groups.1.sampling.scale -->16<!-- /c --> | <!-- c:problems.keccak256.groups.1.sampling.count -->2<!-- /c --> | <!-- c:problems.keccak256.groups.1.limits.timeout_seconds s -->60 s<!-- /c --> |
| H3 | <!-- c:problems.keccak256.groups.2.sampling.scale -->256<!-- /c --> | <!-- c:problems.keccak256.groups.2.sampling.count -->2<!-- /c --> | <!-- c:problems.keccak256.groups.2.limits.timeout_seconds s -->120 s<!-- /c --> |

These are the input sizes of the real-time leaderboard. The extended
leaderboard uses larger inputs, whose sizes are not published before the
submission deadline. See [Scoring](README.md#scoring).

Memory: **<!-- c:problems.keccak256.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#environment) apply.

## Submission Requirements

Submit one `Submission.lean` with these declarations inside `namespace Submission`:

```text
impl : Nat → Nat
impl_correct : ∀ n, impl n = keccak256Spec n
```

Prove equality for **every `n : Nat`**, including untested step counts and seeds.
This problem uses core Lean without Mathlib; the
[shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

Start from the [starter](../../problems/keccak256/Submission.lean). A
[complete example](../../examples/keccak256/Submission.lean) is also provided.

Install `elan`, then run from the repository root:

```bash
cd problems/keccak256
lake build
```

No separate setup is needed. Edit only `Submission.lean`. `lake build` checks
compilation and proofs, not official acceptance or performance.
See the [participant guide](../../problems/keccak256/README.md) and
[optional kernel evaluation](../../evaluation/README.md).

## Existing Formalizations

| Item | Library | Link |
| --- | --- | --- |
| Definition | VCVio | [`VCVio.Algorithms.Keccak.keccak256`](https://github.com/Verified-zkEVM/VCV-io/blob/bf4a71b6d4cc8f3177fb4e1a37eb104550dd9b26/VCVio/Algorithms/Keccak.lean#L199) |
| Definition | cslib-frontier | [`Cslib.Crypto.Keccak.keccakP1600Rounds24`](https://github.com/cslib-community/cslib-frontier/blob/af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2/CslibFrontier/Crypto/Primitives/Hash/Keccak.lean#L189), [`Cslib.Crypto.Keccak.byteSponge`](https://github.com/cslib-community/cslib-frontier/blob/af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2/CslibFrontier/Crypto/Primitives/Hash/Keccak.lean#L492) |
