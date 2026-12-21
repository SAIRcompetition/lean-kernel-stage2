# Shannon's perfect secrecy theorem (`shannon`)

*Stage 2 initial problem.*

## Problem Statement

Prove Shannon's characterization of perfect secrecy (Shannon 1949; Katz–Lindell,
*Introduction to Modern Cryptography*, Chapter 2). For an encryption scheme
whose key, message and ciphertext spaces all have size `N`, the scheme is
perfectly secret if and only if

1. every key is chosen with the same probability `1/N`, and
2. for every message `m` and every ciphertext `c` there is exactly one key `k`
   with `Enc_k(m) = c`.

The statement is fixed and general: it quantifies over every size `N`, every
deterministic encryption function in which each key gives an injective map, and
every key distribution with rational probabilities (natural-number weights with
positive total).

This is a proof problem. A computation problem has two parts: an algorithm
(`impl` with its proof) and the kernel reduction that is measured on hidden
inputs. A proof problem has only the second part: there is no algorithm to
write and no input, and the measured reduction is the kernel's check of your
proof.

The trusted statement is `Statement` in
[`Spec.lean`](../../evaluation/problems/shannon/Spec.lean), in core Lean
without Mathlib.

## The Lean Statement

Keys, messages and ciphertexts are all `Fin N`. Encryption is
`enc : Fin N → Fin N → Fin N` (key, message ↦ ciphertext). The key distribution
is given by natural-number weights `w : Fin N → Nat`: key `k` is chosen with
probability `w k / sumFin N w`. The definitions, with docstrings omitted:

```lean
-- sumFin N f = f 0 + f 1 + ⋯ + f (N-1)
def sumFin : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | N + 1, f => sumFin N (fun i => f i.castSucc) + f (Fin.last N)

-- total weight of the keys that encrypt m to c, i.e. Pr[Enc_K(m) = c] · sumFin N w
def mass {N : Nat} (enc : Fin N → Fin N → Fin N) (w : Fin N → Nat) (m c : Fin N) : Nat :=
  sumFin N (fun k => if enc k m = c then w k else 0)

def PerfectlySecret {N : Nat} (enc : Fin N → Fin N → Fin N) (w : Fin N → Nat) : Prop :=
  ∀ m m' c, mass enc w m c = mass enc w m' c

def Statement : Prop :=
  ∀ (N : Nat) (enc : Fin N → Fin N → Fin N) (w : Fin N → Nat),
    (∀ k m m', enc k m = enc k m' → m = m') →
    0 < sumFin N w →
    (PerfectlySecret enc w ↔
      (∀ k k', w k = w k') ∧
      ∀ m c, ∃ k, enc k m = c ∧ ∀ k', enc k' m = c → k' = k)
```

The two hypotheses say that each `enc k` is injective (every ciphertext
decrypts uniquely under its key) and that the total weight is positive (so `w`
defines a probability distribution). `PerfectlySecret` says that
`Pr[Enc_K(m) = c] = Pr[Enc_K(m') = c]` for all `m, m', c`: the ciphertext
distribution does not depend on the message. By Katz–Lindell (Chapter 2) this is
equivalent to Shannon's definition, `Pr[M = m | C = c] = Pr[M = m]` for every
message distribution independent of the key and every ciphertext `c` with `Pr[C = c] > 0`. The common
denominator `sumFin N w` cancels, so unnormalized masses are compared. The
right-hand side is Shannon's condition: all keys have equal weight, and the key
sending `m` to `c` exists and is unique.

## Constraints and Scoring

There are no test cases. The judge replays the complete closure of `main`, plus a
small fixed set of core declarations that the checker always includes, three
times, and the score `P` is the median instruction count, lowest first. Every
declaration in the closure counts, including the core lemmas and tactic-generated
helpers a proof uses; the closure of `Statement` and the fixed set form a floor
that every submission shares.

| Check | Limit |
| --- | ---: |
| Watchdog per replay | <!-- c:judge.correctness_replay_timeout_seconds s -->300 s<!-- /c --> |

Memory: **<!-- c:problems.shannon.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#environment) apply.

## Submission Requirements

Submit one `Submission.lean` with this declaration inside `namespace Submission`:

```text
main : Statement
```

Prove `Statement` exactly as given in `Spec.lean`; there is no `impl` to write.
This problem uses core Lean without Mathlib; the
[shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

The [starter](../../problems/shannon/Submission.lean) is `theorem main : Statement := sorry`.
A [complete example](../../examples/shannon/Submission.lean) is also provided.

Install `elan`, then run from the repository root:

```bash
cd problems/shannon
lake build
```

No separate setup is needed. Edit only `Submission.lean`. Warnings are errors
in the participant package, so the starter's `sorry` fails `lake build` until
the proof is complete. `lake build` checks the proof, not official acceptance
or score. See the [participant guide](../../problems/shannon/README.md) and
[optional kernel evaluation](../../evaluation/README.md).

## Existing Formalizations

`Statement` is written for this problem. Related library theorems:

| Item | Library | Link |
| --- | --- | --- |
| Theorem | CSLib | [`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Crypto/Protocols/PerfectSecrecy/Basic.lean#L115) |
| Theorem | CSLib | [`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_iff_ciphertextIndist`](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Crypto/Protocols/PerfectSecrecy/Basic.lean#L77) |
| Theorem | cslib-frontier | [`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ciphertextIndist_ofPure_uniformOfFintype_iff`](https://github.com/cslib-community/cslib-frontier/blob/af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2/CslibFrontier/Crypto/Protocols/PerfectSecrecy/Characterization.lean#L103) |
| Theorem | cslib-frontier | [`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique`](https://github.com/cslib-community/cslib-frontier/blob/af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2/CslibFrontier/Crypto/Protocols/PerfectSecrecy/Characterization.lean#L123) |
| Theorem | VCVio | [`SymmEncAlg.evalDist_perfectSecrecyCipherGivenMsgExperiment_of_uniformKey_of_bijective`](https://github.com/Verified-zkEVM/VCV-io/blob/bf4a71b6d4cc8f3177fb4e1a37eb104550dd9b26/VCVio/CryptoFoundations/SymmEncAlg.lean#L126) |
