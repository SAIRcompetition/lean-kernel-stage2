# Shamir sharing and the BGW multiplication gate (`shamir-bgw`)

*Stage 2 initial problem.*

## Problem Statement

Prove the two results at the core of the Ben-Or–Goldwasser–Wigderson protocol
(Ben-Or, Goldwasser and Wigderson, STOC 1988; Asharov and Lindell, *A Full
Proof of the BGW Protocol for Perfectly Secure Multiparty Computation*, 2017):
Shamir secret sharing (Shamir, *How to Share a Secret*, 1979; Katz–Lindell,
Section 15.3.1; Boneh–Shoup, Theorem 22.3) and the multiplication gate, in
the one-round form of Gennaro, Rabin and Rabin (1998). Both are stated for
any number of parties and any threshold `t`.

To share a secret `s` in a field `F` among parties with distinct nonzero
points `x_i`, choose a random polynomial `f` of degree at most `t` with
`f(0) = s` and give party `i` the share `f(x_i)`. To multiply two shared
secrets `a` and `b`, each party shares the product of its two shares with a
fresh polynomial of degree at most `t`, and each party outputs a fixed linear
combination (Lagrange coefficients) of the sub-shares it receives.

The statement has four parts:

1. **Shamir reconstruction.** Any `t + 1` parties recover the secret from
   their shares.
2. **Shamir privacy.** The shares of any `t` or fewer parties have the same
   distribution for every secret.
3. **Multiplication gate, correctness.** With `2t < m` among `m` parties, the
   outputs of the gate are Shamir shares of `a · b`: any `t + 1` parties
   reconstruct `a · b` from them.
4. **Multiplication gate, privacy.** Everything that a coalition of at most
   `t` parties sees during the gate has a distribution that a simulator
   produces from the coalition's own inputs alone.

The statement is fixed and general: every field, every set of parties with
its evaluation points, and every threshold smaller than the number of
parties; for the gate, every finite field and every number of parties.

This is a proof problem. A computation problem has two parts: an algorithm
(`impl` with its proof) and the kernel reduction that is measured on hidden
inputs. A proof problem has only the second part: there is no algorithm to
write and no input, and the measured reduction is the kernel's check of your
proof.

The trusted statement is `Statement` in
[`Spec.lean`](../../evaluation/problems/shamir-bgw/Spec.lean). It uses Lean
4.37.0 with the pinned libraries cslib-frontier, CSLib and Mathlib.

## The Lean Statement

The four parts are copied verbatim from CSLib and cslib-frontier (see
[Source of the Statement](#source-of-the-statement)). With docstrings
omitted:

```lean
import CslibFrontier.Crypto.Protocols.MPC.BGW

section

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC

open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Crypto.Protocols.MPC.BGW

def ShamirReconstruction.{u, v} : Prop :=
  ∀ {F : Type u} {Party : Type v} [Field F] [Fintype Party]
    (params : Params F Party) (sampler : TailSampler params)
    (coeffs : Randomness params) (secretValue : F) {s : Finset Party},
    (schemeWith params sampler).authorized s →
    (schemeWith params sampler).reconstruct s
      ((schemeWith params sampler).view s coeffs secretValue) = secretValue

def ShamirPrivacy.{u, v} : Prop :=
  ∀ {F : Type u} {Party : Type v} [Field F] [Fintype Party] (params : Params F Party)
    (sampler : TailSampler params),
    ∀ (s : Finset Party), ¬ authorized params s → ∀ secret₀ secret₁ : F,
      viewDistOf sampler.gen (share params) s secret₀ =
        viewDistOf sampler.gen (share params) s secret₁

def BGWReconstruction : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] {m : ℕ} (params : Params F (Fin m)),
    2 * params.threshold < m →
    ∀ (r₁ r₂ : Randomness params) (a b : F)
    {res : ((i : Fin m) → PartyView (fun _ => F × F) (fun _ => Randomness params)
        (allToAllSchedule m (spec := noOracleSpec) F) i) × (Fin m → F)},
    res ∈ ((bgwDegreeReductionProtocol params).evalWith noOracleWorld
        (fun i => (share params r₁ a i, share params r₂ b i))).support →
    ∀ {s : Finset (Fin m)}, authorized params s →
    reconstruct params s (s.restrict res.2) = a * b

def BGWPrivacy : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] {m : ℕ} (params : Params F (Fin m))
    (I : Finset (Fin m)), I.card ≤ params.threshold → ∀ (uv : Fin m → F × F),
    ((bgwDegreeReductionProtocol params).evalWith noOracleWorld uv).map (fun r => I.restrict r.1) =
      ProbComp.eval (bgwDegreeReductionViewSim params I (I.restrict uv))

end

def Statement.{u, v} : Prop :=
  ShamirReconstruction.{u, v} ∧ ShamirPrivacy.{u, v} ∧ BGWReconstruction ∧ BGWPrivacy
```

The definitions are imported from the two libraries, not copied.

**Shamir sharing** (CSLib, `Cslib/Crypto/Protocols/SecretSharing/Shamir.lean`,
with docstrings omitted):

```lean
structure Params (F : Type*) [Zero F] (Party : Type*) [Fintype Party] where
  threshold : ℕ
  threshold_lt_card : threshold < Fintype.card Party
  point : Party → F
  point_injective : Function.Injective point
  point_nonzero : ∀ i : Party, point i ≠ 0

abbrev Randomness (params : Params F Party) := Fin params.threshold → F

def authorized (params : Params F Party) (s : Finset Party) : Prop :=
  params.threshold + 1 ≤ s.card

noncomputable def share (params : Params F Party)
    (coeffs : Randomness params) (secretValue : F) (i : Party) : F :=
  (Polynomial.sharingPolynomial secretValue
    (Polynomial.tailPolynomial params.threshold coeffs)).eval (params.point i)

noncomputable def reconstruct (params : Params F Party)
    (s : Finset Party) (σ : s → F) : F :=
  Polynomial.reconstruct (fun i : s => params.point i) σ

structure TailSampler (params : Params F Party) where
  gen : PMF (Randomness params)
  map_add_eq_self : ∀ δ : Randomness params, gen.map (fun coeffs => coeffs + δ) = gen
```

- `params` fixes the threshold `t`, smaller than the number of parties, and a
  distinct nonzero point for each party. `coeffs` are the `t` coefficients of
  the sharing polynomial above the constant term, which is the secret.
  `share params coeffs secret i` is party `i`'s share.
- A coalition is `authorized` when it has at least `t + 1` parties.
  `reconstruct params s σ` interpolates the shares `σ` of the coalition `s`
  and returns the value at `0`.
- `PMF` is Mathlib's type of probability distributions. A `TailSampler` is a
  distribution on the coefficients that does not change when a fixed vector
  is added. For a finite field the uniform distribution is one
  (`uniformTailSampler`).
- `schemeWith params sampler` packages these as a `SecretSharing.Scheme`: its
  `authorized` and `reconstruct` are the ones above, and its `view s coeffs
  secret` is the tuple of the shares of the parties in `s`.
  `viewDistOf gen share s secret` is the distribution of that tuple when the
  coefficients are drawn from `gen`.

**The multiplication gate** (cslib-frontier,
`CslibFrontier/Crypto/Protocols/MPC/BGW.lean`). The parties are `Fin m`, and
the field is finite, so that the fresh coefficients are uniform.

- `bgwDegreeReductionProtocol params` is the gate as a one-round protocol
  without oracles. Party `s` has an input pair `(u_s, v_s)` and draws uniform
  coefficients `r_s`; it sends the sub-share `share params r_s (u_s * v_s) i`
  to every party `i`; party `i` outputs the Lagrange combination of the
  sub-shares it received.
- `(proto.evalWith noOracleWorld x)` is the distribution of a run on inputs
  `x`: a pair of all parties' views and all parties' outputs. A `PartyView` is
  a party's input, its random coefficients and the messages it receives.
  `res ∈ (…).support` says that `res` is a possible outcome of the run.
- In `BGWReconstruction` the inputs are Shamir shares of `a` and `b`, with
  coefficients `r₁` and `r₂`. For every possible outcome and every authorized
  coalition `s`, reconstruction from the outputs of `s` gives `a * b`.
- In `BGWPrivacy`, `I.restrict` keeps the components of the parties in `I`.
  The left-hand side is the distribution of the views of the coalition `I`.
  The right-hand side is the simulator `bgwDegreeReductionViewSim params I`,
  which receives only the input pairs of `I`: it draws uniform coefficients
  for the parties in `I` and uniform field elements for the sub-shares that
  the other parties send to `I`. The two distributions are equal for all
  inputs `uv`, which need not be Shamir shares.

## Source of the Statement

`Statement` is the conjunction of four library theorems, copied verbatim. Each link is the theorem with its proof.

| Part | Library | Link |
| --- | --- | --- |
| Shamir reconstruction | CSLib | [`Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct_view_eq_secret`](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/Cslib/Crypto/Protocols/SecretSharing/Shamir.lean#L318) |
| Shamir privacy | CSLib | [`Cslib.Crypto.Protocols.SecretSharing.Shamir.view_indist_of_tailSampler`](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/Cslib/Crypto/Protocols/SecretSharing/Shamir.lean#L219) |
| Gate, correctness | cslib-frontier | [`Cslib.Crypto.Protocols.MPC.BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul`](https://github.com/cslib-community/cslib-frontier/blob/99409442a349630ed854b4ff20ec0ab6e2d4e219/CslibFrontier/Crypto/Protocols/MPC/BGW.lean#L418) |
| Gate, privacy | cslib-frontier | [`Cslib.Crypto.Protocols.MPC.BGW.map_restrict_evalWith_bgwDegreeReductionProtocol`](https://github.com/cslib-community/cslib-frontier/blob/99409442a349630ed854b4ff20ec0ab6e2d4e219/CslibFrontier/Crypto/Protocols/MPC/BGW.lean#L457) |

## Constraints and Scoring

There are no test cases. The judge replays the complete closure of `main`, plus a
small fixed set of core declarations that the checker always includes, three
times, and the score `P` is the median instruction count, lowest first. Every
declaration in the closure counts, including the library lemmas and
tactic-generated helpers a proof uses; the closure of `Statement` and the fixed
set form a floor that every submission shares.

| Check | Limit |
| --- | ---: |
| Watchdog per replay | <!-- c:judge.correctness_replay_timeout_seconds s -->300 s<!-- /c --> |

Memory: **<!-- c:problems.shamir-bgw.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#environment) apply.

## Submission Requirements

Submit one `Submission.lean` with this declaration inside `namespace Submission`:

```text
main : Statement
```

Prove `Statement` exactly as given in `Spec.lean`; there is no `impl` to write.
You may use the import closure of the module that `Spec.lean` imports, from
the pinned cslib-frontier, CSLib and Mathlib, and no imports outside it.

That closure contains the libraries' own proofs: each library states its
theorems in the file that defines the scheme or the protocol, so the
definitions cannot be imported without them. Citing the four theorems is a
valid submission; it is the complete example, and it scores what the example
scores. A better score needs a proof that the kernel checks with less work. The
[shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

The [starter](../../problems/shamir-bgw/Submission.lean) is `theorem main : Statement := sorry`.
The [complete example](../../examples/shamir-bgw/Submission.lean) cites the
four library theorems.

Install Git, Python 3.9+, and `elan`, then run from the repository root:

```bash
cd problems/shamir-bgw
python3 setup.py
lake build
```

Setup prepares the pinned dependencies and initially needs network access; it
downloads the complete Mathlib cache. The first `lake build` compiles the CSLib
and cslib-frontier modules that `Spec.lean` imports, which takes several
minutes.
Edit only `Submission.lean`. Warnings are errors in the participant package, so
the starter's `sorry` fails `lake build` until the proof is complete.
`lake build` checks the proof, not official acceptance or score. See the
[participant guide](../../problems/shamir-bgw/README.md) and
[optional kernel evaluation](../../evaluation/README.md).
