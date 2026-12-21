import CslibFrontier.Crypto.Protocols.MPC.BGW

/-!
# Lean Kernel Challenge problem `shamir-bgw` — SPEC (trusted, locked)

Shamir secret sharing and the multiplication gate of the
Ben-Or–Goldwasser–Wigderson protocol, for any number of parties and any
threshold: both are correct, and both are perfectly private against every
coalition of at most `t` parties (A. Shamir, *How to Share a Secret*, 1979;
M. Ben-Or, S. Goldwasser, A. Wigderson, 1988; R. Gennaro, M. O. Rabin,
T. Rabin, 1998; G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for
Perfectly Secure Multiparty Computation*, 2017).

`Statement` is the conjunction of four theorems, two from CSLib and two from
cslib-frontier. Each is copied verbatim: its hypotheses and its conclusion
are unchanged. Each is written here as a definition of type `Prop`, so the
theorem's binders, with the section variables it uses, become `∀`/`→`, and
the libraries' namespaces are replaced by `open` lines. The definitions are
imported from the libraries, not copied.

Sources:

* CSLib (https://github.com/leanprover/cslib), commit
  `563b555c8d96cd552e9943adf7bf560801c12603` (the version that cslib-frontier
  pins), file `Cslib/Crypto/Protocols/SecretSharing/Shamir.lean` (Copyright
  (c) 2026 Samuel Schlesinger, released under the Apache 2.0 license),
  theorems `Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct_view_eq_secret`
  and `Cslib.Crypto.Protocols.SecretSharing.Shamir.view_indist_of_tailSampler`.
* cslib-frontier (https://github.com/cslib-community/cslib-frontier), commit
  `99409442a349630ed854b4ff20ec0ab6e2d4e219`, file
  `CslibFrontier/Crypto/Protocols/MPC/BGW.lean` (Copyright (c) 2026 Karn Seth,
  released under the Apache 2.0 license), theorems
  `Cslib.Crypto.Protocols.MPC.BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul`
  and `Cslib.Crypto.Protocols.MPC.BGW.map_restrict_evalWith_bgwDegreeReductionProtocol`.

The setting. `params : Params F Party` fixes a threshold `t = params.threshold`,
smaller than the number of parties, and a distinct nonzero evaluation point in
the field `F` for each party. `share params coeffs secret i` is the value at
party `i`'s point of the polynomial with constant term `secret` and the `t`
further coefficients `coeffs`. A coalition is `authorized` when it has at
least `t + 1` parties.

The multiplication gate is the one-round degree reduction of Gennaro, Rabin
and Rabin (Asharov–Lindell, Section 6.1): every party shares the product of
its two input shares with a fresh polynomial of degree at most `t`, and every
party outputs the Lagrange combination of the sub-shares it receives.
-/

section

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC

open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Crypto.Protocols.MPC.BGW

/-- **Shamir reconstruction** (CSLib, `Shamir.reconstruct_view_eq_secret`). Every authorized
coalition recovers the secret from the shares it holds, over any field, for any sharing
randomness. -/
def ShamirReconstruction.{u, v} : Prop :=
  ∀ {F : Type u} {Party : Type v} [Field F] [Fintype Party]
    (params : Params F Party) (sampler : TailSampler params)
    (coeffs : Randomness params) (secretValue : F) {s : Finset Party},
    (schemeWith params sampler).authorized s →
    (schemeWith params sampler).reconstruct s
      ((schemeWith params sampler).view s coeffs secretValue) = secretValue

/-- **Shamir privacy** (CSLib, `Shamir.view_indist_of_tailSampler`). When the random
coefficients are drawn from a distribution that is invariant under translation (for a finite
field, the uniform distribution), the shares of a coalition that is not authorized have the
same distribution for every two secrets. -/
def ShamirPrivacy.{u, v} : Prop :=
  ∀ {F : Type u} {Party : Type v} [Field F] [Fintype Party] (params : Params F Party)
    (sampler : TailSampler params),
    ∀ (s : Finset Party), ¬ authorized params s → ∀ secret₀ secret₁ : F,
      viewDistOf sampler.gen (share params) s secret₀ =
        viewDistOf sampler.gen (share params) s secret₁

/-- **Correctness of the BGW multiplication gate** (cslib-frontier,
`BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul`). `m` parties hold Shamir shares of
`a` and `b` with `2 * t < m` and run the degree-reduction protocol. In every execution, every
authorized coalition reconstructs `a * b` from the output shares. -/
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

/-- **Privacy of the BGW multiplication gate** (cslib-frontier,
`BGW.map_restrict_evalWith_bgwDegreeReductionProtocol`). For every coalition `I` of at most `t`
parties and all inputs, the joint distribution of the views of `I` in the degree-reduction
protocol equals the output distribution of the simulator `bgwDegreeReductionViewSim`, which
receives only the inputs of `I`. -/
def BGWPrivacy : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] {m : ℕ} (params : Params F (Fin m))
    (I : Finset (Fin m)), I.card ≤ params.threshold → ∀ (uv : Fin m → F × F),
    ((bgwDegreeReductionProtocol params).evalWith noOracleWorld uv).map (fun r => I.restrict r.1) =
      ProbComp.eval (bgwDegreeReductionViewSim params I (I.restrict uv))

end

/-- The fixed statement of this problem: the four theorems together. -/
def Statement.{u, v} : Prop :=
  ShamirReconstruction.{u, v} ∧ ShamirPrivacy.{u, v} ∧ BGWReconstruction ∧ BGWPrivacy
