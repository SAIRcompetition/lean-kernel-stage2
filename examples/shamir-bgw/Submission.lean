import Spec

/-!
# Lean Kernel Challenge problem `shamir-bgw` — complete example

A complete proof of `Statement` (see `Spec.lean`): Shamir sharing and the BGW multiplication
gate are correct and private, for any number of parties and any threshold.

## Source

The proofs are the libraries' own; the example cites the four theorems.

* CSLib (https://github.com/leanprover/cslib, commit
  `5d861be63267a0680e6123f6a0e90a56b4c9fc22`, Apache 2.0 license, author Samuel Schlesinger),
  `Cslib/Crypto/Protocols/SecretSharing/Shamir.lean`: `reconstruct_view_eq_secret` (Lagrange
  interpolation of a polynomial of degree at most `t` from `t + 1` points) and
  `view_indist_of_tailSampler` (a translation of the random coefficients maps the shares of one
  secret, at any `t` points, to the shares of another).
* cslib-frontier (https://github.com/cslib-community/cslib-frontier, commit
  `af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`, Apache 2.0 license, author Karn Seth),
  `CslibFrontier/Crypto/Protocols/MPC/BGW.lean`:
  `reconstruct_output_bgwDegreeReductionProtocol_eq_mul` (Lagrange reconstruction commutes with
  Shamir sharing, so the recombined sub-shares are Shamir shares of `a * b`) and
  `map_restrict_evalWith_bgwDegreeReductionProtocol` (the sub-shares that a coalition of at most
  `t` parties receives from the other parties are uniform and independent of the inputs).

Both modules are in the import closure of `Spec.lean`.

The score of this example is the cost of checking the libraries' proofs with everything they
depend on.
-/

namespace Submission

open Cslib.Crypto.Protocols.SecretSharing.Shamir Cslib.Crypto.Protocols.MPC.BGW in
theorem main.{u, v} : Statement.{u, v} :=
  ⟨@reconstruct_view_eq_secret.{u, v}, @view_indist_of_tailSampler.{u, v},
    @reconstruct_output_bgwDegreeReductionProtocol_eq_mul,
    @map_restrict_evalWith_bgwDegreeReductionProtocol⟩

end Submission
