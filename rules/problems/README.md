# Stage 2 — Problems and Scoring

Stage 2 has nine initial problems: four **computation problems**, run exactly as in
Stage 1, and five **proof problems**, new in Stage 2. Each problem page gives its
specification and its test sizes or fixed statement.

## Problems

The **community problems** are chosen from the
[problem suggestions](../problem-suggestion.md) and added by January 20, 2027.

Computation problems:

| Problem | Input | Output |
| --- | --- | --- |
| [Dirichlet divisor problem (`divisorsum`)](divisorsum.md) | Summation bound `n` | `Nat` |
| [Ramanujan's tau function (`tau`)](tau.md) | Index `n` | `Int` |
| [Bell numbers modulo a prime (`bell`)](bell.md) | Packed prime `p` and index `m` | `Nat` |
| [Keccak-256 (`keccak256`)](keccak256.md) | Packed chain length and seed | `Nat` |

Proof problems:

| Problem | Theorem |
| --- | --- |
| [Byzantine fault tolerance (`bft`)](bft.md) | Byzantine agreement with `t` faults among `n` processes is solvable exactly when n ≤ 1 or n > 3t |
| [Shannon's perfect secrecy theorem (`shannon`)](shannon.md) | Characterization for \|K\| = \|M\| = \|C\| |
| [Shamir sharing and the BGW multiplication gate (`shamir-bgw`)](shamir-bgw.md) | Correctness and perfect privacy, for any number of parties and any threshold |
| [Goldreich–Goldwasser–Micali (`ggm`)](ggm.md) | A pseudorandom generator gives a pseudorandom function by the GGM tree |
| [Oblivious transfer completeness (`ot-complete`)](ot-complete.md) | Every polynomial-time multi-party functionality from OT, semi-honest |

## Quick start

Edit `problems/<id>/Submission.lean`; keep `Spec.lean` and environment files
unchanged. A complete example for each problem is in
[`examples/<id>/Submission.lean`](../../examples/README.md).

Install [elan](https://github.com/leanprover/elan). For `bft`, `shamir-bgw`,
`ggm`, `ot-complete`, `divisorsum`, `tau` and `bell`, also
install Git and Python 3.9+, and run
`python3 setup.py` in the problem folder before `lake build`. For example,
from the repository root:

```bash
cd problems/keccak256
lake build
```

Replace `keccak256` with your problem ID. Stage 2 uses Lean <!-- c:toolchain.lean lean_version -->4.37.0<!-- /c -->.
`lake build` checks compilation and proofs, not official acceptance or performance.
Computation starters compile but may exceed performance limits; proof starters
contain `sorry`, which `lake build` reports as an error until you replace it. For optional local evaluation,
see the [evaluator guide](../../evaluation/README.md).

## Submission

Submit one `Submission.lean` file, at most <!-- c:judge.max_submission_bytes mib -->1 MiB<!-- /c -->, with the required
declarations and any helpers inside `namespace Submission`.

For a **computation problem**:

```text
impl : Nat → Output
impl_correct : ∀ n, impl n = spec n
```

Keep the exact types and theorem statement from the starter. The proof must
cover **every `n : Nat`**, not just test cases. For packed inputs, this covers
all instances produced by the fixed decoder and generator, not every possible
byte string. Precomputed answer lookup tables and hardcoded input-specific
answers are discouraged, including answers encoded in conditional branches.
Stage 1 results showed that methods using precomputed lookup tables generalize
poorly. Use a total, kernel-reducible implementation and a complete proof.
Different algorithms and proofs are allowed; `rfl` is not required.

For a **proof problem**:

```text
main : Statement
```

`Statement` is the fixed proposition in the problem's `Spec.lean`. Any proof is
allowed. Proof problems have no inputs, so the rule on precomputed answers
concerns computation problems. `main` may spell its
type as any proposition definitionally equal to `Statement`: the fixed
`Solution.lean` checks it at type `Statement` in the kernel, inside the scored replay.

For both kinds, code must be human-readable; compressed data and bytecode are
prohibited. Permitted proof axioms are `propext`, `Quot.sound`, and
`Classical.choice`. See the [competition's purpose and rules](../overview.md#rules).

Use only the locked dependencies. For `bft`, `shamir-bgw`, `ggm`,
`ot-complete`, `divisorsum`, `tau` and `bell`, the
permitted library modules are recorded in
`evaluation/problems/<id>/dependency-lock.json`. Additional imports may compile
locally but be unavailable in official evaluation.

## Dependencies

Each problem page links to its fixed `Spec.lean`. For a computation problem the
specification defines the required result, not the algorithm participants must
use; for a proof problem it defines the statement, not the proof. A problem with
a dependency permits the import closure of the modules its `Spec.lean` imports.

For `shamir-bgw`, `ggm` and `ot-complete` the closure contains the library's
proof of `Statement`. Citing it is a valid submission, and it is what the
example does. A better score needs a proof that the kernel checks with less work.

## Existing Formalizations

Where a library states the theorem in Lean, `Statement` is the library
statement, copied verbatim. Otherwise it is written for the problem. Each
problem page has the full list.

| Problem | Statement | Source or related formalizations |
| --- | --- | --- |
| `divisorsum` | Written for this problem, on Mathlib's `ArithmeticFunction.sigma` | Mathlib [`ArithmeticFunction.sigma`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean#L148), [`ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean#L441) |
| `tau` | Written for this problem, on Mathlib's formal power series | Mathlib [`ModularForm.discriminant`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/ModularForms/Discriminant.lean#L48), [`PowerSeries.WithPiTopology.tprod_one_sub_X_pow`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries.lean#L190) |
| `bell` | Written for this problem, on Mathlib's `Nat.bell` | Mathlib [`Nat.bell`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/Enumerative/Bell.lean#L198), [`Nat.bell_succ`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/Enumerative/Bell.lean#L202) |
| `keccak256` | Written for this problem | VCVio [`VCVio.Algorithms.Keccak.keccak256`](https://github.com/Verified-zkEVM/VCV-io/blob/bf4a71b6d4cc8f3177fb4e1a37eb104550dd9b26/VCVio/Algorithms/Keccak.lean#L199); cslib-frontier [`Cslib.Crypto.Keccak.byteSponge`](https://github.com/cslib-community/cslib-frontier/blob/af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2/CslibFrontier/Crypto/Primitives/Hash/Keccak.lean#L492) |
| `bft` | Copied verbatim | cslib-frontier [`Cslib.Distributed.Byzantine.exists_solvesByzantineAgreement_iff`](https://github.com/cslib-community/cslib-frontier/blob/af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2/CslibFrontier/Computability/Distributed/Byzantine/RecursiveOralMessages.lean#L323) |
| `shannon` | Written for this problem | CSLib [`perfectlySecret_keySpace_ge`](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Crypto/Protocols/PerfectSecrecy/Basic.lean#L115); cslib-frontier [`ciphertextIndist_ofPure_uniformOfFintype_iff`](https://github.com/cslib-community/cslib-frontier/blob/af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2/CslibFrontier/Crypto/Protocols/PerfectSecrecy/Characterization.lean#L103); VCVio [`evalDist_perfectSecrecyCipherGivenMsgExperiment_of_uniformKey_of_bijective`](https://github.com/Verified-zkEVM/VCV-io/blob/bf4a71b6d4cc8f3177fb4e1a37eb104550dd9b26/VCVio/CryptoFoundations/SymmEncAlg.lean#L126) |
| `shamir-bgw` | Copied verbatim | CSLib [`Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct_view_eq_secret`](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/Cslib/Crypto/Protocols/SecretSharing/Shamir.lean#L318) and [`view_indist_of_tailSampler`](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/Cslib/Crypto/Protocols/SecretSharing/Shamir.lean#L219); cslib-frontier [`Cslib.Crypto.Protocols.MPC.BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul`](https://github.com/cslib-community/cslib-frontier/blob/99409442a349630ed854b4ff20ec0ab6e2d4e219/CslibFrontier/Crypto/Protocols/MPC/BGW.lean#L418) and [`map_restrict_evalWith_bgwDegreeReductionProtocol`](https://github.com/cslib-community/cslib-frontier/blob/99409442a349630ed854b4ff20ec0ab6e2d4e219/CslibFrontier/Crypto/Protocols/MPC/BGW.lean#L457) |
| `ggm` | Copied verbatim | cslib-frontier [`Cslib.Crypto.PseudorandomGenerator.ggm`](https://github.com/cslib-community/cslib-frontier/blob/99409442a349630ed854b4ff20ec0ab6e2d4e219/CslibFrontier/Crypto/Computational/GGM/Security.lean#L73) |
| `ot-complete` | Copied verbatim | cslib-frontier [`Cslib.Crypto.Protocols.MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime`](https://github.com/cslib-community/cslib-frontier/blob/99409442a349630ed854b4ff20ec0ab6e2d4e219/CslibFrontier/Crypto/Protocols/MPC/PolyTime.lean#L123) |

## Scoring

**Computation problems.** Acceptance requires a valid interface, permitted axioms, and a universal proof.
For each test case, measure kernel computation three times:

```text
I_i = median(instructions_i,1, instructions_i,2, instructions_i,3)
T = I_1 + I_2 + ... + I_N
```

Rank by **T, lowest first**; equal totals tie. All cases and required verification
must pass, or there is no total or rank. There are no weights, point conversions,
or cross-problem totals.

Report each planned case's ID, group, outcome, and median. Correctness replay
is reported separately as **verification only** and never affects rank.
Failed or unattempted measurements show `—`, not zero; case IDs must not reveal
hidden inputs. See [Evaluation](../evaluation.md) for details.

Each computation problem has two leaderboards, scored in the same way on
different test inputs. The **real-time leaderboard** uses the input sizes given
on the problem page. The **extended leaderboard** uses larger inputs to evaluate
generalization. It is evaluated after the submission deadline. Its input sizes
are not published before the deadline, so teams cannot optimize for a specific
input range. Both leaderboards count.

**Proof problems.** Acceptance requires a valid interface, permitted axioms, and a complete proof.
Measure the kernel's check of the proof three times:

```text
P = median(instructions_1, instructions_2, instructions_3)
```

Rank by **P, lowest first**; equal values tie. Each proof problem has one
leaderboard. A check that runs out of time or memory leaves the submission
accepted but unscored.

The check replays the complete closure of `main`: your proof and every
declaration it depends on, including `Spec.lean`, the core library and any pinned
library, plus a small fixed set of core declarations that the checker always
includes. Every declaration in the closure counts, so each library lemma or
tactic-generated helper a proof uses adds its own closure; the closure of
`Statement` is a floor that every submission shares.
