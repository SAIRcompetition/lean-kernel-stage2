# Stage 2 — Problems and Scoring

Stage 2 is about cryptography. It has seven problems, each with its own
leaderboard: one **computation problem**, run exactly as in Stage 1, and six
**proof problems**, new in Stage 2. A computation problem has two parts: an
algorithm (`impl`, with its proof `impl_correct`) and the kernel reduction of
`impl` on hidden inputs, which is measured. A proof problem has only the second
part: there is no algorithm and no input, and the measured reduction is the
kernel's check of your proof of a fixed theorem. Each problem page gives its
specification and its test sizes or fixed statement.

## Problems

Computation problem (`impl` + `impl_correct`, scored on hidden test cases):

| Problem | Input | Output |
| --- | --- | --- |
| [Keccak-256 (`keccak256`)](keccak256.md) | Packed chain length and seed | `Nat` |

Proof problems (one fixed theorem `Statement`, scored by the cost of checking your proof):

| Problem | Theorem |
| --- | --- |
| [Shamir sharing and the BGW multiplication gate (`shamir-bgw`)](shamir-bgw.md) | Correctness and perfect privacy, for any number of parties and any threshold |
| [Shannon's perfect secrecy theorem (`shannon`)](shannon.md) | Characterization for \|K\| = \|M\| = \|C\| |
| [BFT (`bft`)](bft.md) | Byzantine agreement with `t` faults among `n` processes is solvable exactly when n ≤ 1 or n > 3t |
| [Goldreich–Goldwasser–Micali (`ggm`)](ggm.md) | A pseudorandom generator gives a pseudorandom function by the GGM tree |
| [Oblivious transfer completeness (`ot-complete`)](ot-complete.md) | Every polynomial-time multi-party functionality from OT, semi-honest |
| [Birthday bound (`birthday`)](birthday.md) | Upper and lower bounds on the collision probability |

## Quick start

Edit `problems/<id>/Submission.lean`; keep `Spec.lean` and environment files
unchanged. A complete example for each problem is in
[`examples/<id>/Submission.lean`](../../examples/README.md).

Install [elan](https://github.com/leanprover/elan). For `shamir-bgw`, `bft`,
`ggm`, `ot-complete` and `birthday`, also install Git and Python 3.9+, and run
`python3 setup.py` in the problem folder before `lake build`. For example,
from the repository root:

```bash
cd problems/keccak256
lake build
```

Replace `keccak256` with your problem ID. `shamir-bgw`, `ggm` and
`ot-complete` use Lean <!-- c:toolchain.additional.frontier.lean lean_version -->4.37.0-rc1<!-- /c -->, which their library requires; the other packages use Lean <!-- c:toolchain.lean lean_version -->4.33.1<!-- /c -->. Each
package pins its Lean in `lean-toolchain`, and elan selects it.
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
answers are prohibited, including answers encoded in conditional branches.
Use a total, kernel-reducible implementation and a complete proof. Different
algorithms and proofs are allowed; `rfl` is not required.

For a **proof problem**:

```text
main : Statement
```

`Statement` is the fixed proposition in the problem's `Spec.lean`. Any proof is
allowed: brute-force checking, a general mathematical argument, or a mix. A proof
may contain data that the kernel checks; proof problems have no inputs, so the
ban on precomputed answers concerns computation problems. `main` may spell its
type as any proposition definitionally equal to `Statement`: the fixed
`Solution.lean` checks it at type `Statement` in the kernel, inside the scored replay.

For both kinds, code must be human-readable; compressed data and bytecode are
prohibited. Permitted proof axioms are `propext`, `Quot.sound`, and
`Classical.choice`. See the [competition's purpose and rules](../overview.md#rules).

Use only the locked dependencies. For `shamir-bgw`, `bft`, `ggm`,
`ot-complete` and `birthday`, the permitted library modules are recorded in
`evaluation/problems/<id>/dependency-lock.json`; the modules of core Lean come
with the toolchain and are always available. Additional imports may compile
locally but be unavailable in official evaluation.

## Dependencies

Each problem page links to its fixed `Spec.lean`. For a computation problem the
specification defines the required result, not the algorithm participants must
use; for a proof problem it defines the statement, not the proof. A problem with
a dependency permits the import closure of the modules its `Spec.lean` imports.

For `bft` and `birthday` that closure holds the definitions but not the
library's proof, so the proof has to be in your file. For `shamir-bgw`, `ggm`
and `ot-complete` the closure contains the library's proof of `Statement`.
Citing it is a valid submission, and it is what the example does; a better
score needs a proof that the kernel checks with less work.

## Existing Formalizations

Before a statement was fixed, we searched the libraries below for the theorem.
Where a library states it in Lean, `Statement` is the library statement,
copied verbatim. Otherwise `Statement` is written for the problem. Every
problem page names the library, file and declaration of the statement's source
or of the related results; for the computation problem these are
definitions of the hash function.

| Problem | Statement | Source or related formalizations |
| --- | --- | --- |
| `keccak256` | Written for this problem | VCVio, cslib-frontier (Keccak on byte strings) |
| `shamir-bgw` | Copied verbatim | CSLib, `Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct_view_eq_secret` and `view_indist_of_tailSampler`; cslib-frontier, `Cslib.Crypto.Protocols.MPC.BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul` and `map_restrict_evalWith_bgwDegreeReductionProtocol` |
| `shannon` | Written for this problem | CSLib, cslib-frontier, VCVio |
| `bft` | Copied verbatim | cslib-frontier, `Cslib.Distributed.Byzantine.exists_solvesByzantineAgreement_iff` |
| `ggm` | Copied verbatim | cslib-frontier, `Cslib.Crypto.PseudorandomGenerator.ggm` |
| `ot-complete` | Copied verbatim | cslib-frontier, `Cslib.Crypto.Protocols.MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime` |
| `birthday` | Copied verbatim | VCVio, `OracleComp.probEvent_cacheCollision_le_birthday_total_tight`; cslib-frontier, `Cslib.Probability.PMF.iid_injective_le_descFactorial_div_pow` |

The versions searched, in December 2026:

| Library | Repository | Commit |
| --- | --- | --- |
| Mathlib | https://github.com/leanprover-community/mathlib4 | `8ed06483` |
| CSLib | https://github.com/leanprover/cslib | `63e8565c` |
| cslib-frontier | https://github.com/cslib-community/cslib-frontier | `af09e9e4` |
| VCVio | https://github.com/Verified-zkEVM/VCV-io | `bf4a71b6` |
| Tau Ceti | https://github.com/TauCetiProject/TauCeti | `eef491c5` |
| EasyCrypt | https://github.com/EasyCrypt/easycrypt | `95e489ca` |
| CryptHOL and related entries (Isabelle AFP) | https://github.com/isabelle-prover/mirror-afp-devel | `f2b4e548` |

The libraries are pinned at the commits given on each problem page. The CSLib
theorems of `shamir-bgw` are those of commit `5d861be6`, the CSLib version that
cslib-frontier pins.

cslib-frontier requires Lean <!-- c:toolchain.additional.frontier.lean lean_version -->4.37.0-rc1<!-- /c -->. Its
statements for `shamir-bgw`, `ggm` and `ot-complete` use its own framework for
protocols and adversaries, so these three problems import it and run on that
Lean. Its statements for `bft` and `birthday` need only a few definitions on
top of Mathlib, which are copied into `Spec.lean`, and these two problems stay
on Lean <!-- c:toolchain.lean lean_version -->4.33.1<!-- /c -->: the upper bound of `birthday` is VCVio's, and VCVio has
no version for the newer Lean.

## Scoring

Acceptance requires a valid interface, permitted axioms, and a complete proof.

**Computation problems.** For each test case, measure kernel computation three times:

```text
I_i = median(instructions_i,1, instructions_i,2, instructions_i,3)
T = I_1 + I_2 + ... + I_N
```

Rank by **T, lowest first**; equal totals tie. All cases and required verification
must pass, or there is no total or rank. Correctness replay is reported
separately as **verification only** and never affects rank. Failed or unattempted
measurements show `—`, not zero; case IDs must not reveal hidden inputs.

**Proof problems.** The kernel replays the complete closure of `main` — your
proof and every declaration it depends on, including `Spec.lean`, the core
library and any pinned library, plus a small fixed set of core declarations
that the checker always includes — three times:

```text
P = median(instructions_1, instructions_2, instructions_3)
```

Rank by **P, lowest first**; equal values tie. A replay that runs out of time or
memory leaves the submission accepted but unscored. Every declaration in the
closure counts, so each library lemma or tactic-generated helper a proof uses adds
its own closure; the closure of `Statement` is a floor that every submission
shares.

There are no weights, point conversions, or cross-problem totals. See
[Evaluation](../evaluation.md) for details.
