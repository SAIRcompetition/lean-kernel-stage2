# BFT (`bft`)

## Problem Statement

Prove the Byzantine fault tolerance bound for any number of processes and any
number of faults (Pease, Shostak and Lamport 1980; Lamport, Shostak and Pease
1982; Fischer, Lynch and Merritt 1986). For `n` processes, `t` Byzantine
faults and any number of rounds `R ≥ t + 1`, some deterministic synchronous
protocol solves Byzantine agreement if and only if `n ≤ 1` or `n > 3t`.

The statement has two halves, and a proof needs both:

1. **Impossibility.** For `2 ≤ n ≤ 3t` no protocol works, whatever its state
   and message types.
2. **Construction.** For `n > 3t` (that is, `n ≥ 3t + 1`) a protocol exists.
   For `n ≤ 1` agreement is trivial.

The statement is fixed and general: it quantifies over every `n`, every `t`
and every `R ≥ t + 1`.

This is a proof problem. A computation problem has two parts: an algorithm
(`impl` with its proof) and the kernel reduction that is measured on hidden
inputs. A proof problem has only the second part: there is no algorithm to
write and no input, and the measured reduction is the kernel's check of your
proof.

The trusted statement is `Statement` in
[`Spec.lean`](../../evaluation/problems/bft/Spec.lean). It uses Lean with the
pinned Mathlib release v4.33.1.

## The Lean Statement

The definitions and the statement are copied verbatim from the library
cslib-frontier (see [Source of the Statement](#source-of-the-statement)). With
docstrings omitted:

```lean
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

namespace Cslib.Distributed.Byzantine

structure Protocol (P State Msg : Type*) where
  init : P → Bool → State
  send : ℕ → P → State → P → Msg
  update : ℕ → P → State → (P → Msg) → State
  output : P → State → Bool

namespace Protocol

variable {P S M : Type*} [DecidableEq P] (π : Protocol P S M)

def state (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool) : ℕ → P → S
  | 0, i => π.init i (x i)
  | r + 1, i => π.update r i (state F adv x r i)
      (fun j => if j ∈ F then adv r j i else π.send r j (state F adv x r j) i)

def decision (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool) (R : ℕ) (i : P) :
    Bool :=
  π.output i (π.state F adv x R i)

structure SolvesByzantineAgreement (t R : ℕ) : Prop where
  agreement : ∀ F : Finset P, F.card ≤ t → ∀ (adv : ℕ → P → P → M) (x : P → Bool),
    ∀ i ∉ F, ∀ j ∉ F, π.decision F adv x R i = π.decision F adv x R j
  validity : ∀ F : Finset P, F.card ≤ t → ∀ (adv : ℕ → P → P → M) (x : P → Bool) (v : Bool),
    (∀ i ∉ F, x i = v) → ∀ i ∉ F, π.decision F adv x R i = v

end Protocol

end Cslib.Distributed.Byzantine

open Cslib.Distributed.Byzantine in
def Statement : Prop :=
  ∀ (n t : ℕ) {R : ℕ}, t + 1 ≤ R →
    ((∃ (S M : Type) (π : Protocol (Fin n) S M), π.SolvesByzantineAgreement t R) ↔
      n ≤ 1 ∨ 3 * t < n)
```

A `Protocol P State Msg` is a deterministic synchronous protocol on the
complete graph of processes `P`. Process `i` with input bit `b` starts in
state `init i b`. In round `r + 1` it sends `send r i s j` to every process
`j`, itself included, where `s` is its state, and then moves to
`update r i s m`, where `m j` is the message it received from `j`. Its
decision in state `s` is `output i s`. Every function takes the process as an
argument, so processes may run different code.

`state F adv x r i` is the state of process `i` after `r` rounds on inputs `x`
when the processes in the finite set `F` are faulty: in round `r + 1` a faulty
process `j` sends `adv r j i` to `i`, an arbitrary message that may differ
from one receiver to the next. A receiver knows who sent each message, and
messages carry no signatures. `decision` reads the output after `R` rounds.

`SolvesByzantineAgreement t R` says that for every faulty set of at most `t`
processes, every table of faulty messages `adv` and all inputs `x`, the
correct processes agree after `R` rounds (agreement), and they decide `v` if
all of them have input `v` (validity).

`Statement` says that for `R ≥ t + 1` such a protocol on the processes
`Fin n`, with some state and message types, exists exactly when `n ≤ 1` or
`3t < n`.

## Source of the Statement

| Item | Library | File | Name |
| --- | --- | --- | --- |
| Definitions | cslib-frontier | `CslibFrontier/Computability/Distributed/Byzantine/Basic.lean` | `Cslib.Distributed.Byzantine.Protocol`, `Protocol.state`, `Protocol.decision`, `Protocol.SolvesByzantineAgreement` |
| Statement | cslib-frontier | `CslibFrontier/Computability/Distributed/Byzantine/RecursiveOralMessages.lean` | `Cslib.Distributed.Byzantine.exists_solvesByzantineAgreement_iff` |

The copy is from
[cslib-frontier](https://github.com/cslib-community/cslib-frontier) at commit
`af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`. The four definitions and their
docstrings are copied character for character, apart from the module-system
keywords (`@[expose]`, `public section`), which a file that is not a Lean
module does not use. The differences are in the wrapping:

- The statement is a definition of type `Prop` (`Statement`) with its own
  docstring and no proof. The theorem's binders
  `(n t : ℕ) {R : ℕ} (hR : t + 1 ≤ R)` become
  `∀ (n t : ℕ) {R : ℕ}, t + 1 ≤ R →`, and the equivalence that follows, itself
  unchanged, is put in parentheses, because `→` binds tighter than `↔`.
- The library's module header and its import of other cslib-frontier files
  are replaced by three Mathlib imports, and the namespace is closed after the
  four definitions; `Statement` opens it with `open … in`. The library file's
  other declarations are not copied.
- cslib-frontier itself is not a dependency (it needs a newer Lean). The
  copied definitions use only Mathlib's `Finset`; the two `Fintype` modules
  are imported so that proofs may use them.

The library proves the two halves as
`Cslib.Distributed.Byzantine.Protocol.not_solvesByzantineAgreement`
(`NodeBound.lean`, no protocol for `2 ≤ n ≤ 3t`) and
`Cslib.Distributed.Byzantine.solvesByzantineAgreement_om`
(`RecursiveOralMessages.lean`, the oral-messages protocol for `n > 3t`).

Related results:

| Library | File | Theorem | What it states |
| --- | --- | --- | --- |
| cslib-frontier | `CslibFrontier/Computability/Distributed/Byzantine/RoundBound.lean` | `Cslib.Distributed.Byzantine.Protocol.not_solvesByzantineAgreement_of_rounds_le` | No protocol on `n ≥ 2` processes tolerates `t` faults in `R ≤ t` rounds (after Fischer and Lynch 1982) |
| cslib-frontier | same file | `Cslib.Distributed.Byzantine.exists_solvesByzantineAgreement_iff_full` | The characterization in both parameters: a protocol exists exactly when `n ≤ 1`, or `3t < n` and `t + 1 ≤ R` |
| CSLib | `Cslib/Computability/Distributed/FLP/Impossibility.lean` | `Cslib.FLP.Consensus.ge_one_not_exists` | A different result: with at least two processes, no asynchronous consensus algorithm tolerates `f ≥ 1` crash faults (Fischer, Lynch and Paterson 1985) |

This problem states the bound on the number of processes and takes
`R ≥ t + 1` as a hypothesis; the round bound is not part of it. We found no
formalization of the bound in Mathlib, CSLib or VCVio.

## Constraints and Scoring

There are no test cases. The judge replays the complete closure of `main`, plus a
small fixed set of core declarations that the checker always includes, three
times, and the score `P` is the median instruction count, lowest first. Every
declaration in the closure counts, including the Mathlib lemmas and
tactic-generated helpers a proof uses; the closure of `Statement` and the fixed
set form a floor that every submission shares.

| Check | Limit |
| --- | ---: |
| Watchdog per replay | <!-- c:judge.correctness_replay_timeout_seconds s -->300 s<!-- /c --> |

Memory: **<!-- c:problems.bft.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#evaluation-process) apply.

## Submission Requirements

Submit one `Submission.lean` with this declaration inside `namespace Submission`:

```text
main : Statement
```

Prove `Statement` exactly as given in `Spec.lean`; there is no `impl` to write.
You may use the import closure of the modules that `Spec.lean` imports
(`Mathlib.Data.Fintype.Card`, `Mathlib.Data.Fintype.EquivFin` and
`Mathlib.Data.Finset.Card` from the pinned Mathlib), and no imports outside
it. The [shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

The [starter](../../problems/bft/Submission.lean) is `theorem main : Statement := sorry`.
The [complete example](../../examples/bft/Submission.lean) proves both halves;
it is the cslib-frontier proof, ported to this toolchain.

- **Impossibility** is the covering argument of Fischer, Lynch and Merritt.
  The processes are split into three groups `A`, `B`, `C` of at most `t`
  processes each. Two copies of the network, one with all inputs `0` and one
  with all inputs `1`, are wired so that every edge between `A` and `C`
  crosses between the copies; for single processes this is the hexagon. Any
  two adjacent groups see exactly what they would see in a run of the original
  network in which the third group is faulty. Validity fixes the decisions of
  `C` in copy `0` and of `A` in copy `1`, and agreement between those two
  groups then fails.
- **Construction** is the oral-messages algorithm `OM(t)` of Lamport, Shostak
  and Pease, run by every process as commander in parallel through exponential
  information gathering. Each process keeps a tree of relayed values indexed
  by relay paths, sends its whole tree every round, and after `t + 1` rounds
  takes recursive strict majorities. Two lemmas carry the proof: a correct
  commander's value is obtained by every correct process, and all correct
  processes obtain the same value for every commander.
- For `n ≤ 1` every process decides its own input.

Install Git, Python 3.9+, and `elan`, then run from the repository root:

```bash
cd problems/bft
python3 setup.py
lake build
```

Setup prepares the pinned dependencies and initially needs network access.
Edit only `Submission.lean`. Warnings are errors in the participant package, so
the starter's `sorry` fails `lake build` until the proof is complete.
`lake build` checks the proof, not official acceptance or score. See the
[participant guide](../../problems/bft/README.md) and
[optional kernel evaluation](../../evaluation/README.md).
