/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.Abelian
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Stage 0 of the Barrington–Straubing–Thérien ladder: AND survives only in `[G,G]`

`Abelian.lean` proves that a program over a monoid `M` with pairwise-commuting
instruction values cannot `δ`-compute AND (for `δ ≠ 1`).  This file promotes
that fact to a statement about an *arbitrary* group `G`, with no commutativity
hypothesis on `P` itself:

* `MInstr.map` / `MProgram.mapHom` — push a program along a monoid
  homomorphism `φ : M →* N`, instruction by instruction.
* `MProgram.eval_mapHom` — evaluation commutes with `mapHom`:
  `(P.mapHom φ).eval x = φ (P.eval x)`.
* `MProgram.gComputes.mapHom` — hence `gComputes` is preserved, sending the
  accept value `δ` to `φ δ`.
* `MProgram.gComputes_and_mem_commutator` / `_or_mem_commutator` — the main
  results: for **any** group `G`, if `P : MProgram G n` `δ`-computes AND (or
  OR) of `n ≥ 2` bits, then `δ ∈ commutator G`.

The proof composes `P` with the canonical projection
`Abelianization.of : G →* Abelianization G`.  `Abelianization G` is a
`CommGroup`, so `Abelian.lean`'s `gComputes_and_eq_one` forces
`Abelianization.of δ = 1`, i.e. `δ ∈ (Abelianization.of).ker`, which is
exactly `commutator G` (`Abelianization.ker_of`).

This is stage 0 of the Barrington–Straubing–Thérien induction: every quotient
of `G` by a term of the derived series is itself a group, and composing with
*its* abelianization map repeats the same argument one level down.  Iterating
shows that an `MProgram` over `G` can only `δ`-compute AND (for `δ ≠ 1`, and
with unbounded fan-in at each level) if `G` is non-solvable — the derived
series of a solvable group terminates at `1`, so the accept value is forced
out of every term of the series in turn.  Formalizing the full induction is
future work; here we nail down the base case, done in complete generality
(no length bound on `P`, no bound relating fan-in to derived length).
-/

namespace Barrington

variable {n : ℕ} {M N : Type*}

namespace MInstr

/-- Push an instruction along a monoid homomorphism, applying `φ` to both
branch values. -/
def map [MulOneClass M] [MulOneClass N] (φ : M →* N) (ins : MInstr M n) : MInstr N n :=
  ⟨ins.var, φ ins.ifFalse, φ ins.ifTrue⟩

@[simp] theorem map_eval [MulOneClass M] [MulOneClass N] (φ : M →* N) (ins : MInstr M n)
    (x : Fin n → Bool) : (ins.map φ).eval x = φ (ins.eval x) := by
  unfold MInstr.eval MInstr.map
  split <;> rfl

end MInstr

namespace MProgram

/-- Push a program along a monoid homomorphism, instruction by instruction. -/
def mapHom [MulOneClass M] [MulOneClass N] (φ : M →* N) (P : MProgram M n) : MProgram N n :=
  P.map (MInstr.map φ)

@[simp] theorem eval_mapHom [Monoid M] [Monoid N] (φ : M →* N) (P : MProgram M n)
    (x : Fin n → Bool) : (P.mapHom φ).eval x = φ (P.eval x) := by
  induction P with
  | nil => simp [MProgram.mapHom]
  | cons ins P ih =>
      simp only [MProgram.mapHom, List.map_cons] at ih ⊢
      simp [MProgram.eval_cons, ih, map_mul]

theorem gComputes.mapHom [Monoid M] [Monoid N] {φ : M →* N} {P : MProgram M n}
    {f : (Fin n → Bool) → Bool} {δ : M} (h : P.gComputes f δ) :
    (P.mapHom φ).gComputes f (φ δ) := by
  intro x
  rw [MProgram.eval_mapHom, h x]
  split <;> simp

/-- All values commute automatically when the target monoid is commutative. -/
theorem CommValues_of_comm [CommMonoid N] (P : MProgram N n) : P.CommValues :=
  fun _ _ _ _ a _ b _ => mul_comm a b

/-- **Stage 0 of the BST ladder, AND case.**  Over *any* group `G`, with no
commutativity hypothesis on `P` and no length bound, a program that
`δ`-computes the `n`-ary AND (`n ≥ 2`) has `δ` in the commutator subgroup of
`G`.  Composing with `Abelianization.of` lands the program in the commutative
group `Abelianization G`, where `Abelian.lean`'s `gComputes_and_eq_one`
applies unconditionally. -/
theorem gComputes_and_mem_commutator [Group G] (hn : 2 ≤ n) {P : MProgram G n}
    {δ : G} (h : P.gComputes (fun x => decide (∀ i, x i = true)) δ) :
    δ ∈ commutator G := by
  have h' := h.mapHom (φ := Abelianization.of)
  have := gComputes_and_eq_one hn (CommValues_of_comm (P.mapHom Abelianization.of)) h'
  rwa [← MonoidHom.mem_ker, Abelianization.ker_of] at this

/-- **Stage 0 of the BST ladder, OR case.**  Same statement for OR. -/
theorem gComputes_or_mem_commutator [Group G] (hn : 2 ≤ n) {P : MProgram G n}
    {δ : G} (h : P.gComputes (fun x => decide (∃ i, x i = true)) δ) :
    δ ∈ commutator G := by
  have h' := h.mapHom (φ := Abelianization.of)
  have := gComputes_or_eq_one hn (CommValues_of_comm (P.mapHom Abelianization.of)) h'
  rwa [← MonoidHom.mem_ker, Abelianization.ker_of] at this

end MProgram

/-! ### Sanity check: the width-5 reading is consistent with `A₅` -/

/-- A width-5 permutation program computing the `n`-ary AND (`n ≥ 2`) has an
accept value lying in `commutator S5 = alternatingGroup (Fin 5)` — i.e. an
*even* permutation.  This is a sanity check, not a contradiction: Barrington's
gadget uses a 5-cycle, which is indeed even. -/
theorem Program.computes_and_value_mem_commutator (hn : 2 ≤ n) {P : Program n} {σ : S5}
    (hg : P.gComputes (andFun n) σ) : σ ∈ commutator S5 := by
  have hg' : P.toM.gComputes (fun x => decide (∀ i, x i = true)) σ := by
    intro x
    rw [Program.eval_toM, hg x, andFun_eq_decide]
  exact MProgram.gComputes_and_mem_commutator hn hg'

end Barrington

