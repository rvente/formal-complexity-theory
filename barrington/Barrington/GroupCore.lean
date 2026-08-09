/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Mathlib

/-!
# The `S5` group core of Barrington's theorem

The heart of Barrington's construction is a purely group-theoretic fact about the
symmetric group `S5`: there exist 5-cycles `alpha`, `beta` whose commutator
`⁅alpha, beta⁆` is again a 5-cycle.  This is impossible in a solvable group; it
works in `S5` precisely because `A5` is perfect.  We exhibit explicit witnesses
and check everything by `decide`.

We say a permutation is a *5-cycle* if it is conjugate to the standard cycle
`alpha = (0 1 2 3 4)` (`IsFiveCycle`).  This conjugacy-based definition is all
Barrington's construction needs: the induction renormalizes the output cycle of
a branching program by conjugation, and conjugacy gives exactly the required
change-of-cycle witnesses.

Main results:
* `isFiveCycle_beta`, `isFiveCycle_commutator` — the witnesses, by `decide`.
* `commutator_ite` — the AND-gadget identity: if `u = alpha^[g]` and
  `v = beta^[h]` encode Booleans `g`, `h`, then `⁅u, v⁆` encodes `g && h`.
* `IsFiveCycle.exists_conj` — any two 5-cycles are explicitly conjugate.
-/

namespace Barrington

open scoped commutatorElement

/-- The symmetric group on five points, realized as permutations of `Fin 5`. -/
abbrev S5 : Type := Equiv.Perm (Fin 5)

/-- The standard 5-cycle `(0 1 2 3 4)`. -/
def alpha : S5 := ([0, 1, 2, 3, 4] : List (Fin 5)).formPerm

/-- The 5-cycle `(0 1 3 4 2)`, chosen so that `⁅alpha, beta⁆` is again a
5-cycle. -/
def beta : S5 := ([0, 1, 3, 4, 2] : List (Fin 5)).formPerm

/-- A permutation of `Fin 5` is a *5-cycle* iff it is conjugate to the standard
5-cycle `alpha`. -/
def IsFiveCycle (σ : S5) : Prop := IsConj alpha σ

theorem alpha_ne_one : alpha ≠ 1 := by decide

theorem isFiveCycle_alpha : IsFiveCycle alpha := IsConj.refl _

/-- `beta` is a 5-cycle: conjugation by the 3-cycle `(2 3 4)` carries `alpha`
to `beta`. -/
theorem isFiveCycle_beta : IsFiveCycle beta :=
  isConj_iff.mpr ⟨([2, 3, 4] : List (Fin 5)).formPerm, by decide⟩

/-- **The key fact needing non-solvability of `S5`**: the commutator of the
5-cycles `alpha` and `beta` is again a 5-cycle (namely `(0 4 1 3 2)`);
conjugation by the 3-cycle `(1 4 2)` carries `alpha` to it. -/
theorem isFiveCycle_commutator : IsFiveCycle ⁅alpha, beta⁆ :=
  isConj_iff.mpr ⟨([1, 4, 2] : List (Fin 5)).formPerm, by decide⟩

theorem commutator_ne_one : ⁅alpha, beta⁆ ≠ 1 := by decide

/-- A 5-cycle is not the identity. -/
theorem IsFiveCycle.ne_one {σ : S5} (h : IsFiveCycle σ) : σ ≠ 1 := by
  rintro rfl
  obtain ⟨γ, hγ⟩ := isConj_iff.mp h
  apply alpha_ne_one
  calc alpha = γ⁻¹ * (γ * alpha * γ⁻¹) * γ := by group
    _ = γ⁻¹ * 1 * γ := by rw [hγ]
    _ = 1 := by group

/-- Conjugates of a 5-cycle are 5-cycles. -/
theorem IsFiveCycle.conj {σ : S5} (h : IsFiveCycle σ) (γ : S5) :
    IsFiveCycle (γ * σ * γ⁻¹) :=
  h.trans (isConj_iff.mpr ⟨γ, rfl⟩)

/-- The inverse of a 5-cycle is a 5-cycle: `alpha⁻¹` is the conjugate of
`alpha` by `(1 4)(2 3)`, and conjugation commutes with inversion. -/
theorem IsFiveCycle.inv {σ : S5} (h : IsFiveCycle σ) : IsFiveCycle σ⁻¹ := by
  obtain ⟨γ, hγ⟩ := isConj_iff.mp h
  have h₁ : IsFiveCycle alpha⁻¹ :=
    isConj_iff.mpr ⟨Equiv.swap 1 4 * Equiv.swap 2 3, by decide⟩
  exact h₁.trans (isConj_iff.mpr ⟨γ, by rw [← hγ]; group⟩)

/-- Any two 5-cycles are conjugate, with an explicit conjugator. -/
theorem IsFiveCycle.exists_conj {σ τ : S5} (hσ : IsFiveCycle σ)
    (hτ : IsFiveCycle τ) : ∃ γ : S5, γ * σ * γ⁻¹ = τ :=
  isConj_iff.mp (hσ.symm.trans hτ)

/-! ### Agreement with mathlib's cycle-type machinery

`IsFiveCycle` was defined by conjugacy to `alpha` because that is exactly what
the construction uses, but it agrees with the standard characterization "cycle
type `{5}`". -/

theorem cycleType_alpha : alpha.cycleType = {5} := by decide

theorem cycleType_commutator : Equiv.Perm.cycleType ⁅alpha, beta⁆ = {5} := by
  decide

/-- Being a 5-cycle in our conjugacy sense is the same as having cycle type
`{5}`. -/
theorem isFiveCycle_iff_cycleType {σ : S5} :
    IsFiveCycle σ ↔ σ.cycleType = {5} := by
  rw [IsFiveCycle, Equiv.Perm.isConj_iff_cycleType_eq, cycleType_alpha, eq_comm]

/-- **The AND-gadget identity.**  If `u` encodes the Boolean `g` relative to
the 5-cycle `σ` (`u = σ` if `g` is true, `u = 1` otherwise) and `v` encodes `h`
relative to `τ`, then the commutator `⁅u, v⁆` encodes `g && h` relative to
`⁅σ, τ⁆`. -/
theorem commutator_ite (σ τ : S5) (g h : Bool) :
    ⁅(if g then σ else 1), (if h then τ else 1)⁆ =
      if g && h then ⁅σ, τ⁆ else 1 := by
  cases g <;> cases h <;> simp [commutatorElement_def]

end Barrington
