/-
# GeneralAttainment — the attainment side of the projective-abelianness law, for ALL finite groups

`research/FRAMEWORK.md` §2.2m states the general attainment theorem: every projectively-abelian
irreducible unitary representation of a finite group attains the Schur ceiling, `s = 1/√d`,
via a flat pair. The paper proof routes through three classical debts: (i) the symplectic
classification of the commutator bicharacter, (ii) `H²_sym(A, U(1)) = 0` (cocycle
normalization), (iii) the Schrödinger-model transport. This file machine-checks the theorem
by a route that makes debt (ii) — and the entire model-classification apparatus —
**unnecessary**: for *attainment* one never needs to classify `ρ` up to equivalence. From the
Lagrangian decomposition alone (debt (i), machine-checked in
`Playground/SymplecticClassification.lean` in "Lagrangian pair" form), the flat pair is built
*inside the given representation*:

* Let `Z' := scalarSubgroup ρ` (the elements acting as scalars) and `A := G ⧸ Z'`. Projective
  abelianness makes `A` abelian, and the commutator scalars `β̃(x,y)` (the scalar of
  `ρ ⁅x,y⁆`) descend to a nondegenerate alternating bicharacter `β̄` on `A` — nondegeneracy is
  exactly the Schur commutant lemma (`CommonEigenvector.scalar_of_commute`).
* The Lagrangian decomposition gives complementary isotropic `B̄, C̄ ≤ A` pairing perfectly.
* `w` := a common eigenvector (normalized) of the commuting family `ρ(preimage of B̄)`
  (`CommonEigenvector.exists_common_eigenvector_subgroup`); the orbit
  `{ρ(lift c̄) w : c̄ ∈ C̄}` is **orthonormal** — distinct `C̄`-elements give distinct
  eigencharacters under the `B̄`-family, by the perfect pairing — and
  `v` := its normalized sum.
* Every `g` factors as `(lift b̄)(lift c̄)z₀` with `z₀` scalar, so `ρ g w` is a unimodular
  phase times `ρ(lift c̄) w`, whence `‖⟪v, ρ g w⟫‖ = 1/√|C̄|` for **every** `g` — a flat pair
  with constant `1/√|C̄|`.
* No counting is ever needed: `SchurCeiling.sum_sq_coefficient_eq` (`E_g ‖ζ‖² = 1/d`) forces
  `|C̄| = d` after the fact, so the constant *is* `1/√d`.

Main results:
* `general_attainment` : projectively abelian ⇒ ∃ unit `v w`, `‖⟪v, ρ g w⟫‖ = 1/√d` for all
  `g` (the flat pair).
* `general_attainment_l1` : the L¹ form — the Schur ceiling `|G|/√d` is attained exactly
  (via `SchurCeiling.flat_iff_l1_eq`).

Together with `GeneralConverse.lean` (the gap side) this completes the Lean certification of
the projective-abelianness law's attainment side for every finite group — subsuming the
instance files (`QuadraticPhase.lean`'s Q₈, `HeisenbergPhase.lean`'s 3^{1+2},
`SchrodingerFlat.lean`'s cyclic-Heisenberg family) in one general theorem.

Green, zero `sorry`, no new axioms — see the `#print axioms` lines at the bottom.
-/
import Playground.SchurCeiling
import Playground.CommonEigenvector
import Playground.SymplecticClassification
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped InnerProductSpace ComplexConjugate BigOperators commutatorElement
open Finset

noncomputable section

namespace GeneralAttainment

variable {G : Type*} [Group G]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (ρ : Representation ℂ G V)

/-! ## Basic `ρ` helpers (bundled `Representation` form) -/

theorem rho_mul_apply (x y : G) (u : V) : ρ (x * y) u = ρ x (ρ y u) := by
  rw [map_mul]; rfl

theorem rho_one_apply (u : V) : ρ 1 u = u := by
  rw [map_one]; rfl

theorem rho_inv_apply (g : G) (u : V) : ρ g⁻¹ (ρ g u) = u := by
  rw [← rho_mul_apply, inv_mul_cancel, rho_one_apply]

theorem rho_ne_zero (g : G) {u : V} (hu : u ≠ 0) : ρ g u ≠ 0 := by
  intro h0
  apply hu
  rw [← rho_inv_apply ρ g u, h0, map_zero]

/-- Two scalars agreeing on a single nonzero vector are equal. -/
theorem smul_cancel {c c' : ℂ} {v : V} (hv : v ≠ 0) (h : c • v = c' • v) : c = c' := by
  have hsub : (c - c') • v = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp hsub with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hv

/-- Norm preservation from unitarity. -/
theorem rho_isometry (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : G) (x : V) : ‖ρ g x‖ = ‖x‖ := by
  have h := hU g x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h5 : (‖ρ g x‖ : ℝ) ^ 2 = (‖x‖ : ℝ) ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h5

/-- The scalar of a unitary scalar action is unimodular. -/
theorem scalar_norm_one [Nontrivial V]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    {g : G} {c : ℂ} (hc : ∀ v : V, ρ g v = c • v) : ‖c‖ = 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have h1 : ‖ρ g u‖ = ‖u‖ := rho_isometry ρ hU g u
  rw [hc u, norm_smul] at h1
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  field_simp at h1
  exact h1

/-! ## Projective abelianness, the scalar subgroup, and the commutator scalar -/

/-- **Projective abelianness**: every commutator acts as a scalar. -/
def ProjectivelyAbelian : Prop := ∀ x y : G, ∃ c : ℂ, ∀ v : V, ρ ⁅x, y⁆ v = c • v

/-- The subgroup of elements acting as scalars (`Z'` in FRAMEWORK §2.2m). -/
def scalarSubgroup : Subgroup G where
  carrier := {g : G | ∃ c : ℂ, ∀ v : V, ρ g v = c • v}
  one_mem' := ⟨1, fun v => by rw [rho_one_apply, one_smul]⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c * c', fun v => by
      rw [rho_mul_apply, hc' v, map_smul, hc v, smul_smul, mul_comm c' c]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    by_cases hc0 : c = 0
    · refine ⟨0, fun v => ?_⟩
      have hv0 : v = 0 := by
        have h1 : ρ a (ρ a⁻¹ v) = v := by
          rw [← rho_mul_apply, mul_inv_cancel, rho_one_apply]
        rw [hc (ρ a⁻¹ v), hc0, zero_smul] at h1
        exact h1.symm
      rw [hv0, map_zero, zero_smul]
    · refine ⟨c⁻¹, fun v => ?_⟩
      have h1 : ρ a (ρ a⁻¹ v) = v := by
        rw [← rho_mul_apply, mul_inv_cancel, rho_one_apply]
      rw [hc (ρ a⁻¹ v)] at h1
      rw [eq_inv_smul_iff₀ hc0]
      exact h1

theorem mem_scalarSubgroup {g : G} :
    g ∈ scalarSubgroup ρ ↔ ∃ c : ℂ, ∀ v : V, ρ g v = c • v := Iff.rfl

instance scalarSubgroup_normal : (scalarSubgroup ρ).Normal := by
  constructor
  rintro a ⟨c, hc⟩ g
  refine ⟨c, fun v => ?_⟩
  have h1 : ρ g (ρ g⁻¹ v) = v := by
    rw [← rho_mul_apply, mul_inv_cancel, rho_one_apply]
  rw [rho_mul_apply, rho_mul_apply, hc (ρ g⁻¹ v), map_smul, h1]

theorem commutator_mem_scalar (hPA : ProjectivelyAbelian ρ) (x y : G) :
    ⁅x, y⁆ ∈ scalarSubgroup ρ := hPA x y

/-- The commutator scalar `β̃(x, y)`: the scalar by which `ρ ⁅x, y⁆` acts. -/
def beta (hPA : ProjectivelyAbelian ρ) (x y : G) : ℂ := (hPA x y).choose

theorem beta_spec (hPA : ProjectivelyAbelian ρ) (x y : G) (v : V) :
    ρ ⁅x, y⁆ v = beta ρ hPA x y • v := (hPA x y).choose_spec v

/-- **The workhorse commutation relation**: `ρ x ρ y = β̃(x,y) · ρ y ρ x` pointwise. -/
theorem comm_rel (hPA : ProjectivelyAbelian ρ) (x y : G) (u : V) :
    ρ x (ρ y u) = beta ρ hPA x y • ρ y (ρ x u) := by
  have h := beta_spec ρ hPA x y (ρ y (ρ x u))
  have hgrp : ⁅x, y⁆ * (y * x) = x * y := by
    rw [commutatorElement_def]; group
  calc ρ x (ρ y u) = ρ (x * y) u := (rho_mul_apply ρ x y u).symm
    _ = ρ (⁅x, y⁆ * (y * x)) u := by rw [hgrp]
    _ = ρ ⁅x, y⁆ (ρ (y * x) u) := rho_mul_apply ρ _ _ u
    _ = ρ ⁅x, y⁆ (ρ y (ρ x u)) := by rw [rho_mul_apply ρ y x u]
    _ = beta ρ hPA x y • ρ y (ρ x u) := h

section NontrivialV

variable [Nontrivial V]

theorem beta_ne_zero (hPA : ProjectivelyAbelian ρ) (x y : G) : beta ρ hPA x y ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  intro h0
  have h := beta_spec ρ hPA x y u
  rw [h0, zero_smul] at h
  exact rho_ne_zero ρ _ hu h

theorem beta_alt (hPA : ProjectivelyAbelian ρ) (x : G) : beta ρ hPA x x = 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have h := beta_spec ρ hPA x x u
  have hxx : ⁅x, x⁆ = (1 : G) := by rw [commutatorElement_def]; group
  rw [hxx, rho_one_apply] at h
  have h' : beta ρ hPA x x • u = (1 : ℂ) • u := by rw [one_smul]; exact h.symm
  exact smul_cancel hu h'

theorem beta_mul_left (hPA : ProjectivelyAbelian ρ) (x y z : G) :
    beta ρ hPA (x * y) z = beta ρ hPA x z * beta ρ hPA y z := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have h1 : ρ (x * y) (ρ z u) = beta ρ hPA (x * y) z • ρ z (ρ (x * y) u) :=
    comm_rel ρ hPA (x * y) z u
  have h2 : ρ (x * y) (ρ z u)
      = (beta ρ hPA x z * beta ρ hPA y z) • ρ z (ρ (x * y) u) := by
    calc ρ (x * y) (ρ z u) = ρ x (ρ y (ρ z u)) := rho_mul_apply ρ x y _
      _ = ρ x (beta ρ hPA y z • ρ z (ρ y u)) := by rw [comm_rel ρ hPA y z u]
      _ = beta ρ hPA y z • ρ x (ρ z (ρ y u)) := map_smul _ _ _
      _ = beta ρ hPA y z • (beta ρ hPA x z • ρ z (ρ x (ρ y u))) := by
          rw [comm_rel ρ hPA x z (ρ y u)]
      _ = (beta ρ hPA x z * beta ρ hPA y z) • ρ z (ρ x (ρ y u)) := by
          rw [smul_smul, mul_comm (beta ρ hPA y z)]
      _ = (beta ρ hPA x z * beta ρ hPA y z) • ρ z (ρ (x * y) u) := by
          rw [rho_mul_apply ρ x y u]
  have hW : ρ z (ρ (x * y) u) ≠ 0 := rho_ne_zero ρ z (rho_ne_zero ρ _ hu)
  exact smul_cancel hW (h1.symm.trans h2)

theorem beta_mul_right (hPA : ProjectivelyAbelian ρ) (x y z : G) :
    beta ρ hPA x (y * z) = beta ρ hPA x y * beta ρ hPA x z := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have h1 : ρ x (ρ (y * z) u) = beta ρ hPA x (y * z) • ρ (y * z) (ρ x u) :=
    comm_rel ρ hPA x (y * z) u
  have h2 : ρ x (ρ (y * z) u)
      = (beta ρ hPA x y * beta ρ hPA x z) • ρ (y * z) (ρ x u) := by
    calc ρ x (ρ (y * z) u) = ρ x (ρ y (ρ z u)) := by rw [rho_mul_apply ρ y z u]
      _ = beta ρ hPA x y • ρ y (ρ x (ρ z u)) := comm_rel ρ hPA x y _
      _ = beta ρ hPA x y • ρ y (beta ρ hPA x z • ρ z (ρ x u)) := by
          rw [comm_rel ρ hPA x z u]
      _ = beta ρ hPA x y • (beta ρ hPA x z • ρ y (ρ z (ρ x u))) := by rw [map_smul]
      _ = (beta ρ hPA x y * beta ρ hPA x z) • ρ y (ρ z (ρ x u)) := smul_smul _ _ _
      _ = (beta ρ hPA x y * beta ρ hPA x z) • ρ (y * z) (ρ x u) := by
          rw [rho_mul_apply ρ y z (ρ x u)]
  have hW : ρ (y * z) (ρ x u) ≠ 0 := rho_ne_zero ρ _ (rho_ne_zero ρ _ hu)
  exact smul_cancel hW (h1.symm.trans h2)

/-- `β̃` is trivial when its first argument acts as a scalar. -/
theorem beta_scalar_left (hPA : ProjectivelyAbelian ρ) {z : G}
    (hz : z ∈ scalarSubgroup ρ) (y : G) : beta ρ hPA z y = 1 := by
  obtain ⟨c, hc⟩ := hz
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hcne : c ≠ 0 := by
    intro h0
    apply rho_ne_zero ρ z hu
    rw [hc u, h0, zero_smul]
  -- ρ z ρ y u = c • ρ y u  and  ρ z ρ y u = β̃(z,y) • ρ y (ρ z u) = β̃(z,y)·c • ρ y u
  have h1 : ρ z (ρ y u) = c • ρ y u := hc (ρ y u)
  have h2 : ρ z (ρ y u) = (beta ρ hPA z y * c) • ρ y u := by
    rw [comm_rel ρ hPA z y u, hc u, map_smul, smul_smul]
  have hW : ρ y u ≠ 0 := rho_ne_zero ρ y hu
  have heq := smul_cancel hW (h1.symm.trans h2)
  have heq' : beta ρ hPA z y * c = 1 * c := by rw [one_mul]; exact heq.symm
  exact mul_right_cancel₀ hcne heq'

/-- `β̃` is trivial when its second argument acts as a scalar. -/
theorem beta_scalar_right (hPA : ProjectivelyAbelian ρ) (x : G) {z : G}
    (hz : z ∈ scalarSubgroup ρ) : beta ρ hPA x z = 1 := by
  obtain ⟨c, hc⟩ := hz
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hcne : c ≠ 0 := by
    intro h0
    apply rho_ne_zero ρ z hu
    rw [hc u, h0, zero_smul]
  have h1 : ρ x (ρ z u) = c • ρ x u := by rw [hc u, map_smul]
  have h2 : ρ x (ρ z u) = (beta ρ hPA x z * c) • ρ x u := by
    rw [comm_rel ρ hPA x z u, hc (ρ x u), smul_smul]
  have hW : ρ x u ≠ 0 := rho_ne_zero ρ x hu
  have heq := smul_cancel hW (h1.symm.trans h2)
  have heq' : beta ρ hPA x z * c = 1 * c := by rw [one_mul]; exact heq.symm
  exact mul_right_cancel₀ hcne heq'

/-- Coset invariance: `β̃` only depends on the `Z'`-cosets of its arguments. -/
theorem beta_coset_invariant (hPA : ProjectivelyAbelian ρ) (x y : G) {z z' : G}
    (hz : z ∈ scalarSubgroup ρ) (hz' : z' ∈ scalarSubgroup ρ) :
    beta ρ hPA (x * z) (y * z') = beta ρ hPA x y := by
  rw [beta_mul_left ρ hPA, beta_mul_right ρ hPA x y z', beta_mul_right ρ hPA z y z',
    beta_scalar_left ρ hPA hz, beta_scalar_right ρ hPA x hz',
    beta_scalar_right ρ hPA z hz', mul_one, mul_one, mul_one]

/-- `β̃` is unimodular (given unitarity). -/
theorem beta_norm_one (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hPA : ProjectivelyAbelian ρ) (x y : G) : ‖beta ρ hPA x y‖ = 1 :=
  scalar_norm_one ρ hU (beta_spec ρ hPA x y)

/-! ## Descent to the quotient `A := G ⧸ Z'` -/

/-- `β̃` as a `ℂˣ`-valued function. -/
def betaU (hPA : ProjectivelyAbelian ρ) (x y : G) : ℂˣ :=
  Units.mk0 (beta ρ hPA x y) (beta_ne_zero ρ hPA x y)

@[simp] theorem betaU_val (hPA : ProjectivelyAbelian ρ) (x y : G) :
    (betaU ρ hPA x y : ℂ) = beta ρ hPA x y := rfl

/-- The descended bicharacter on `G ⧸ Z'`, defined on canonical representatives. -/
def betaBar (hPA : ProjectivelyAbelian ρ) (q q' : G ⧸ scalarSubgroup ρ) : ℂˣ :=
  betaU ρ hPA q.out q'.out

/-- Computation rule for `betaBar` on `mk`-representatives. -/
theorem betaBar_mk (hPA : ProjectivelyAbelian ρ) (x y : G) :
    betaBar ρ hPA (QuotientGroup.mk x) (QuotientGroup.mk y) = betaU ρ hPA x y := by
  have hx : (QuotientGroup.mk (QuotientGroup.mk (s := scalarSubgroup ρ) x).out :
      G ⧸ scalarSubgroup ρ) = QuotientGroup.mk x := QuotientGroup.out_eq' _
  have hy : (QuotientGroup.mk (QuotientGroup.mk (s := scalarSubgroup ρ) y).out :
      G ⧸ scalarSubgroup ρ) = QuotientGroup.mk y := QuotientGroup.out_eq' _
  rw [QuotientGroup.eq] at hx hy
  -- hx : (out)⁻¹ * x ∈ Z'  wait, direction: mk out = mk x ↔ out⁻¹ * x ∈ Z'
  apply Units.ext
  rw [betaBar, betaU_val, betaU_val]
  have hxo : (QuotientGroup.mk (s := scalarSubgroup ρ) x).out
      = x * (x⁻¹ * (QuotientGroup.mk (s := scalarSubgroup ρ) x).out) := by group
  have hyo : (QuotientGroup.mk (s := scalarSubgroup ρ) y).out
      = y * (y⁻¹ * (QuotientGroup.mk (s := scalarSubgroup ρ) y).out) := by group
  rw [hxo, hyo]
  exact beta_coset_invariant ρ hPA x y
    (by
      have := hx
      -- need x⁻¹ * out ∈ Z'; hx gives out⁻¹ * x ∈ Z'; use inv_mem
      have h' := (scalarSubgroup ρ).inv_mem this
      simpa using h')
    (by
      have h' := (scalarSubgroup ρ).inv_mem hy
      simpa using h')

theorem betaBar_mul_left (hPA : ProjectivelyAbelian ρ) (q q' q'' : G ⧸ scalarSubgroup ρ) :
    betaBar ρ hPA (q * q') q'' = betaBar ρ hPA q q'' * betaBar ρ hPA q' q'' := by
  induction q using QuotientGroup.induction_on with | _ x =>
  induction q' using QuotientGroup.induction_on with | _ y =>
  induction q'' using QuotientGroup.induction_on with | _ z =>
  rw [← QuotientGroup.mk_mul, betaBar_mk, betaBar_mk, betaBar_mk]
  apply Units.ext
  rw [Units.val_mul, betaU_val, betaU_val, betaU_val]
  exact beta_mul_left ρ hPA x y z

theorem betaBar_mul_right (hPA : ProjectivelyAbelian ρ) (q q' q'' : G ⧸ scalarSubgroup ρ) :
    betaBar ρ hPA q (q' * q'') = betaBar ρ hPA q q' * betaBar ρ hPA q q'' := by
  induction q using QuotientGroup.induction_on with | _ x =>
  induction q' using QuotientGroup.induction_on with | _ y =>
  induction q'' using QuotientGroup.induction_on with | _ z =>
  rw [← QuotientGroup.mk_mul, betaBar_mk, betaBar_mk, betaBar_mk]
  apply Units.ext
  rw [Units.val_mul, betaU_val, betaU_val, betaU_val]
  exact beta_mul_right ρ hPA x y z

theorem betaBar_alt (hPA : ProjectivelyAbelian ρ) (q : G ⧸ scalarSubgroup ρ) :
    betaBar ρ hPA q q = 1 := by
  induction q using QuotientGroup.induction_on with | _ x =>
  rw [betaBar_mk]
  apply Units.ext
  rw [betaU_val, Units.val_one]
  exact beta_alt ρ hPA x

theorem betaBar_one_right (hPA : ProjectivelyAbelian ρ) (q : G ⧸ scalarSubgroup ρ) :
    betaBar ρ hPA q 1 = 1 := by
  have h := betaBar_mul_right ρ hPA q 1 1
  rw [one_mul] at h
  exact mul_eq_left.mp h.symm

theorem betaBar_inv_right (hPA : ProjectivelyAbelian ρ) (q r : G ⧸ scalarSubgroup ρ) :
    betaBar ρ hPA q r⁻¹ = (betaBar ρ hPA q r)⁻¹ := by
  have h : betaBar ρ hPA q r * betaBar ρ hPA q r⁻¹ = 1 := by
    rw [← betaBar_mul_right ρ hPA q r r⁻¹, mul_inv_cancel, betaBar_one_right ρ hPA q]
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h)

end NontrivialV

/-! ## The main theorem -/

/-- **The general attainment theorem** (FRAMEWORK §2.2m, in full generality): every
projectively-abelian irreducible unitary representation of a finite group has a **flat pair**
— unit vectors `v, w` with `‖⟪v, ρ g w⟫‖ = 1/√d` for *every* `g`. In particular the Schur
ceiling `s = 1/√d` is attained. -/
theorem general_attainment [Fintype G] [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hPA : ProjectivelyAbelian ρ) :
    ∃ v w : V, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      ∀ g : G, ‖⟪v, ρ g w⟫_ℂ‖ = 1 / Real.sqrt (Module.finrank ℂ V) := by
  classical
  haveI hNt : Nontrivial V :=
    IsSimpleModule.nontrivial (R := MonoidAlgebra ℂ G) (M := ρ.asModule)
  -- ## The abelian quotient `A := G ⧸ Z'`
  letI : CommGroup (G ⧸ scalarSubgroup ρ) :=
    { (inferInstance : Group (G ⧸ scalarSubgroup ρ)) with
      mul_comm := by
        intro a b
        induction a using QuotientGroup.induction_on with | _ x =>
        induction b using QuotientGroup.induction_on with | _ y =>
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have h : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
          rw [commutatorElement_def]; group
        rw [h]
        exact commutator_mem_scalar ρ hPA _ _ }
  letI : Finite (G ⧸ scalarSubgroup ρ) :=
    Finite.of_surjective _ (QuotientGroup.mk_surjective (s := scalarSubgroup ρ))
  letI : Fintype (G ⧸ scalarSubgroup ρ) := Fintype.ofFinite _
  -- ## `β̄` is a nondegenerate alternating bicharacter on `A`
  have hAlt : SymplecticClassification.IsAltBichar (betaBar ρ hPA) :=
    ⟨betaBar_mul_left ρ hPA, betaBar_mul_right ρ hPA, betaBar_alt ρ hPA⟩
  have hNd : SymplecticClassification.Nondegenerate (betaBar ρ hPA) := by
    intro q hq
    induction q using QuotientGroup.induction_on with | _ x =>
    have hbeta : ∀ y : G, beta ρ hPA x y = 1 := by
      intro y
      have h := hq (QuotientGroup.mk y)
      rw [betaBar_mk] at h
      have h' := congrArg Units.val h
      simpa using h'
    have hT : ∀ (g : G) (u : V), (ρ x) ((ρ g) u) = (ρ g) ((ρ x) u) := by
      intro g u
      rw [comm_rel ρ hPA x g u, hbeta g, one_smul]
    obtain ⟨c, hc⟩ := CommonEigenvector.scalar_of_commute ρ (ρ x) hT
    rw [QuotientGroup.eq_one_iff]
    exact ⟨c, hc⟩
  -- ## The Lagrangian decomposition
  obtain ⟨B, C, hcomp, hisoB, hisoC, hperfB, hperfC⟩ :=
    SymplecticClassification.lagrangian_decomposition (G ⧸ scalarSubgroup ρ)
      (betaBar ρ hPA) hAlt hNd
  -- ## The commuting family over the preimage of `B`, and its common eigenvector `w`
  have hmemHB : ∀ {x : G},
      x ∈ B.comap (QuotientGroup.mk' (scalarSubgroup ρ)) ↔ QuotientGroup.mk x ∈ B := by
    intro x
    rw [Subgroup.mem_comap]
    rfl
  have hbetaB : ∀ {x y : G}, x ∈ B.comap (QuotientGroup.mk' (scalarSubgroup ρ)) →
      y ∈ B.comap (QuotientGroup.mk' (scalarSubgroup ρ)) → beta ρ hPA x y = 1 := by
    intro x y hx hy
    have h := hisoB _ (hmemHB.mp hx) _ (hmemHB.mp hy)
    rw [betaBar_mk] at h
    have h' := congrArg Units.val h
    simpa using h'
  have hcommB : ∀ x ∈ B.comap (QuotientGroup.mk' (scalarSubgroup ρ)),
      ∀ y ∈ B.comap (QuotientGroup.mk' (scalarSubgroup ρ)), ρ x * ρ y = ρ y * ρ x := by
    intro x hx y hy
    ext u
    simp only [Module.End.mul_apply]
    rw [comm_rel ρ hPA x y u, hbetaB hx hy, one_smul]
  obtain ⟨w₀, hw₀ne, hw₀eig⟩ :=
    CommonEigenvector.exists_common_eigenvector_subgroup ρ
      (B.comap (QuotientGroup.mk' (scalarSubgroup ρ))) hcommB
  set w : V := (‖w₀‖⁻¹ : ℂ) • w₀ with hwdef
  have hwnorm : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hw₀ne
  have hwne : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hwnorm
    norm_num at hwnorm
  -- eigen-characters of the family on `w`, with unimodular eigenvalues
  have hweig1 : ∀ x ∈ B.comap (QuotientGroup.mk' (scalarSubgroup ρ)),
      ∃ c : ℂ, ‖c‖ = 1 ∧ ρ x w = c • w := by
    intro x hx
    obtain ⟨c, hc⟩ := hw₀eig x hx
    have hcw : ρ x w = c • w := by
      rw [hwdef, map_smul, hc, smul_smul, smul_smul, mul_comm]
    refine ⟨c, ?_, hcw⟩
    have h1 : ‖ρ x w‖ = ‖w‖ := rho_isometry ρ hU x w
    rw [hcw, norm_smul, hwnorm, mul_one] at h1
    exact h1
  -- ## The orbit family over canonical `C`-representatives
  set fam : (G ⧸ scalarSubgroup ρ) → V := fun q => ρ q.out w with hfam
  have hfam_norm : ∀ q, ‖fam q‖ = 1 := by
    intro q
    simp only [hfam]
    exact (rho_isometry ρ hU _ w).trans hwnorm
  have hfam_inner_self : ∀ q, ⟪fam q, fam q⟫_ℂ = 1 := by
    intro q
    rw [inner_self_eq_norm_sq_to_K, hfam_norm q]
    norm_num
  have hfam_eig : ∀ x ∈ B.comap (QuotientGroup.mk' (scalarSubgroup ρ)),
      ∀ q : G ⧸ scalarSubgroup ρ, ∃ c : ℂ, ‖c‖ = 1 ∧
        ρ x (fam q) = (beta ρ hPA x q.out * c) • fam q ∧ ρ x w = c • w := by
    intro x hx q
    obtain ⟨c, hc1, hc⟩ := hweig1 x hx
    refine ⟨c, hc1, ?_, hc⟩
    simp only [hfam]
    rw [comm_rel ρ hPA x q.out w, hc, map_smul, smul_smul]
  -- ## Orthogonality of the `C`-orbit (distinct eigencharacters via the perfect pairing)
  have hortho : ∀ q ∈ C, ∀ q' ∈ C, q ≠ q' → ⟪fam q, fam q'⟫_ℂ = 0 := by
    intro q hq q' hq' hne
    have hne1 : q⁻¹ * q' ≠ 1 := by
      intro h
      exact hne (inv_mul_eq_one.mp h)
    have hCmem : q⁻¹ * q' ∈ C := C.mul_mem (C.inv_mem hq) hq'
    have hsep : ∃ b ∈ B, betaBar ρ hPA b (q⁻¹ * q') ≠ 1 := by
      by_contra hall
      apply hne1
      apply hperfC _ hCmem
      intro b hb
      by_contra hbne
      exact hall ⟨b, hb, hbne⟩
    obtain ⟨bq, hbqB, hbqne⟩ := hsep
    have hbb : betaBar ρ hPA bq q ≠ betaBar ρ hPA bq q' := by
      intro heq
      apply hbqne
      rw [betaBar_mul_right ρ hPA bq q⁻¹ q', betaBar_inv_right ρ hPA bq q, heq,
        inv_mul_cancel]
    have hbtHB : bq.out ∈ B.comap (QuotientGroup.mk' (scalarSubgroup ρ)) := by
      rw [hmemHB, QuotientGroup.out_eq']
      exact hbqB
    have hβne : beta ρ hPA bq.out q.out ≠ beta ρ hPA bq.out q'.out := by
      intro h
      exact hbb (Units.ext h)
    obtain ⟨χ, hχ1, hχq, hχw⟩ := hfam_eig bq.out hbtHB q
    obtain ⟨χ', hχ1', hχq', hχw'⟩ := hfam_eig bq.out hbtHB q'
    have hχeq : χ' = χ := smul_cancel hwne (hχw'.symm.trans hχw)
    rw [hχeq] at hχq'
    have h := hU bq.out (fam q) (fam q')
    rw [hχq, hχq', inner_smul_left, inner_smul_right, map_mul] at h
    set P := ⟪fam q, fam q'⟫_ℂ with hP
    have hχu : (starRingEnd ℂ) χ * χ = 1 := by
      rw [RCLike.conj_mul, hχ1]
      norm_num
    have hPeq : ((starRingEnd ℂ) (beta ρ hPA bq.out q.out) * beta ρ hPA bq.out q'.out) * P
        = P := by
      calc ((starRingEnd ℂ) (beta ρ hPA bq.out q.out) * beta ρ hPA bq.out q'.out) * P
          = ((starRingEnd ℂ) (beta ρ hPA bq.out q.out) * beta ρ hPA bq.out q'.out) * P
            * ((starRingEnd ℂ) χ * χ) := by rw [hχu, mul_one]
        _ = (starRingEnd ℂ) (beta ρ hPA bq.out q.out) * (starRingEnd ℂ) χ
            * (beta ρ hPA bq.out q'.out * χ * P) := by ring
        _ = P := h
    have hfac_ne : (starRingEnd ℂ) (beta ρ hPA bq.out q.out) * beta ρ hPA bq.out q'.out
        ≠ 1 := by
      intro h1
      apply hβne
      have hβu : beta ρ hPA bq.out q.out * (starRingEnd ℂ) (beta ρ hPA bq.out q.out) = 1 := by
        rw [RCLike.mul_conj, beta_norm_one ρ hU hPA]
        norm_num
      calc beta ρ hPA bq.out q.out
          = beta ρ hPA bq.out q.out
            * ((starRingEnd ℂ) (beta ρ hPA bq.out q.out) * beta ρ hPA bq.out q'.out) := by
            rw [h1, mul_one]
        _ = (beta ρ hPA bq.out q.out * (starRingEnd ℂ) (beta ρ hPA bq.out q.out))
            * beta ρ hPA bq.out q'.out := by ring
        _ = beta ρ hPA bq.out q'.out := by rw [hβu, one_mul]
    have hzero : ((starRingEnd ℂ) (beta ρ hPA bq.out q.out) * beta ρ hPA bq.out q'.out - 1)
        * P = 0 := by linear_combination hPeq
    rcases mul_eq_zero.mp hzero with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hfac_ne
    · exact h0
  -- ## The vector `v`: normalized sum of the orthonormal `C`-orbit
  letI : Fintype ↥C := Fintype.ofFinite _
  have hNpos : 0 < Fintype.card ↥C := Fintype.card_pos_iff.mpr ⟨⟨1, C.one_mem⟩⟩
  have hNR : (0 : ℝ) < (Fintype.card ↥C : ℝ) := by exact_mod_cast hNpos
  set s : ℝ := 1 / Real.sqrt (Fintype.card ↥C) with hs
  have hsqrtpos : 0 < Real.sqrt (Fintype.card ↥C) := Real.sqrt_pos.mpr hNR
  have hspos : 0 < s := by
    rw [hs]
    positivity
  set v : V := (s : ℂ) • ∑ c : ↥C, fam ↑c with hvdef
  have hv_inner : ∀ q ∈ C, ⟪v, fam q⟫_ℂ = (s : ℂ) := by
    intro q hq
    rw [hvdef, inner_smul_left, Complex.conj_ofReal, sum_inner]
    have hsum : ∑ c : ↥C, ⟪fam ↑c, fam q⟫_ℂ = 1 := by
      rw [Finset.sum_eq_single (⟨q, hq⟩ : ↥C)]
      · exact hfam_inner_self q
      · intro c _ hcne
        refine hortho ↑c c.2 q hq ?_
        intro hqq
        exact hcne (Subtype.ext hqq)
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    rw [hsum, mul_one]
  have hvnorm : ‖v‖ = 1 := by
    have hrow : ∀ c : ↥C, ∑ c' : ↥C, ⟪fam ↑c, fam ↑c'⟫_ℂ = 1 := by
      intro c
      rw [Finset.sum_eq_single c]
      · exact hfam_inner_self ↑c
      · intro c' _ hne'
        refine hortho ↑c c.2 ↑c' c'.2 ?_
        intro hqq
        exact hne' (Subtype.ext hqq.symm)
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    have hSig : ⟪(∑ c : ↥C, fam ↑c), (∑ c : ↥C, fam ↑c)⟫_ℂ = (Fintype.card ↥C : ℂ) := by
      rw [sum_inner]
      rw [Finset.sum_congr rfl (fun c _ => by rw [inner_sum, hrow c])]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hinner : ⟪v, v⟫_ℂ = 1 := by
      rw [hvdef, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hSig]
      have hreal : s * (s * (Fintype.card ↥C : ℝ)) = 1 := by
        rw [hs]
        field_simp
        rw [sq]
        exact (Real.mul_self_sqrt hNR.le).symm
      calc (s : ℂ) * ((s : ℂ) * (Fintype.card ↥C : ℂ))
          = ((s * (s * (Fintype.card ↥C : ℝ)) : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [hreal]; norm_num
    have h2 : ‖v‖ ^ 2 = 1 := by
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := v)
      rw [hinner] at h3
      have h4 : ((‖v‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h3.symm
      exact_mod_cast h4
    nlinarith [norm_nonneg v]
  -- ## Flatness: `‖⟪v, ρ g w⟫‖ = s` for every `g`
  have hflatN : ∀ g : G, ‖⟪v, ρ g w⟫_ℂ‖ = s := by
    intro g
    obtain ⟨⟨b1, c1⟩, hprod⟩ := hcomp.2 (QuotientGroup.mk g)
    have hb1B : (b1 : G ⧸ scalarSubgroup ρ) ∈ B := b1.2
    have hc1C : (c1 : G ⧸ scalarSubgroup ρ) ∈ C := c1.2
    have hbtHB : ((b1 : G ⧸ scalarSubgroup ρ)).out
        ∈ B.comap (QuotientGroup.mk' (scalarSubgroup ρ)) := by
      rw [hmemHB, QuotientGroup.out_eq']
      exact hb1B
    have hmkbc : QuotientGroup.mk
        (((b1 : G ⧸ scalarSubgroup ρ)).out * ((c1 : G ⧸ scalarSubgroup ρ)).out)
        = QuotientGroup.mk (s := scalarSubgroup ρ) g := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
      exact hprod
    have hz₀ : (((b1 : G ⧸ scalarSubgroup ρ)).out * ((c1 : G ⧸ scalarSubgroup ρ)).out)⁻¹ * g
        ∈ scalarSubgroup ρ := (QuotientGroup.eq).mp hmkbc
    obtain ⟨c₀, hc₀spec⟩ := hz₀
    have hc₀norm : ‖c₀‖ = 1 := scalar_norm_one ρ hU hc₀spec
    obtain ⟨χ, hχ1, hχfam, hχw⟩ := hfam_eig _ hbtHB (c1 : G ⧸ scalarSubgroup ρ)
    have hρgw : ρ g w
        = (c₀ * (beta ρ hPA ((b1 : G ⧸ scalarSubgroup ρ)).out
            (((c1 : G ⧸ scalarSubgroup ρ)).out) * χ)) • fam (c1 : G ⧸ scalarSubgroup ρ) := by
      have hgfactor : g = (((b1 : G ⧸ scalarSubgroup ρ)).out
          * ((c1 : G ⧸ scalarSubgroup ρ)).out)
          * ((((b1 : G ⧸ scalarSubgroup ρ)).out * ((c1 : G ⧸ scalarSubgroup ρ)).out)⁻¹ * g) := by
        group
      conv_lhs => rw [hgfactor]
      rw [rho_mul_apply, hc₀spec w, map_smul, rho_mul_apply]
      have hfc : ρ (((c1 : G ⧸ scalarSubgroup ρ)).out) w = fam (c1 : G ⧸ scalarSubgroup ρ) := by
        simp only [hfam]
      rw [hfc, hχfam, smul_smul]
    rw [hρgw, inner_smul_right, hv_inner _ hc1C, norm_mul]
    have hphase : ‖c₀ * (beta ρ hPA ((b1 : G ⧸ scalarSubgroup ρ)).out
        (((c1 : G ⧸ scalarSubgroup ρ)).out) * χ)‖ = 1 := by
      rw [norm_mul, norm_mul, hc₀norm, beta_norm_one ρ hU hPA, hχ1]
      norm_num
    rw [hphase, one_mul, Complex.norm_real, Real.norm_of_nonneg hspos.le]
  -- ## The bridge `|C| = d` via great orthogonality, and the conclusion
  have hQ2 := SchurCeiling.sum_sq_coefficient_eq ρ hU v w hvnorm hwnorm
  have hLHS : ∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2 = (Fintype.card G : ℝ) * s ^ 2 := by
    rw [Finset.sum_congr rfl (fun g _ => by rw [hflatN g]), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hs2 : s ^ 2 = 1 / (Fintype.card ↥C : ℝ) := by
    rw [hs, div_pow, one_pow, Real.sq_sqrt hNR.le]
  have hdR : (Module.finrank ℂ V : ℝ) = (Fintype.card ↥C : ℝ) := by
    have h1 : (Fintype.card G : ℝ) * s ^ 2
        = (Fintype.card G : ℝ) / (Module.finrank ℂ V : ℝ) := by
      rw [← hLHS, hQ2]
    have hG0 : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    have hd0 : (0 : ℝ) < (Module.finrank ℂ V : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℂ) (M := V)
    rw [hs2, mul_one_div] at h1
    -- h1 : card G / card C = card G / finrank
    have h2 := (div_eq_div_iff hNR.ne' hd0.ne').mp h1
    -- h2 : card G * finrank = card G * card C
    exact mul_left_cancel₀ hG0.ne' h2
  refine ⟨v, w, hvnorm, hwnorm, fun g => ?_⟩
  rw [hflatN g, hdR]

/-- **The L¹ form**: the Schur ceiling `|G|/√d` is attained exactly. -/
theorem general_attainment_l1 [Fintype G] [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hPA : ProjectivelyAbelian ρ) :
    ∃ v w : V, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      ∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖
        = (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V) := by
  obtain ⟨v, w, hv, hw, hflat⟩ := general_attainment ρ hU hPA
  exact ⟨v, w, hv, hw, (SchurCeiling.flat_iff_l1_eq ρ hU v w hv hw).mpr hflat⟩

end GeneralAttainment

end

-- Verified (2026-08-07, scratch `lake env lean` run after the full 6884-job `lake build`):
-- every line below reports exactly `[propext, Classical.choice, Quot.sound]` — no `sorryAx`,
-- no extra axioms.
-- #print axioms GeneralAttainment.scalarSubgroup
-- #print axioms GeneralAttainment.comm_rel
-- #print axioms GeneralAttainment.betaBar_mk
-- #print axioms GeneralAttainment.general_attainment
-- #print axioms GeneralAttainment.general_attainment_l1
