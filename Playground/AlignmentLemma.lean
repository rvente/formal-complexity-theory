/-
# AlignmentLemma — the L¹-mass bound and its equality/alignment characterization

Thread **A025** ("quantized mixing") / the projective-abelianness law. See
`research/FRAMEWORK.md` §2.2f **Theorem B** ("attainment ⟺ quadratic maximizer") and
§2.2h (the general **zero-freeness** theorem, which supplies the hypothesis
`∀ g, ζ g ≠ 0` consumed by `maximizer_phase_determined` below). Theorem B's proof rests
on an elementary pair of facts about modulated sums of complex numbers, entirely
independent of any representation theory — this file transcribes exactly that pair, for
an arbitrary finite index type `G` (in the framework's use, `G` ranges over a group and
`ζ g := ⟨v, ρ(g) w⟩` is a matrix coefficient, but nothing here needs that structure).

## The two facts

Fix a finite type `G` and `ζ : G → ℂ`.

1. **L¹-mass bound** (`l1_mass_bound`): any "unit-disc modulation" `u : G → ℂ` (i.e.
   `‖u g‖ ≤ 1` for every `g`) satisfies `‖∑ g, u g * ζ g‖ ≤ ∑ g, ‖ζ g‖` — the triangle
   inequality plus the pointwise bound `‖u g * ζ g‖ ≤ ‖ζ g‖`.
2. **Attainment** (`exists_max`): the bound is *exact* — the conjugate-phase
   modulation `u g := if ζ g = 0 then 1 else (ζ g)⁻¹ * ‖ζ g‖` (unimodular whenever
   `ζ g ≠ 0`, and in fact satisfies `u g * ζ g = (‖ζ g‖ : ℂ)` unconditionally, zero case
   included) turns the bound into an equality, so
   `sup {‖∑ g, u g * ζ g‖ : ‖u ·‖ ≤ 1} = ∑ g, ‖ζ g‖` is *attained*.

## The alignment characterization (the heart of Theorem B)

The interesting direction is the **converse**: if some unit-disc `u` attains the L¹ mass
exactly, its phase is forced. The mechanism (`sum_norm_eq_norm_sum_alignment`, proved
first for a bare `z : G → ℂ` and then specialized to `z = u * ζ`):

* Equality `‖∑ g, z g‖ = ∑ g, ‖z g‖` in the ordinary triangle inequality for a finite sum
  of complex numbers forces every nonzero term onto a **common ray**: there is a single
  unit complex number `e` with `z g = ‖z g‖ * e` for *every* `g` (the `ζ g = 0` — or here
  `z g = 0` — case is not a separate disjunct: both sides are `0`, so no case split is
  needed in the statement).
* *Proof idea (no `SameRay`/`StrictConvexSpace` machinery — just `Complex.re_le_norm`
  and its converse, proved here as the local helper `eq_norm_of_re_eq_norm` from
  `Complex.abs_re_eq_norm`):* if the total sum `S := ∑ z g` is `0`, mass nonnegativity
  forces every `z g = 0` and the claim is vacuous (pick `e := 1`). Otherwise let
  `e := S * (‖S‖ : ℂ)⁻¹` (`‖e‖ = 1`, via `Complex.norm_real`/`Real.norm_of_nonneg`). For
  every `g`, `re (conj e * z g) ≤ ‖conj e * z g‖ = ‖z g‖` (`Complex.re_le_norm` +
  `Complex.norm_conj`, as `‖e‖ = 1`), and summing these pointwise bounds gives
  `re (conj e * S) = ‖S‖ = ∑ g, ‖z g‖` (the middle equality via `Complex.mul_conj` +
  `Complex.normSq_eq_norm_sq` + `Complex.conj_ofReal` unwinding `e`'s definition) exactly
  matching the total of the right-hand bounds — so **every one of the pointwise
  inequalities used to build that sum is itself an equality**
  (`Finset.sum_eq_zero_iff_of_nonneg` on the nonnegative slack
  `‖z g‖ - re (conj e * z g)`). Equality `re w = ‖w‖` forces `w = (‖w‖ : ℂ)`
  (`eq_norm_of_re_eq_norm`), so `conj e * z g = (‖z g‖ : ℂ)`; multiplying by `e` and
  using `e * conj e = 1` (from `‖e‖ = 1` and `Complex.mul_conj`) gives
  `z g = (‖z g‖ : ℂ) * e`.

Specializing `z g := u g * ζ g` and combining with the pointwise bound
`‖u g * ζ g‖ ≤ ‖ζ g‖` (forced to equality termwise by the same sandwich device) yields:

* `unimodular_of_eq_l1mass`: at an L¹-attaining `u`, `‖u g‖ = 1` for every `g` with
  `ζ g ≠ 0` — the modulation is forced onto the unit circle wherever `ζ` doesn't vanish.
* `aligned_of_eq_l1mass`: `∃ e, ‖e‖ = 1 ∧ ∀ g, u g * ζ g = (‖ζ g‖ : ℂ) * e` — every term
  `u g * ζ g` lies on the *same* ray `e`, with no exception needed for `ζ g = 0`.
* `maximizer_phase_determined`: under the zero-freeness hypothesis `∀ g, ζ g ≠ 0`
  (proved in general in §2.2h, elsewhere in the framework — not re-derived here), an
  L¹-attaining unit-disc modulation is *exactly* a rotated conjugate phase of `ζ`:
  `∃ e, ‖e‖ = 1 ∧ ∀ g, u g = e * (‖ζ g‖ : ℂ) * (ζ g)⁻¹`. This is the machine-checked
  content of Theorem B: the maximizer's phase function is completely determined.

Green, zero `sorry`, no new axioms
(`#print axioms maximizer_phase_determined = [propext, Classical.choice, Quot.sound]`).
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Field.Basic

set_option autoImplicit false

open scoped ComplexConjugate
open Finset

namespace AlignmentLemma

variable {G : Type*} [Fintype G]

/-! ## Small helper facts about `ℂ` (avoiding any `RCLike`/`Complex.re` unification friction
by staying entirely inside the `Complex` namespace). -/

/-- The norm of a real cast is itself, for a nonnegative real. -/
private theorem norm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

/-- If a complex number's real part equals its norm, the number *is* (the cast of) its
norm — the equality case of `Complex.re_le_norm`. -/
private theorem eq_norm_of_re_eq_norm {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  have hnn : 0 ≤ z.re := h ▸ norm_nonneg z
  have habs : |z.re| = ‖z‖ := by rw [abs_of_nonneg hnn, h]
  have him : z.im = 0 := Complex.abs_re_eq_norm.mp habs
  exact Complex.ext (by simpa using h) (by simpa using him)

/-! ## Fact 1: the L¹-mass bound -/

/-- **L¹-mass bound.** Any unit-disc modulation `u` of `ζ` has modulated sum bounded by
the total L¹ mass of `ζ`: `‖∑ g, u g * ζ g‖ ≤ ∑ g, ‖ζ g‖`. -/
theorem l1_mass_bound (ζ u : G → ℂ) (hu : ∀ g, ‖u g‖ ≤ 1) :
    ‖∑ g, u g * ζ g‖ ≤ ∑ g, ‖ζ g‖ := by
  calc ‖∑ g, u g * ζ g‖ ≤ ∑ g, ‖u g * ζ g‖ := norm_sum_le _ _
    _ ≤ ∑ g, ‖ζ g‖ := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [norm_mul]
        calc ‖u g‖ * ‖ζ g‖ ≤ 1 * ‖ζ g‖ := by gcongr; exact hu g
          _ = ‖ζ g‖ := one_mul _

/-! ## Fact 2: attainment -/

/-- The conjugate-phase modulation of `ζ`: `1` where `ζ` vanishes (any unimodular value
would do there), the exact conjugate phase `(ζ g)⁻¹ * ‖ζ g‖` otherwise. -/
noncomputable def conjPhase (ζ : G → ℂ) : G → ℂ :=
  fun g => if ζ g = 0 then 1 else (ζ g)⁻¹ * (‖ζ g‖ : ℂ)

omit [Fintype G] in
/-- The conjugate-phase modulation satisfies `u g * ζ g = (‖ζ g‖ : ℂ)` unconditionally —
including at a zero of `ζ`, where both sides vanish. -/
theorem conjPhase_mul (ζ : G → ℂ) (g : G) : conjPhase ζ g * ζ g = (‖ζ g‖ : ℂ) := by
  unfold conjPhase
  by_cases hg : ζ g = 0
  · simp [hg]
  · rw [if_neg hg, mul_assoc, mul_comm (‖ζ g‖ : ℂ) (ζ g), ← mul_assoc,
      inv_mul_cancel₀ hg, one_mul]

omit [Fintype G] in
/-- The conjugate-phase modulation lies in the closed unit disc. -/
theorem conjPhase_norm_le (ζ : G → ℂ) (g : G) : ‖conjPhase ζ g‖ ≤ 1 := by
  unfold conjPhase
  by_cases hg : ζ g = 0
  · simp [hg]
  · rw [if_neg hg, norm_mul, norm_inv, norm_ofReal_of_nonneg (norm_nonneg (ζ g))]
    exact le_of_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg))

/-- **Attainment.** The L¹-mass bound of Fact 1 is *exact*: some unit-disc modulation
`u` achieves `‖∑ g, u g * ζ g‖ = ∑ g, ‖ζ g‖` on the nose. -/
theorem exists_max (ζ : G → ℂ) :
    ∃ u : G → ℂ, (∀ g, ‖u g‖ ≤ 1) ∧ ‖∑ g, u g * ζ g‖ = ∑ g, ‖ζ g‖ := by
  refine ⟨conjPhase ζ, conjPhase_norm_le ζ, ?_⟩
  have hsum : ∑ g, conjPhase ζ g * ζ g = ∑ g, (‖ζ g‖ : ℂ) := by
    exact Finset.sum_congr rfl fun g _ => conjPhase_mul ζ g
  rw [hsum, ← Complex.ofReal_sum]
  exact norm_ofReal_of_nonneg (Finset.sum_nonneg fun g _ => norm_nonneg (ζ g))

/-! ## The alignment / equality characterization -/

/-- **Equality in the triangle inequality for a finite complex sum forces a common
ray.** If `‖∑ g, z g‖ = ∑ g, ‖z g‖`, every term `z g` lies on the same ray: there is a
single unit complex number `e` with `z g = (‖z g‖ : ℂ) * e` for *every* `g` (the `z g = 0`
case needs no separate disjunct — both sides are `0`). -/
theorem sum_norm_eq_norm_sum_alignment {z : G → ℂ} (heq : ‖∑ g, z g‖ = ∑ g, ‖z g‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ g, z g = (‖z g‖ : ℂ) * e := by
  by_cases hS : (∑ g, z g) = 0
  · refine ⟨1, by simp, fun g => ?_⟩
    have hsum0 : ∑ g, ‖z g‖ = 0 := by rw [← heq, hS, norm_zero]
    have hz0 : ‖z g‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun g _ => norm_nonneg (z g)).mp hsum0 g (mem_univ g)
    simp [norm_eq_zero.mp hz0]
  · set S : ℂ := ∑ g, z g with hSdef
    have hSnorm_ne : ‖S‖ ≠ 0 := norm_ne_zero_iff.mpr hS
    have hSnorm_ne' : (‖S‖ : ℂ) ≠ 0 := by exact_mod_cast hSnorm_ne
    set e : ℂ := S * (‖S‖ : ℂ)⁻¹ with hedef
    have he_norm : ‖e‖ = 1 := by
      rw [hedef, norm_mul, norm_inv, norm_ofReal_of_nonneg (norm_nonneg S)]
      exact mul_inv_cancel₀ hSnorm_ne
    -- The per-term slack `‖z g‖ - re (conj e * z g)` is nonnegative …
    have hslack_nonneg : ∀ g ∈ (Finset.univ : Finset G),
        0 ≤ ‖z g‖ - (conj e * z g).re := by
      intro g _
      have h1 : (conj e * z g).re ≤ ‖conj e * z g‖ := Complex.re_le_norm _
      have h2 : ‖conj e * z g‖ = ‖z g‖ := by
        rw [norm_mul, Complex.norm_conj, he_norm, one_mul]
      linarith [h1, h2 ▸ h1]
    -- … and the slacks sum to zero.
    have hconjS_S : conj S * S = (‖S‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hce : conj e = conj S * (‖S‖ : ℂ)⁻¹ := by
      rw [hedef, map_mul, map_inv₀, Complex.conj_ofReal]
    have hconjeS : conj e * S = (‖S‖ : ℂ) := by
      rw [hce]
      calc conj S * (‖S‖ : ℂ)⁻¹ * S = conj S * S * (‖S‖ : ℂ)⁻¹ := by ring
        _ = (‖S‖ : ℂ) ^ 2 * (‖S‖ : ℂ)⁻¹ := by rw [hconjS_S]
        _ = (‖S‖ : ℂ) := by rw [sq, mul_assoc, mul_inv_cancel₀ hSnorm_ne', mul_one]
    have hsum_re : ∑ g, (conj e * z g).re = ‖S‖ := by
      rw [← Complex.re_sum, ← Finset.mul_sum, ← hSdef, hconjeS, Complex.ofReal_re]
    have hslack_sum_zero : ∑ g, (‖z g‖ - (conj e * z g).re) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_re, heq, sub_self]
    have hslack_zero : ∀ g ∈ (Finset.univ : Finset G),
        ‖z g‖ - (conj e * z g).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hslack_nonneg).mp hslack_sum_zero
    refine ⟨e, he_norm, fun g => ?_⟩
    have hre_eq : (conj e * z g).re = ‖z g‖ := by
      have := hslack_zero g (mem_univ g); linarith
    have hnorm_eq : ‖conj e * z g‖ = ‖z g‖ := by
      rw [norm_mul, Complex.norm_conj, he_norm, one_mul]
    have hw : conj e * z g = (‖z g‖ : ℂ) := by
      have hre_eq_norm : (conj e * z g).re = ‖conj e * z g‖ := hre_eq.trans hnorm_eq.symm
      have := eq_norm_of_re_eq_norm hre_eq_norm
      rwa [hnorm_eq] at this
    have hee : e * conj e = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he_norm]
      norm_num
    calc z g = 1 * z g := (one_mul _).symm
      _ = (e * conj e) * z g := by rw [hee]
      _ = e * (conj e * z g) := by ring
      _ = e * (‖z g‖ : ℂ) := by rw [hw]
      _ = (‖z g‖ : ℂ) * e := by ring

/-- The pointwise gap `‖u g‖ * ‖ζ g‖ ≤ ‖ζ g‖` sums to equality whenever the modulated
sum attains the L¹ mass — so it is a termwise equality: `‖u g * ζ g‖ = ‖ζ g‖`. -/
theorem norm_mul_eq_of_eq_l1mass {ζ u : G → ℂ} (hu : ∀ g, ‖u g‖ ≤ 1)
    (heq : ‖∑ g, u g * ζ g‖ = ∑ g, ‖ζ g‖) (g : G) : ‖u g * ζ g‖ = ‖ζ g‖ := by
  have hpt : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ ‖ζ g‖ - ‖u g * ζ g‖ := by
    intro g _
    rw [norm_mul]
    nlinarith [hu g, norm_nonneg (ζ g), norm_nonneg (u g)]
  have hsandwich : ‖∑ g, u g * ζ g‖ ≤ ∑ g, ‖u g * ζ g‖ := norm_sum_le _ _
  have hle : ∑ g, ‖u g * ζ g‖ ≤ ∑ g, ‖ζ g‖ :=
    Finset.sum_le_sum fun g _ => by nlinarith [hpt g (mem_univ g)]
  have hsum_eq : ∑ g, ‖u g * ζ g‖ = ∑ g, ‖ζ g‖ := by
    have := heq ▸ hsandwich
    linarith
  have hslack : ∑ g, (‖ζ g‖ - ‖u g * ζ g‖) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg hpt).mp hslack g (mem_univ g)
  linarith

/-- **Unimodularity at an L¹-attaining maximizer.** If `u` is a unit-disc modulation
attaining the L¹ mass of `ζ`, then `‖u g‖ = 1` for every `g` with `ζ g ≠ 0`. -/
theorem unimodular_of_eq_l1mass {ζ u : G → ℂ} (hu : ∀ g, ‖u g‖ ≤ 1)
    (heq : ‖∑ g, u g * ζ g‖ = ∑ g, ‖ζ g‖) {g : G} (hg : ζ g ≠ 0) : ‖u g‖ = 1 := by
  have h := norm_mul_eq_of_eq_l1mass hu heq g
  rw [norm_mul] at h
  have hζ_pos : (0 : ℝ) < ‖ζ g‖ := norm_pos_iff.mpr hg
  have : ‖u g‖ * ‖ζ g‖ = 1 * ‖ζ g‖ := by rw [h, one_mul]
  exact mul_right_cancel₀ (ne_of_gt hζ_pos) this

/-- **Alignment at an L¹-attaining maximizer** (the heart of Theorem B). If `u` is a
unit-disc modulation attaining the L¹ mass of `ζ`, every term `u g * ζ g` lies on a
common ray `e`: `∃ e, ‖e‖ = 1 ∧ ∀ g, u g * ζ g = (‖ζ g‖ : ℂ) * e`. -/
theorem aligned_of_eq_l1mass {ζ u : G → ℂ} (hu : ∀ g, ‖u g‖ ≤ 1)
    (heq : ‖∑ g, u g * ζ g‖ = ∑ g, ‖ζ g‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ g, u g * ζ g = (‖ζ g‖ : ℂ) * e := by
  have hz_eq : ‖∑ g, u g * ζ g‖ = ∑ g, ‖u g * ζ g‖ := by
    rw [heq]
    exact Finset.sum_congr rfl fun g _ => (norm_mul_eq_of_eq_l1mass hu heq g).symm
  obtain ⟨e, he_norm, he⟩ := sum_norm_eq_norm_sum_alignment hz_eq
  refine ⟨e, he_norm, fun g => ?_⟩
  rw [he g, norm_mul_eq_of_eq_l1mass hu heq g]

/-- **The maximizer's phase is determined (Theorem B, packaged form).** Given the
zero-freeness hypothesis `∀ g, ζ g ≠ 0` (proved in general in FRAMEWORK.md §2.2h), an
L¹-attaining unit-disc modulation `u` is *exactly* a rotated conjugate phase of `ζ`. -/
theorem maximizer_phase_determined {ζ u : G → ℂ} (hζ : ∀ g, ζ g ≠ 0)
    (hu : ∀ g, ‖u g‖ ≤ 1) (heq : ‖∑ g, u g * ζ g‖ = ∑ g, ‖ζ g‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ g, u g = e * (‖ζ g‖ : ℂ) * (ζ g)⁻¹ := by
  obtain ⟨e, he_norm, he⟩ := aligned_of_eq_l1mass hu heq
  refine ⟨e, he_norm, fun g => ?_⟩
  have hζg := hζ g
  have h := he g
  have heq2 : u g * ζ g * (ζ g)⁻¹ = (‖ζ g‖ : ℂ) * e * (ζ g)⁻¹ := by rw [h]
  rw [mul_assoc, mul_inv_cancel₀ hζg, mul_one] at heq2
  rw [heq2]; ring

end AlignmentLemma
