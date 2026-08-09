/-
# ZeroFreeness — every maximizer of the L¹ matrix-coefficient mass is coefficient-free of zeros

Thread **A025** ("quantized mixing") / the projective-abelianness law. See
`research/FRAMEWORK.md` §2.2h, night block 5, the **improved, derivative-free form** of
the zero-freeness theorem (the paragraph beginning "if ⟨v,a₀⟩ = 0 at maximizer v,
then a₀ ∉ ℂv ..."). This is the theorem being transcribed here.

## Setting

`V` a `ℂ`-inner-product space, `G` a finite index type, `a : G → V` a family of *unit*
vectors (`‖a g‖ = 1` for every `g`). Define the L¹ mass
`F v := ∑ g, ‖⟪v, a g⟫_ℂ‖`. **Theorem (`zero_freeness`):** if `v` is a maximizer of `F`
on the unit sphere (`‖v‖ = 1` and `F w ≤ F v` for every unit `w`), then
`⟪v, a g⟫_ℂ ≠ 0` for *every* `g` — the maximizer's coefficient vector has no zero
entries.

## The proof (derivative-free, transcribed exactly)

Suppose toward a contradiction `⟪v, a g₀⟫ = 0` at the maximizer `v`. Since the inner
product already vanishes, `a g₀` is *already* the `v`-orthogonal part of itself: set
`δ := a g₀` directly. Then `‖δ‖ = 1` (`ha g₀`), `⟪v, δ⟫ = 0` (the supposition), and
`⟪δ, a g₀⟫ = ⟪a g₀, a g₀⟫ = ‖a g₀‖² = 1`.

**Step 1 (pairing inequality).** For every real `t > 0`,
`F(v) + F(v)`... more precisely `F(v + tδ) + F(v − tδ) ≥ 2 F(v) + 2t`: for `g ≠ g₀` the
ordinary triangle inequality applied to `⟪v+tδ,a g⟫ + ⟪v−tδ,a g⟫ = 2⟪v,a g⟫` gives
`‖⟪v+tδ,a g⟫‖ + ‖⟪v−tδ,a g⟫‖ ≥ 2‖⟪v,a g⟫‖`; at `g = g₀`, since `⟪v,a g₀⟫ = 0` and
`⟪δ,a g₀⟫ = 1`, the two coefficients are exactly `±t`, contributing exactly `2t`
(an equality, not merely an inequality — this is what supplies the *linear* gain).

**Step 2 (norms).** Orthogonality `⟪v,δ⟫ = 0` kills the cross term in the binomial
expansion: `‖v ± tδ‖² = ‖v‖² + t²‖δ‖² = 1 + t²` (`norm_add_sq`/`norm_sub_sq`).

**Step 3 (homogeneity + maximality).** `F` is positively homogeneous for nonnegative
real scalars: `F(c • w) = c · F(w)` for `c ≥ 0` (each term rescales by `‖(c:ℂ)‖ = c`).
Applying maximality to the *normalized* vectors `(v ± tδ)/‖v ± tδ‖` (unit vectors) and
clearing the homogeneous factor gives `F(v ± tδ) ≤ F(v) · ‖v ± tδ‖`.

**Step 4 (combine + square).** Steps 1–3 give, for every `t > 0`,
`F(v) + t ≤ F(v) · ‖v + tδ‖` (using `‖v+tδ‖ = ‖v−tδ‖` from Step 2 to fold the pair of
bounds into one). Both sides are nonnegative, so squaring is valid:
`(F(v)+t)² ≤ F(v)²(1+t²)`, i.e. `2·F(v) ≤ t·(F(v)² − 1)` for *every* `t > 0`.

**Step 5 (the case split that kills it).** First, `F(v) ≥ 1`: maximality applied to the
unit vector `δ = a g₀` gives `F(v) ≥ F(δ) ≥ ‖⟪δ, a g₀⟫‖ = 1`. In particular `F(v) > 0`.
Now:
* If `F(v)² − 1 ≤ 0`: instantiate Step 4 at `t := 1` to get `2·F(v) ≤ F(v)² − 1 ≤ 0`,
  contradicting `F(v) > 0`.
* If `F(v)² − 1 > 0`: instantiate Step 4 at `t := F(v) / (F(v)² − 1) > 0`, for which
  `t · (F(v)² − 1) = F(v)` exactly, giving `2·F(v) ≤ F(v)`, i.e. `F(v) ≤ 0`,
  again contradicting `F(v) > 0`.

Either way, the supposition `⟪v, a g₀⟫ = 0` is impossible. ∎

No derivatives, no subdifferentials — pure inner-product algebra, matching the
"improved, derivative-free form" of §2.2h exactly (the two-case instantiation of `t`
replaces the "take `t` small" hand-wave in the framework note with two concrete,
airtight witnesses).

## Composition with `AlignmentLemma`

Together with `Playground/AlignmentLemma.lean`, this closes **Theorem B**'s Lean chain:
`AlignmentLemma.maximizer_phase_determined` takes the zero-freeness hypothesis
`∀ g, ζ g ≠ 0` as its `hζ` — exactly this theorem's conclusion, specialized to
`ζ g := ⟪v, a g⟫_ℂ`. The composition corollary `maximizer_phase_determined_of_max`
below wires the two together directly: at a maximizer `v` of `F`, *any* L¹-attaining
unit-disc modulation of the coefficient function `ζ` has its phase completely
determined.

Green, zero `sorry`
(`#print axioms zero_freeness = [propext, Classical.choice, Quot.sound]`).
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Playground.AlignmentLemma

set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate
open Finset

namespace ZeroFreeness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {G : Type*} [Fintype G]

/-! ## The functional `F` and its elementary properties -/

/-- The **L¹ matrix-coefficient mass** of `v` against the unit family `a`. -/
noncomputable def F (a : G → V) (v : V) : ℝ := ∑ g, ‖⟪v, a g⟫_ℂ‖

theorem F_nonneg (a : G → V) (v : V) : 0 ≤ F a v := by
  unfold F; exact Finset.sum_nonneg fun g _ => norm_nonneg _

/-- Each term of `F` is bounded by the total mass. -/
theorem F_ge_term (a : G → V) (v : V) (g : G) : ‖⟪v, a g⟫_ℂ‖ ≤ F a v := by
  unfold F
  exact Finset.single_le_sum (f := fun g => ‖⟪v, a g⟫_ℂ‖) (fun g _ => norm_nonneg _) (mem_univ g)

/-- **Positive homogeneity** of `F` for nonnegative real scalars: `F(c • w) = c · F(w)`.
(`c • w` means the `ℂ`-scalar action of the cast `(c : ℂ)`.) -/
theorem F_smul_nonneg (a : G → V) {c : ℝ} (hc : 0 ≤ c) (w : V) :
    F a ((c : ℂ) • w) = c * F a w := by
  unfold F
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc]

/-- Rescaling a nonzero vector to unit norm and applying maximality yields the
homogeneous bound `F(y) ≤ F(v) · ‖y‖`. -/
private theorem F_le_norm_mul (a : G → V) (v : V)
    (hmax : ∀ w, ‖w‖ = 1 → F a w ≤ F a v) (y : V) (hny : 0 < ‖y‖) :
    F a y ≤ F a v * ‖y‖ := by
  have hunit : ‖((‖y‖⁻¹ : ℝ) : ℂ) • y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hny.le),
      inv_mul_cancel₀ (ne_of_gt hny)]
  have h1 := hmax _ hunit
  rw [F_smul_nonneg a (inv_nonneg.mpr hny.le)] at h1
  have h3 := mul_le_mul_of_nonneg_right h1 hny.le
  rwa [mul_right_comm, inv_mul_cancel₀ (ne_of_gt hny), one_mul] at h3

/-! ## The main theorem -/

/-- **Zero-freeness** (FRAMEWORK.md §2.2h, improved derivative-free form). Any maximizer
`v` of the L¹ matrix-coefficient mass `F a · = ∑ g, ‖⟪·, a g⟫‖` over the unit sphere has
every coefficient `⟪v, a g⟫` nonzero. -/
theorem zero_freeness (a : G → V) (ha : ∀ g, ‖a g‖ = 1)
    (v : V) (hv : ‖v‖ = 1)
    (hmax : ∀ w, ‖w‖ = 1 → (∑ g, ‖⟪w, a g⟫_ℂ‖) ≤ ∑ g, ‖⟪v, a g⟫_ℂ‖) :
    ∀ g, ⟪v, a g⟫_ℂ ≠ 0 := by
  classical
  have hmax' : ∀ w, ‖w‖ = 1 → F a w ≤ F a v := hmax
  intro g₀ h0
  -- `δ := a g₀` is already `v`-orthogonal, since `⟪v, a g₀⟫ = 0`.
  set δ : V := a g₀ with hδdef
  have hδnorm : ‖δ‖ = 1 := ha g₀
  have hvδ : ⟪v, δ⟫_ℂ = 0 := h0
  have hδg0 : ⟪δ, a g₀⟫_ℂ = 1 := by
    rw [hδdef, inner_self_eq_norm_sq_to_K, hδnorm]; norm_num
  -- `F(v) ≥ 1`, hence `F(v) > 0`.
  have hFv_ge1 : 1 ≤ F a v := by
    have h1 : F a δ ≤ F a v := hmax' δ hδnorm
    have h2 : (1 : ℝ) ≤ F a δ := by
      have := F_ge_term a δ g₀
      rwa [hδg0, norm_one] at this
    linarith
  have hFv_pos : 0 < F a v := lt_of_lt_of_le one_pos hFv_ge1
  -- Step 2: the norm identity `‖v ± tδ‖² = 1 + t²`.
  have hin : ∀ t : ℝ, ⟪v, (t : ℂ) • δ⟫_ℂ = 0 := by
    intro t; rw [inner_smul_right, hvδ, mul_zero]
  have hnormy : ∀ t : ℝ, ‖(t : ℂ) • δ‖ = |t| := by
    intro t
    rw [norm_smul, hδnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_add_sq : ∀ t : ℝ, ‖v + (t : ℂ) • δ‖ ^ 2 = 1 + t ^ 2 := by
    intro t
    rw [norm_add_sq (𝕜 := ℂ), hin t, map_zero, mul_zero, add_zero, hv, one_pow, hnormy t, sq_abs]
  have hnorm_sub_sq : ∀ t : ℝ, ‖v - (t : ℂ) • δ‖ ^ 2 = 1 + t ^ 2 := by
    intro t
    rw [norm_sub_sq (𝕜 := ℂ), hin t, map_zero, mul_zero, sub_zero, hv, one_pow, hnormy t, sq_abs]
  have hnorm_add_pos : ∀ t : ℝ, 0 < ‖v + (t : ℂ) • δ‖ := by
    intro t
    by_contra hcon
    push Not at hcon
    have hz : ‖v + (t : ℂ) • δ‖ = 0 := le_antisymm hcon (norm_nonneg _)
    have hsq := hnorm_add_sq t
    rw [hz] at hsq
    nlinarith [sq_nonneg t]
  have hnorm_sub_pos : ∀ t : ℝ, 0 < ‖v - (t : ℂ) • δ‖ := by
    intro t
    by_contra hcon
    push Not at hcon
    have hz : ‖v - (t : ℂ) • δ‖ = 0 := le_antisymm hcon (norm_nonneg _)
    have hsq := hnorm_sub_sq t
    rw [hz] at hsq
    nlinarith [sq_nonneg t]
  -- Step 1: the pairing inequality, `2 F(v) + 2t ≤ F(v+tδ) + F(v-tδ)`.
  have hpt : ∀ t : ℝ, 0 < t → ∀ g : G,
      2 * ‖⟪v, a g⟫_ℂ‖ + (if g = g₀ then 2 * t else 0) ≤
        ‖⟪v + (t : ℂ) • δ, a g⟫_ℂ‖ + ‖⟪v - (t : ℂ) • δ, a g⟫_ℂ‖ := by
    intro t ht g
    by_cases hg : g = g₀
    · subst hg
      have hep : ⟪v + (t : ℂ) • δ, a g⟫_ℂ = (t : ℂ) := by
        rw [inner_add_left, h0, inner_smul_left, Complex.conj_ofReal, hδg0, mul_one, zero_add]
      have hem : ⟪v - (t : ℂ) • δ, a g⟫_ℂ = -(t : ℂ) := by
        rw [inner_sub_left, h0, inner_smul_left, Complex.conj_ofReal, hδg0, mul_one, zero_sub]
      rw [hep, hem, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le, if_pos rfl, h0,
        norm_zero, mul_zero, zero_add]
      linarith
    · have hsum_eq : ⟪v + (t : ℂ) • δ, a g⟫_ℂ + ⟪v - (t : ℂ) • δ, a g⟫_ℂ = 2 * ⟪v, a g⟫_ℂ := by
        rw [inner_add_left, inner_sub_left]; ring
      have htri : ‖⟪v + (t : ℂ) • δ, a g⟫_ℂ + ⟪v - (t : ℂ) • δ, a g⟫_ℂ‖ ≤
          ‖⟪v + (t : ℂ) • δ, a g⟫_ℂ‖ + ‖⟪v - (t : ℂ) • δ, a g⟫_ℂ‖ := norm_add_le _ _
      rw [hsum_eq, norm_mul, Complex.norm_two] at htri
      rw [if_neg hg, add_zero]
      linarith
  have hsum_ge : ∀ t : ℝ, 0 < t →
      2 * F a v + 2 * t ≤ F a (v + (t : ℂ) • δ) + F a (v - (t : ℂ) • δ) := by
    intro t ht
    have hs := Finset.sum_le_sum (fun g (_ : g ∈ (univ : Finset G)) => hpt t ht g)
    have hlhs : (∑ g : G, (2 * ‖⟪v, a g⟫_ℂ‖ + (if g = g₀ then 2 * t else 0)))
        = 2 * F a v + 2 * t := by
      rw [Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ g₀ (fun _ : G => 2 * t), if_pos (Finset.mem_univ g₀)]
      unfold F
      rw [Finset.mul_sum]
    have hrhs : (∑ g : G, (‖⟪v + (t : ℂ) • δ, a g⟫_ℂ‖ + ‖⟪v - (t : ℂ) • δ, a g⟫_ℂ‖))
        = F a (v + (t : ℂ) • δ) + F a (v - (t : ℂ) • δ) := by
      unfold F; rw [Finset.sum_add_distrib]
    rw [hlhs, hrhs] at hs
    exact hs
  -- Step 3 + 4: for every `t > 0`, `2 F(v) ≤ t · (F(v)² − 1)`.
  have main : ∀ t : ℝ, 0 < t → 2 * F a v ≤ t * (F a v ^ 2 - 1) := by
    intro t ht
    have hFadd := F_le_norm_mul a v hmax' _ (hnorm_add_pos t)
    have hFsub := F_le_norm_mul a v hmax' _ (hnorm_sub_pos t)
    have hpair := hsum_ge t ht
    have heqnorms : ‖v + (t : ℂ) • δ‖ = ‖v - (t : ℂ) • δ‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [hnorm_add_sq t, hnorm_sub_sq t])
    have hstep : F a v + t ≤ F a v * ‖v + (t : ℂ) • δ‖ := by
      nlinarith [hpair, hFadd, hFsub, heqnorms]
    have hnonneg1 : 0 ≤ F a v + t := by linarith
    have hsq := pow_le_pow_left₀ hnonneg1 hstep 2
    have hexpand : (F a v * ‖v + (t : ℂ) • δ‖) ^ 2 = F a v ^ 2 * (1 + t ^ 2) := by
      rw [mul_pow, hnorm_add_sq t]
    rw [hexpand] at hsq
    have hkey : t * (2 * F a v) ≤ t * (t * (F a v ^ 2 - 1)) := by nlinarith [hsq]
    exact le_of_mul_le_mul_left hkey ht
  -- Step 5: the case split.
  by_cases hcase : F a v ^ 2 - 1 ≤ 0
  · have h1 := main 1 one_pos
    nlinarith [hFv_pos, hcase, h1]
  · push Not at hcase
    have ht0pos : 0 < F a v / (F a v ^ 2 - 1) := div_pos hFv_pos hcase
    have h1 := main (F a v / (F a v ^ 2 - 1)) ht0pos
    rw [div_mul_cancel₀ (F a v) (ne_of_gt hcase)] at h1
    linarith [hFv_pos]

/-! ## Composition with `AlignmentLemma`: Theorem B's chain, closed -/

/-- **Composition corollary.** At a maximizer `v` of `F`, the coefficient function
`ζ g := ⟪v, a g⟫_ℂ` is zero-free (`zero_freeness` above), so `AlignmentLemma`'s phase
theorem applies unconditionally: any L¹-attaining unit-disc modulation `u` of `ζ` is
*exactly* a rotated conjugate phase of `ζ`. This is the machine-checked assembly of
Theorem B's Lean chain. -/
theorem maximizer_phase_determined_of_max (a : G → V) (ha : ∀ g, ‖a g‖ = 1)
    (v : V) (hv : ‖v‖ = 1)
    (hmax : ∀ w, ‖w‖ = 1 → (∑ g, ‖⟪w, a g⟫_ℂ‖) ≤ ∑ g, ‖⟪v, a g⟫_ℂ‖)
    {u : G → ℂ} (hu : ∀ g, ‖u g‖ ≤ 1)
    (heq : ‖∑ g, u g * ⟪v, a g⟫_ℂ‖ = ∑ g, ‖⟪v, a g⟫_ℂ‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ g, u g = e * (‖⟪v, a g⟫_ℂ‖ : ℂ) * (⟪v, a g⟫_ℂ)⁻¹ :=
  AlignmentLemma.maximizer_phase_determined (zero_freeness a ha v hv hmax) hu heq

end ZeroFreeness
