/-
# SchurBound — the Schur 1/√d lemma (thread A025, push 7)

Ledger thread **A025** ("quantized mixing"), push 7. The informal statement (see
`research/missing-lemma/threads/A025_quantized_mixing.md`, section "Push 7"):

> Let `G` be a finite group, `ρ : G → U(d)` an **irreducible unitary** representation, and
> `u : G → ℂ` any "modulation" with `|u g| ≤ 1` for all `g`. Then the averaged modulated operator
> obeys the dimension-only bound
> `‖ (1/|G|) · ∑_g u(g)·ρ(g) ‖_op ≤ 1/√d`.

The two-line proof: for unit vectors `v, w`,
`|⟨v, (1/|G|)∑_g u(g)ρ(g) w⟩| ≤ (1/|G|)∑_g |⟨v, ρ(g)w⟩|`
`  ≤ √( (1/|G|)∑_g |⟨v, ρ(g)w⟩|² )`      (Cauchy–Schwarz / Jensen over the `|G|` terms)
`  = √(1/d)`                              (Schur orthogonality of matrix coefficients).

## What is proved here and the reformulation choice

We prove the **bilinear-form** version, which visibly *is* the Schur 1/√d lemma:
for unit `v, w`,
`‖⟨v, ∑_g u(g)·ρ(g) w⟩‖ ≤ |G| / √d`   (`schur_modulation_bound`).
Dividing by `|G|` this reads `‖⟨v, (avg) w⟩‖ ≤ 1/√d`; taking the supremum over unit `v, w`
recovers the operator-norm statement above. We state the bilinear form rather than
`Matrix.opNorm`/`ContinuousLinearMap` norm to avoid operator-norm plumbing while capturing the exact
mathematical content — this is reformulation option (ii) in the task brief, documented here.

Mathlib **has** character orthogonality (`FDRep.char_orthonormal`) but **not** the great
(matrix-coefficient) orthogonality relation `∑_g |⟨v,ρ(g)w⟩|² = |G|·‖v‖²‖w‖²/d`. We derive it here
from Schur's lemma: the averaging endomorphism `T = ∑_g ρ(g)·A·ρ(g)⁻¹` (with `A = |w⟩⟨w|` the
rank-one operator `x ↦ ⟨w,x⟩ • w`) commutes with every `ρ(h)`, hence by Schur `T = c • id`; its
scalar `c` is pinned down two ways — as `∑_g |⟨v,ρ(g)w⟩|²` (evaluate `⟨v, T v⟩`) and as `|G|/d`
(sum `⟨bᵢ, T bᵢ⟩` over an orthonormal basis and use Parseval + unitarity). No trace machinery is
needed.

### Mathlib inputs used
* `Representation`, `Representation.IsIrreducible`, `Representation.IntertwiningMap`, and crucially
  `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed` — Schur's lemma
  in the form "over an algebraically closed field, the algebra map `k → End_G(ρ)` is bijective",
  i.e. every self-intertwiner of an irreducible rep is a scalar.
* `OrthonormalBasis.sum_sq_norm_inner_right` (Parseval), `stdOrthonormalBasis`.
* `sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz for finset sums), `Real.sqrt_div`, `Real.sqrt_sq`.

Green, zero `sorry`, no new axioms (`#print axioms schur_modulation_bound` =
`[propext, Classical.choice, Quot.sound]`).
-/
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate BigOperators
open Finset

namespace SchurBound

/-- **The Schur 1/√d lemma (A025, push 7).** For a finite group `G`, an *irreducible unitary*
representation `ρ` of `G` on a finite-dimensional complex inner-product space `V` of dimension
`d = finrank ℂ V`, any modulation `u : G → ℂ` with `‖u g‖ ≤ 1`, and unit vectors `v, w`, the
averaged modulated operator obeys the dimension-only bound
`‖⟨v, ∑_g u(g)·ρ(g) w⟩‖ ≤ |G| / √d`. (Dividing by `|G|`: `‖⟨v, (1/|G|)∑_g u(g)ρ(g) w⟩‖ ≤ 1/√d`.) -/
theorem schur_modulation_bound
    {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (u : G → ℂ) (hu : ∀ g, ‖u g‖ ≤ 1)
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪v, ∑ g : G, u g • ρ g w⟫_ℂ‖ ≤ (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V) := by
  classical
  set d := Module.finrank ℂ V with hd
  -- `‖ρ g w‖ = 1` for every `g` (ρ is unitary).
  have norm_rho_w : ∀ g : G, ‖ρ g w‖ = 1 := by
    intro g
    have hsq : ‖ρ g w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (ρ g w), ← inner_self_eq_norm_sq (𝕜 := ℂ) w,
        hU g w w]
    calc ‖ρ g w‖ = Real.sqrt (‖ρ g w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖w‖ ^ 2) := by rw [hsq]
      _ = ‖w‖ := Real.sqrt_sq (norm_nonneg _)
      _ = 1 := hw
  -- The rank-one operator `A = |w⟩⟨w|`, i.e. `A x = ⟨w, x⟩ • w`.
  let A : Module.End ℂ V := (innerSL ℂ w).toLinearMap.smulRight w
  have hA : ∀ x, A x = ⟪w, x⟫_ℂ • w := fun _ => rfl
  -- The conjugated summands and the averaging endomorphism `T = ∑_g ρ(g)·A·ρ(g)⁻¹`.
  let F : G → Module.End ℂ V := fun g => ρ g * A * ρ g⁻¹
  let T : Module.End ℂ V := ∑ g : G, F g
  -- Per-summand inner-product identity `⟨x, F g x⟩ = conj⟨x, ρ(g)w⟩ · ⟨x, ρ(g)w⟩`.
  have hFg : ∀ (g : G) (x : V),
      ⟪x, F g x⟫_ℂ = conj ⟪x, ρ g w⟫_ℂ * ⟪x, ρ g w⟫_ℂ := by
    intro g x
    have hgg : ρ g (ρ g⁻¹ x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have e1 : F g x = ⟪w, ρ g⁻¹ x⟫_ℂ • ρ g w := by
      show (ρ g * A * ρ g⁻¹) x = ⟪w, ρ g⁻¹ x⟫_ℂ • ρ g w
      rw [Module.End.mul_apply, Module.End.mul_apply, hA, map_smul]
    rw [e1, inner_smul_right]
    congr 1
    rw [inner_conj_symm]
    have hu2 := hU g w (ρ g⁻¹ x)
    rw [hgg] at hu2
    exact hu2.symm
  -- `T` conjugated by `ρ h` is `T`, hence `ρ h * T = T * ρ h`.
  have hFconj : ∀ (h g : G), ρ h * F g * ρ h⁻¹ = F (h * g) := by
    intro h g
    show ρ h * (ρ g * A * ρ g⁻¹) * ρ h⁻¹ = ρ (h * g) * A * ρ (h * g)⁻¹
    rw [map_mul ρ h g, mul_inv_rev, map_mul ρ g⁻¹ h⁻¹]
    simp only [mul_assoc]
  have hTconj : ∀ h : G, ρ h * T * ρ h⁻¹ = T := by
    intro h
    show ρ h * (∑ g : G, F g) * ρ h⁻¹ = ∑ g : G, F g
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [show (∑ g : G, ρ h * F g * ρ h⁻¹) = ∑ g : G, F (h * g) from
        Finset.sum_congr rfl (fun g _ => hFconj h g)]
    have := (Equiv.mulLeft h).bijective.sum_comp F
    simpa using this
  have hTcomm : ∀ h : G, ρ h * T = T * ρ h := by
    intro h
    have h1 : ρ h⁻¹ * ρ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    calc ρ h * T = ρ h * T * (ρ h⁻¹ * ρ h) := by rw [h1, mul_one]
      _ = ρ h * T * ρ h⁻¹ * ρ h := by rw [← mul_assoc]
      _ = T * ρ h := by rw [hTconj h]
  -- `T` is a self-intertwiner, so by Schur `T = c • id`.
  have hInt : ∀ (g : G) (x : V), T (ρ g x) = ρ g (T x) := by
    intro g x
    have h2 := congrArg (fun M : Module.End ℂ V => M x) (hTcomm g)
    simp only [Module.End.mul_apply] at h2
    exact h2.symm
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective (T.intertwiningMap_of_isIntertwiningMap ρ ρ hInt)
  have hTc : ∀ x, T x = c • x := by
    intro x
    have h3 := congrArg (fun M : Representation.IntertwiningMap ρ ρ => M x) hc
    simp only [Representation.IntertwiningMap.algebraMap_apply,
      Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_one,
      LinearMap.toIntertwiningMap, id_eq] at h3
    exact h3.symm
  have hTsumapply : ∀ x, T x = ∑ g : G, F g x := fun x => LinearMap.sum_apply Finset.univ F x
  -- Evaluation 1: `⟨v, T v⟩ = c` and also `= ∑_g |⟨v, ρ(g)w⟩|²`, so `c = ∑_g |⟨v,ρ(g)w⟩|²`.
  have hvTv : ⟪v, T v⟫_ℂ = c := by
    rw [hTc v, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp
  have hcQ : c = ((∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hvTv, hTsumapply v, inner_sum,
      Finset.sum_congr rfl (fun g _ => hFg g v)]
    push_cast
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [RCLike.conj_mul]
    norm_cast
  -- Evaluation 2: `∑ᵢ ⟨bᵢ, T bᵢ⟩ = d·c` and `= |G|`, so `d·c = |G|`.
  set b := stdOrthonormalBasis ℂ V with hb
  have hdG : (d : ℂ) * c = (Fintype.card G : ℂ) := by
    have lhs : ∑ i, ⟪b i, T (b i)⟫_ℂ = (d : ℂ) * c := by
      have hterm : ∀ i, ⟪b i, T (b i)⟫_ℂ = c := by
        intro i
        rw [hTc (b i), inner_smul_right, inner_self_eq_norm_sq_to_K,
          b.orthonormal.norm_eq_one i]
        simp
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have rhs : ∑ i, ⟪b i, T (b i)⟫_ℂ = (Fintype.card G : ℂ) := by
      have step : ∀ i, ⟪b i, T (b i)⟫_ℂ
          = ∑ g : G, conj ⟪b i, ρ g w⟫_ℂ * ⟪b i, ρ g w⟫_ℂ := by
        intro i
        rw [hTsumapply (b i), inner_sum]
        exact Finset.sum_congr rfl (fun g _ => hFg g (b i))
      rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_comm]
      have inner_g : ∀ g : G,
          (∑ i, conj ⟪b i, ρ g w⟫_ℂ * ⟪b i, ρ g w⟫_ℂ) = 1 := by
        intro g
        have hcast : ∀ i, conj ⟪b i, ρ g w⟫_ℂ * ⟪b i, ρ g w⟫_ℂ
            = ((‖⟪b i, ρ g w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          intro i; rw [RCLike.conj_mul]; push_cast; norm_cast
        rw [Finset.sum_congr rfl (fun i _ => hcast i), ← Complex.ofReal_sum,
          b.sum_sq_norm_inner_right (ρ g w), norm_rho_w g]
        norm_num
      rw [Finset.sum_congr rfl (fun g _ => inner_g g), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    rw [← lhs, rhs]
  -- Combine: the great-orthogonality value `∑_g |⟨v,ρ(g)w⟩|² = |G|/d` (over ℝ).
  have hreal : (d : ℝ) * (∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2) = (Fintype.card G : ℝ) := by
    have hC : (d : ℂ) * ((∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = (Fintype.card G : ℂ) := by
      rw [← hcQ]; exact hdG
    exact_mod_cast hC
  have hcardpos : 0 < Fintype.card G := Fintype.card_pos
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hreal
      exact absurd hreal.symm (by exact_mod_cast hcardpos.ne')
    · exact h
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hQ : (∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2) = (Fintype.card G : ℝ) / d := by
    field_simp
    linarith [hreal]
  -- Cauchy–Schwarz over the `|G|` terms, then take square roots.
  have hSnn : 0 ≤ ∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ := Finset.sum_nonneg (fun g _ => norm_nonneg _)
  have hcs := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun g => ‖⟪v, ρ g w⟫_ℂ‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  rw [hQ] at hcs
  have key : (∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖) ≤ (Fintype.card G : ℝ) / Real.sqrt d := by
    have hval : Real.sqrt (((Fintype.card G : ℝ) ^ 2) / (d : ℝ))
        = (Fintype.card G : ℝ) / Real.sqrt d := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    rw [← hval, ← Real.sqrt_sq hSnn]
    apply Real.sqrt_le_sqrt
    calc (∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖) ^ 2
        ≤ ((Fintype.card G : ℝ) / d) * (Fintype.card G) := hcs
      _ = ((Fintype.card G : ℝ) ^ 2) / (d : ℝ) := by ring
  -- The modulation `u` is absorbed by `‖u g‖ ≤ 1` and the triangle inequality.
  have step1 : ‖⟪v, ∑ g : G, u g • ρ g w⟫_ℂ‖ ≤ ∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ := by
    rw [inner_sum]
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum (fun g _ => ?_)
    rw [inner_smul_right, norm_mul]
    calc ‖u g‖ * ‖⟪v, ρ g w⟫_ℂ‖ ≤ 1 * ‖⟪v, ρ g w⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_right (hu g) (norm_nonneg _)
      _ = ‖⟪v, ρ g w⟫_ℂ‖ := one_mul _
  exact le_trans step1 key

end SchurBound
