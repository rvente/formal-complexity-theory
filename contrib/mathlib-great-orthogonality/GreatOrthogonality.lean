/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente
-/
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The great (matrix-coefficient) orthogonality relation

For a finite group `G` and an irreducible **unitary** representation `ρ` of `G` on a
finite-dimensional complex inner-product space `V` of dimension `d = finrank ℂ V`, the
matrix coefficients `g ↦ ⟪v, ρ g w⟫` obey the *great orthogonality relation*
$$ \sum_{g \in G} ⟪v, ρ(g)\,w⟫ \; \overline{⟪v', ρ(g)\,w'⟫} \;=\; \frac{|G|}{d}\, ⟪v, v'⟫\, ⟪w', w⟫. $$

Mathlib already has *character* orthogonality (`Representation.char_orthonormal`,
`FDRep.char_orthonormal`), which is the diagonal-summed (trace) specialization. This file
provides the finer matrix-coefficient statement, from which character orthogonality can be
recovered by tracing.

## Main results

* `Representation.great_orthogonality`: the sesquilinear form of the relation, above.
* `Representation.great_orthogonality_norm_sq`: the diagonal (real-valued) special case
  `∑ g, ‖⟪v, ρ g w⟫‖² = |G| · ‖v‖² · ‖w‖² / d`.
* `Representation.norm_sum_smul_apply_inner_le`: the *Schur `1/√d` bound* — for any modulation
  `u : G → ℂ` with `‖u g‖ ≤ 1` and unit vectors `v, w`, the averaged modulated operator satisfies
  `‖⟪v, ∑ g, u g • ρ g w⟫‖ ≤ |G| / √d` (equivalently, dividing by `|G|`, `≤ 1/√d`).

## Implementation notes

The field is fixed to `ℂ` because the argument needs two things at once: an inner product
(so that `ρ` can be taken unitary and the matrix coefficients make sense) and Schur's lemma in
the strong "every self-intertwiner is a scalar" form, which requires an algebraically closed
field. Among `RCLike` fields only `ℂ` is algebraically closed, so `ℂ` is the natural home. Over
`ℝ` the statement genuinely differs (endomorphism algebras of real irreducibles may be `ℝ`, `ℂ`,
or `ℍ`).

Unitarity of `ρ` is taken as an explicit hypothesis `hU : ∀ g x y, ⟪ρ g x, ρ g y⟫ = ⟪x, y⟫`
rather than bundled, since mathlib currently has no `UnitaryRepresentation` structure. For a
finite group any representation admits an invariant inner product (average an arbitrary one), so
the hypothesis is no loss of generality.

The proof follows the classical route through Schur's lemma. For fixed `w, w'` the averaging
endomorphism `T = ∑ g, ρ g ∘ (|w⟩⟨w'|) ∘ ρ g⁻¹` commutes with every `ρ h`, hence by Schur
`T = c • id`; the scalar `c` is pinned down by taking the trace (`c = |G| ⟪w', w⟫ / d`), and
evaluating `⟪v, T v'⟫` two ways yields the relation.
-/

set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate BigOperators
open Finset

namespace Representation

variable {G V : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- **The great (matrix-coefficient) orthogonality relation.** For a finite group `G`, an
irreducible unitary representation `ρ` of `G` on a finite-dimensional complex inner-product space
`V` of dimension `d = finrank ℂ V`, and vectors `v, v', w, w'`,
`∑ g, ⟪v, ρ g w⟫ * conj ⟪v', ρ g w'⟫ = (|G| / d) * (⟪v, v'⟫ * ⟪w', w⟫)`.

The hypothesis `hU` says `ρ` is unitary; every representation of a finite group admits such an
inner product. Character orthogonality is the specialization `v' = v`, `w' = w` summed against a
basis. -/
theorem great_orthogonality
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v v' w w' : V) :
    ∑ g : G, ⟪v, ρ g w⟫_ℂ * conj ⟪v', ρ g w'⟫_ℂ
      = (Fintype.card G : ℂ) / (Module.finrank ℂ V) * (⟪v, v'⟫_ℂ * ⟪w', w⟫_ℂ) := by
  classical
  set d := Module.finrank ℂ V with hd
  -- `ρ g` cancels `ρ g⁻¹`.
  have hgg : ∀ (g : G) (x : V), ρ g (ρ g⁻¹ x) = x := by
    intro g x
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  -- The rank-one operator `A = |w⟩⟨w'|`, i.e. `A x = ⟪w', x⟫ • w`.
  let A : Module.End ℂ V := (innerSL ℂ w').toLinearMap.smulRight w
  have hA : ∀ x, A x = ⟪w', x⟫_ℂ • w := fun _ => rfl
  -- The conjugated summands `F g = ρ g ∘ A ∘ ρ g⁻¹` and the averaging endomorphism `T = ∑ g, F g`.
  let F : G → Module.End ℂ V := fun g => ρ g * A * ρ g⁻¹
  let T : Module.End ℂ V := ∑ g : G, F g
  -- Per-summand inner-product identity `⟪x, F g y⟫ = ⟪ρ g w', y⟫ * ⟪x, ρ g w⟫`.
  have hFg : ∀ (g : G) (x y : V), ⟪x, F g y⟫_ℂ = ⟪ρ g w', y⟫_ℂ * ⟪x, ρ g w⟫_ℂ := by
    intro g x y
    have e1 : F g y = ⟪w', ρ g⁻¹ y⟫_ℂ • ρ g w := by
      show (ρ g * A * ρ g⁻¹) y = ⟪w', ρ g⁻¹ y⟫_ℂ • ρ g w
      rw [Module.End.mul_apply, Module.End.mul_apply, hA, map_smul]
    have e2 : ⟪w', ρ g⁻¹ y⟫_ℂ = ⟪ρ g w', y⟫_ℂ := by
      have := hU g w' (ρ g⁻¹ y); rw [hgg] at this; exact this.symm
    rw [e1, inner_smul_right, e2]
  -- `T` conjugated by `ρ h` is `T`, hence `ρ h * T = T * ρ h` and `T` is a self-intertwiner.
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
    simpa using (Equiv.mulLeft h).bijective.sum_comp F
  have hTcomm : ∀ h : G, ρ h * T = T * ρ h := by
    intro h
    have h1 : ρ h⁻¹ * ρ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    calc ρ h * T = ρ h * T * (ρ h⁻¹ * ρ h) := by rw [h1, mul_one]
      _ = ρ h * T * ρ h⁻¹ * ρ h := by rw [← mul_assoc]
      _ = T * ρ h := by rw [hTconj h]
  have hInt : ∀ (g : G) (x : V), T (ρ g x) = ρ g (T x) := by
    intro g x
    have h2 := congrArg (fun M : Module.End ℂ V => M x) (hTcomm g)
    simp only [Module.End.mul_apply] at h2
    exact h2.symm
  -- Schur's lemma: `T = c • id`.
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
  -- Evaluation 1: `⟪v, T v'⟫ = ∑ g, ⟪v, ρ g w⟫ * conj ⟪v', ρ g w'⟫` and `= c * ⟪v, v'⟫`.
  have hLHS : (∑ g : G, ⟪v, ρ g w⟫_ℂ * conj ⟪v', ρ g w'⟫_ℂ) = c * ⟪v, v'⟫_ℂ := by
    have hsum : ⟪v, T v'⟫_ℂ = ∑ g : G, ⟪v, ρ g w⟫_ℂ * conj ⟪v', ρ g w'⟫_ℂ := by
      rw [hTsumapply v', inner_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [hFg g v v', inner_conj_symm, mul_comm]
    rw [← hsum, hTc v', inner_smul_right]
  -- Evaluation 2 (trace): `∑ i, ⟪b i, T (b i)⟫ = d * c` and `= |G| * ⟪w', w⟫`.
  set b := stdOrthonormalBasis ℂ V with hb
  have hdc : (d : ℂ) * c = (Fintype.card G : ℂ) * ⟪w', w⟫_ℂ := by
    have lhs : ∑ i, ⟪b i, T (b i)⟫_ℂ = (d : ℂ) * c := by
      have hterm : ∀ i, ⟪b i, T (b i)⟫_ℂ = c := by
        intro i
        rw [hTc (b i), inner_smul_right, inner_self_eq_norm_sq_to_K,
          b.orthonormal.norm_eq_one i]
        simp
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have rhs : ∑ i, ⟪b i, T (b i)⟫_ℂ = (Fintype.card G : ℂ) * ⟪w', w⟫_ℂ := by
      have step : ∀ i, ⟪b i, T (b i)⟫_ℂ
          = ∑ g : G, ⟪ρ g w', b i⟫_ℂ * ⟪b i, ρ g w⟫_ℂ := by
        intro i
        rw [hTsumapply (b i), inner_sum]
        exact Finset.sum_congr rfl (fun g _ => hFg g (b i) (b i))
      rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_comm]
      have inner_g : ∀ g : G,
          (∑ i, ⟪ρ g w', b i⟫_ℂ * ⟪b i, ρ g w⟫_ℂ) = ⟪w', w⟫_ℂ := by
        intro g
        rw [b.sum_inner_mul_inner (ρ g w') (ρ g w), hU g w' w]
      rw [Finset.sum_congr rfl (fun g _ => inner_g g), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [← lhs, rhs]
  -- Combine `(d) * LHS = |G| * (⟪v, v'⟫ * ⟪w', w⟫)` and divide.
  have hkey : (d : ℂ) * (∑ g : G, ⟪v, ρ g w⟫_ℂ * conj ⟪v', ρ g w'⟫_ℂ)
      = (Fintype.card G : ℂ) * (⟪v, v'⟫_ℂ * ⟪w', w⟫_ℂ) := by
    rw [hLHS]; rw [← mul_assoc, hdc]; ring
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · -- `d = 0`: `V` is trivial, so every vector is `0` and both sides vanish.
    have hV : ∀ x : V, x = 0 := (finrank_zero_iff_forall_zero (K := ℂ)).1 hd0
    simp [hV v, hd0]
  · have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
    field_simp
    linear_combination hkey

/-- The **diagonal** great orthogonality relation (real-valued form): for an irreducible unitary
representation `ρ` of a finite group `G` on `V` of dimension `d = finrank ℂ V`,
`∑ g, ‖⟪v, ρ g w⟫‖² = |G| · ‖v‖² · ‖w‖² / d`. This is `great_orthogonality` at `v' = v`,
`w' = w`. -/
theorem great_orthogonality_norm_sq
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v w : V) :
    ∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2
      = (Fintype.card G : ℝ) * ‖v‖ ^ 2 * ‖w‖ ^ 2 / (Module.finrank ℂ V) := by
  haveI : Nontrivial V := IsSimpleModule.nontrivial (R := MonoidAlgebra ℂ G) (M := ρ.asModule)
  have hdpos : 0 < Module.finrank ℂ V := Module.finrank_pos
  have hd0 : (Module.finrank ℂ V : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hd0c : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hC := great_orthogonality ρ hU v v w w
  have hlhs : (∑ g : G, ⟪v, ρ g w⟫_ℂ * conj ⟪v, ρ g w⟫_ℂ)
      = ((∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [mul_comm, RCLike.conj_mul]; norm_cast
  rw [hlhs] at hC
  -- Clear the division to a multiplicative ℂ-identity (keeping `⟪v,v⟫`, `⟪w,w⟫` as atoms so that
  -- `ring` sees no coercion mismatch), rewrite to norms, then descend to ℝ (no ℕ-division for
  -- `norm_cast` to trip over).
  have hCm : (Module.finrank ℂ V : ℂ) * ((∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
      = (Fintype.card G : ℂ) * (⟪v, v⟫_ℂ * ⟪w, w⟫_ℂ) := by
    rw [hC]; field_simp
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hCm
  have hCm' : (Module.finrank ℂ V : ℝ) * (∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2)
      = (Fintype.card G : ℝ) * (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
    apply Complex.ofReal_injective
    push_cast at hCm ⊢
    linear_combination hCm
  rw [eq_div_iff hd0]
  linear_combination hCm'

/-- **The Schur `1/√d` bound.** For a finite group `G`, an irreducible unitary representation `ρ`
on `V` of dimension `d = finrank ℂ V`, any modulation `u : G → ℂ` with `‖u g‖ ≤ 1`, and unit
vectors `v, w`, the averaged modulated operator satisfies
`‖⟪v, ∑ g, u g • ρ g w⟫‖ ≤ |G| / √d`. Dividing by `|G|` this reads
`‖⟪v, (1/|G|) ∑ g, u g • ρ g w⟫‖ ≤ 1/√d`. -/
theorem norm_sum_smul_apply_inner_le
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (u : G → ℂ) (hu : ∀ g, ‖u g‖ ≤ 1)
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪v, ∑ g : G, u g • ρ g w⟫_ℂ‖ ≤ (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V) := by
  classical
  set d := Module.finrank ℂ V with hd
  -- `V` is nontrivial (irreducibility), so `d > 0`.
  haveI : Nontrivial V := IsSimpleModule.nontrivial (R := MonoidAlgebra ℂ G) (M := ρ.asModule)
  have hdpos : 0 < d := Module.finrank_pos
  -- The diagonal orthogonality value, specialized to unit vectors.
  have hQ : (∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2) = (Fintype.card G : ℝ) / d := by
    rw [great_orthogonality_norm_sq ρ hU v w, hv, hw]; ring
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

end Representation
