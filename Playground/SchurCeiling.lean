/-
# SchurCeiling — the spectral ceiling + flatness dichotomy (FRAMEWORK §2.2m, brick 1)

`research/FRAMEWORK.md` §2.2m (the general **attainment** direction of the
projective-abelianness law) and §2.2p (the derived closed forms for `s(SL(2,3))`,
`s(A₅)`) both turn, at the analytic core, on a single dichotomy for the matrix
coefficients `ζ g := ⟪v, ρ(g) w⟫` of an irreducible unitary representation: the L¹
mass `∑ g, ‖ζ g‖` is capped at `|G|/√d` (the Schur ceiling), the L² mass hits
`|G|/d` on the nose (great orthogonality, diagonal case), and the L¹ ceiling is
attained **exactly** when `ζ` is *flat* — every `‖ζ g‖` equal to the constant
`1/√d`. This file is the first Lean piece of that brick: three small theorems,
built entirely from `SchurBound.lean` (the ceiling) and `AlignmentLemma.lean` (the
conjugate-phase maximizer), used throughout the `s*`-ladder and D1.4.

## Main results

* `l1_coefficient_le`: the ceiling `∑ g, ‖ζ g‖ ≤ |G|/√d`, recovered from
  `SchurBound.schur_modulation_bound` by plugging in `AlignmentLemma.conjPhase ζ` as
  the modulation (its defining identity `conjPhase_mul` turns the modulated sum into
  the real L¹ mass exactly, so the Schur bound *is* the L¹ bound after this
  substitution — no new analysis, just composing the two existing bricks).
* `sum_sq_coefficient_eq`: the diagonal great-orthogonality identity
  `∑ g, ‖ζ g‖² = |G|/d` (equality, not merely a bound). `SchurBound.lean`'s proof of
  the ceiling already builds this identity as an internal step (via the averaging
  self-intertwiner `T = ∑ g, ρ(g) ∘ |w⟩⟨w| ∘ ρ(g)⁻¹`, pinned to a scalar by Schur's
  lemma and evaluated two ways); since that derivation is not exported as a
  standalone lemma, and `contrib/mathlib-great-orthogonality/GreatOrthogonality.lean`
  (which does state it, as `great_orthogonality_norm_sq`) sits outside this Lake
  package's `lean_lib` target and is not importable from `Playground`, the diagonal
  argument is transcribed here verbatim from that shared proof pattern.
* `flat_iff_l1_eq`: the **flatness dichotomy**. The L¹ ceiling is attained iff `ζ`
  is flat: `∑ g, ‖ζ g‖ = |G|/√d ↔ ∀ g, ‖ζ g‖ = 1/√d`. The (⇐) direction is a direct
  sum computation. The (⇒) direction needs no equality-case Cauchy–Schwarz lemma: with
  `sum_sq_coefficient_eq` in hand, `∑ g, (‖ζ g‖ − 1/√d)² = |G|/d − 2·|G|/d + |G|/d = 0`
  is an exact algebraic identity given the L¹-mass hypothesis, forcing every
  nonnegative summand to vanish.

Green, zero `sorry`, no new axioms — see the `#print axioms` lines at the bottom of
this file.
-/
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Playground.SchurBound
import Playground.AlignmentLemma

set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate BigOperators
open Finset

namespace SchurCeiling

variable {G V : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]

/-- **The Schur ceiling as an L¹-mass bound.** For an irreducible unitary
representation `ρ` and unit vectors `v, w`, the matrix coefficients
`ζ g := ⟪v, ρ g w⟫` obey `∑ g, ‖ζ g‖ ≤ |G|/√d`. Obtained by feeding
`AlignmentLemma.conjPhase ζ` — the unit-disc modulation whose defining identity
`conjPhase_mul` turns `u g • ζ g` into `(‖ζ g‖ : ℂ)` on the nose — into
`SchurBound.schur_modulation_bound`. -/
theorem l1_coefficient_le (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ≤ (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V) := by
  set ζ : G → ℂ := fun g => ⟪v, ρ g w⟫_ℂ with hζ
  have hbound := SchurBound.schur_modulation_bound ρ hU (AlignmentLemma.conjPhase ζ)
    (AlignmentLemma.conjPhase_norm_le ζ) v w hv hw
  have hsum_eq : ⟪v, ∑ g : G, (AlignmentLemma.conjPhase ζ g) • ρ g w⟫_ℂ
      = ((∑ g : G, ‖ζ g‖ : ℝ) : ℂ) := by
    rw [inner_sum]
    have hterm : ∀ g, ⟪v, (AlignmentLemma.conjPhase ζ g) • ρ g w⟫_ℂ = (‖ζ g‖ : ℂ) := by
      intro g
      rw [inner_smul_right]
      exact AlignmentLemma.conjPhase_mul ζ g
    rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Complex.ofReal_sum]
  rw [hsum_eq] at hbound
  have hnormeq : ‖((∑ g : G, ‖ζ g‖ : ℝ) : ℂ)‖ = ∑ g : G, ‖ζ g‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun g _ => norm_nonneg _)]
  rwa [hnormeq] at hbound

/-- **The diagonal great-orthogonality identity.** For an irreducible unitary
representation `ρ` and unit vectors `v, w`, `∑ g, ‖⟪v, ρ g w⟫‖² = |G|/d` exactly
(no `≤`, equality). Transcribed from the shared averaging-self-intertwiner argument
(also used by `SchurBound.schur_modulation_bound` and by
`contrib/mathlib-great-orthogonality/GreatOrthogonality.lean`'s
`great_orthogonality_norm_sq`, which is not importable from this Lake target). -/
theorem sum_sq_coefficient_eq (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2 = (Fintype.card G : ℝ) / (Module.finrank ℂ V) := by
  classical
  set d := Module.finrank ℂ V with hd
  have norm_rho_w : ∀ g : G, ‖ρ g w‖ = 1 := by
    intro g
    have hsq : ‖ρ g w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (ρ g w), ← inner_self_eq_norm_sq (𝕜 := ℂ) w,
        hU g w w]
    calc ‖ρ g w‖ = Real.sqrt (‖ρ g w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖w‖ ^ 2) := by rw [hsq]
      _ = ‖w‖ := Real.sqrt_sq (norm_nonneg _)
      _ = 1 := hw
  let A : Module.End ℂ V := (innerSL ℂ w).toLinearMap.smulRight w
  have hA : ∀ x, A x = ⟪w, x⟫_ℂ • w := fun _ => rfl
  let F : G → Module.End ℂ V := fun g => ρ g * A * ρ g⁻¹
  let T : Module.End ℂ V := ∑ g : G, F g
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
  field_simp
  linarith [hreal]

/-- **The flatness dichotomy.** The Schur ceiling `∑ g, ‖ζ g‖ ≤ |G|/√d` is attained
exactly when the matrix coefficients are *flat*: every `‖ζ g‖` equal to the constant
`1/√d`. (⇐) is a direct sum computation. (⇒) needs no separate Cauchy–Schwarz
equality-case lemma: `sum_sq_coefficient_eq` makes
`∑ g, (‖ζ g‖ − 1/√d)² = |G|/d − 2·|G|/d + |G|/d = 0` an exact algebraic identity
given the L¹-mass hypothesis, forcing every nonnegative summand — hence every
`‖ζ g‖ − 1/√d` — to vanish. -/
theorem flat_iff_l1_eq (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ = (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V))
      ↔ (∀ g : G, ‖⟪v, ρ g w⟫_ℂ‖ = 1 / Real.sqrt (Module.finrank ℂ V)) := by
  haveI : Nontrivial V := IsSimpleModule.nontrivial (R := MonoidAlgebra ℂ G) (M := ρ.asModule)
  have hdpos : 0 < Module.finrank ℂ V := Module.finrank_pos
  set n : ℝ := (Fintype.card G : ℝ) with hn
  set d : ℝ := (Module.finrank ℂ V : ℝ) with hd
  set s : ℝ := Real.sqrt d with hs
  have hd0 : (0:ℝ) < d := by rw [hd]; exact_mod_cast hdpos
  have hs0 : 0 < s := Real.sqrt_pos.mpr hd0
  have hsne : s ≠ 0 := hs0.ne'
  have hdne : d ≠ 0 := hd0.ne'
  have hs2 : s ^ 2 = d := Real.sq_sqrt hd0.le
  have hQ2 : ∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2 = n / d := sum_sq_coefficient_eq ρ hU v w hv hw
  constructor
  · intro hS
    have hzero : ∑ g : G, (‖⟪v, ρ g w⟫_ℂ‖ - 1 / s) ^ 2 = 0 := by
      have hexpand : ∑ g : G, (‖⟪v, ρ g w⟫_ℂ‖ - 1 / s) ^ 2
          = (∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ ^ 2)
            - 2 * (1 / s) * (∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖) + n * (1 / s) ^ 2 := by
        have : ∀ g : G, (‖⟪v, ρ g w⟫_ℂ‖ - 1 / s) ^ 2
            = ‖⟪v, ρ g w⟫_ℂ‖ ^ 2 - 2 * (1 / s) * ‖⟪v, ρ g w⟫_ℂ‖ + (1 / s) ^ 2 := by
          intro g; ring
        rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      rw [hexpand, hQ2, hS]
      have hs_inv_sq : (1 / s) ^ 2 = 1 / d := by
        rw [div_pow, one_pow, hs2]
      have hcombine : n / d - 2 * (1 / s) * (n / s) + n * (1 / s) ^ 2
          = n / d - n * (1 / s) ^ 2 := by ring
      rw [hcombine, hs_inv_sq]
      ring
    have hnonneg : ∀ g ∈ (Finset.univ : Finset G),
        0 ≤ (‖⟪v, ρ g w⟫_ℂ‖ - 1 / s) ^ 2 := fun g _ => sq_nonneg _
    intro g
    have hg0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero g (Finset.mem_univ g)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hg0
    linarith [sub_eq_zero.mp this]
  · intro hconst
    calc ∑ g : G, ‖⟪v, ρ g w⟫_ℂ‖ = ∑ _g : G, (1 / s) :=
          Finset.sum_congr rfl (fun g _ => hconst g)
      _ = n / s := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]; ring

end SchurCeiling

-- #print axioms SchurCeiling.l1_coefficient_le
-- [propext, Classical.choice, Quot.sound]
-- #print axioms SchurCeiling.sum_sq_coefficient_eq
-- [propext, Classical.choice, Quot.sound]
-- #print axioms SchurCeiling.flat_iff_l1_eq
-- [propext, Classical.choice, Quot.sound]
