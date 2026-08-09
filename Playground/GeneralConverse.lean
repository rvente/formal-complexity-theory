/-
# GeneralConverse — the projective-abelianness law's GENERAL converse (FRAMEWORK.md §2.2l)

Thread **A025** ("quantized mixing") / the projective-abelianness law, fresh-session block 1
(2026-08-07). See `research/FRAMEWORK.md` §2.2l for the paper theorem and its half-page proof.
This file machine-checks that proof: for **any** finite group `G` and **any** unitary
representation `ρ` attaining the triangle bound (`t_tri = s`, via a maximizer pair `(v,w)`
whose coefficient function `ζ g := ⟪v, ρ g w⟫` is nowhere zero and carries a quadratic-phase
alignment), the derived-subgroup character `χ := m|_{[G,G]}` either globalizes — forcing
`ρ` to be **projectively abelian** on `[G,G]` — or its conjugation-orbit is nontrivial, which
(via zero-freeness) is impossible. This subsumes Theorem C (the perfect-group case,
`QuadraticPhase.quadratic_phase_of_perfect`) and turns the D₅/A₄ enumerations into instances
of a single theorem.

## Setup (self-contained; no `FDRep`/character theory)

A finite group `G`, a `ℂ`-inner-product space `V`, and a representation `ρ : G → V →ₗ[ℂ] V`
given by the bare hypotheses `hhom : ∀ x y, ρ (x*y) = ρ x ∘ₗ ρ y` and unitarity
`hunit : ∀ g x y, ⟪ρ g x, ρ g y⟫ = ⟪x, y⟫`. Unit vectors `v w : V` with coefficient function
`zeta ρ v w g := ⟪v, ρ g w⟫` (the file's only presentational deviation from FRAMEWORK's plain
`⟪v, ρ g w⟫_ℂ` — purely a naming convenience, definitionally identical). A unimodular phase
`m : G → ℂ` (`hm1 : m 1 = 1`, `hmuni`, and `hmq : IsQuadraticPhase m` from `QuadraticPhase.lean`)
together with:

* `halign` — **Theorem B's output** (`AlignmentLemma.maximizer_phase_determined`, specialized):
  `m g * zeta ρ v w g = c₀ * ‖zeta ρ v w g‖` for a fixed unimodular constant `c₀`.
* `hζ` — **zero-freeness's output** (`ZeroFreeness.zero_freeness`): `zeta ρ v w g ≠ 0` for all `g`.
* `hmaxw` / `hmaxv` — the **w-slot** / **v-slot** maximality of `(v,w)` for the L¹ mass
  `∑ g, ‖⟪·, ρ g ·⟫‖`. Both are the honestly WEAKER one-sided statements (only the slot being
  varied ranges over the unit sphere, the other stays fixed at `v`/`w`) — each is implied by,
  but strictly weaker than, joint pair-maximality over `(v', w')` simultaneously.

## Contents

* **Part A** (`chi_mul`, `m_mul_right`, `m_mul_left`): the bicharacter-of-the-coboundary
  argument, both slots (the file adds the *right*-slot coboundary block that
  `QuadraticPhase.lean` does not need for the perfect-group theorem; the left-slot block is
  reused directly from there). Consequence: `χ := m|_{[G,G]}` is a genuine character of
  `commutator G`, and `m` is left/right-equivariant against it.
* **Part B** (`maximizer_in_eigenspace`, `maximizer_in_eigenspace_v`): the averaging argument —
  `w' := n⁻¹ ∑_{c ∈ [G,G]} m(c) • ρ(c) w` is shown, via the L¹-mass identity + maximality +
  a strict-convexity ("all terms on the unit sphere summing to the sphere's own count must
  coincide") argument, to force `w` itself into the `χ̄`-eigenspace of `ρ|_{[G,G]}`; symmetrically
  for `v`.
* **Part C** (`coefficient_zero_of_conj_distinct`): if `χ` is not invariant under some
  conjugation `x`, the coefficient `ζ x` is forced to `0` — contradicting zero-freeness.
* **Final theorem** (`projectively_abelian_of_attained`): assuming irreducibility (`hirr`,
  a self-contained Prop), `χ` must be conjugation-invariant, and its eigenspace — nonzero
  (it contains `w`) and `ρ`-invariant — is therefore all of `V`: `ρ ↑c = χ̄(c) • id` for every
  `c ∈ [G,G]`, i.e. `ρ` is **projectively abelian**.

Zero `sorry`, no `native_decide`. `#print axioms` on the headline theorems (bottom of file,
commented) reports exactly `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Playground.QuadraticPhase

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Finset

namespace GeneralConverse

/-! ## Small general-purpose helpers (no representation theory) -/

private theorem bijective_mulRight {G : Type*} [Group G] (a : G) :
    Function.Bijective (fun x : G => x * a) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x => x * a⁻¹, ?_, ?_⟩ <;>
    (intro x; simp [mul_assoc])

private theorem bijective_mulLeft {G : Type*} [Group G] (a : G) :
    Function.Bijective (fun x : G => a * x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x => a⁻¹ * x, ?_, ?_⟩ <;>
    (intro x; simp [← mul_assoc])

/-- For a unimodular `z : ℂ`, `z⁻¹` is exactly its conjugate. -/
private theorem inv_eq_conj_of_unimodular {z : ℂ} (hz : ‖z‖ = 1) :
    z⁻¹ = starRingEnd ℂ z := by
  have h1 : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  exact (eq_inv_of_mul_eq_one_right h1).symm

/-- **Strict-convexity rigidity.** If `n` unit vectors of a `ℂ`-inner-product space sum to a
vector of norm exactly `n`, every one of them is equal to every other. The Cauchy–Schwarz
route: `re⟪u i, u k⟫ ≤ 1` for every pair, and the sum of the `n²` such terms equals `‖S‖² = n²`
only if every term is exactly `1`; then `‖u i − u k‖² = 2 − 2·re⟪u i,u k⟫ = 0`. -/
private theorem all_eq_of_unit_sum_eq_card {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u : ι → V) (hu : ∀ i, ‖u i‖ = 1)
    (hsum : ‖∑ i, u i‖ = (Fintype.card ι : ℝ)) (i j : ι) : u i = u j := by
  classical
  set S : V := ∑ i, u i with hSdef
  set f : ι → ι → ℝ := fun i k => (⟪u i, u k⟫_ℂ).re with hfdef
  have hf_le : ∀ i k, f i k ≤ 1 := by
    intro i k
    have h1 : (⟪u i, u k⟫_ℂ).re ≤ ‖(⟪u i, u k⟫_ℂ : ℂ)‖ := Complex.re_le_norm _
    have h2 : ‖(⟪u i, u k⟫_ℂ : ℂ)‖ ≤ ‖u i‖ * ‖u k‖ := norm_inner_le_norm _ _
    rw [hu i, hu k, mul_one] at h2
    exact h1.trans h2
  have hexpand : (⟪S, S⟫_ℂ) = ∑ i : ι, ∑ k : ι, ⟪u i, u k⟫_ℂ := by
    rw [hSdef, sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
  have e1 : (⟪S, S⟫_ℂ).re = ∑ i : ι, ∑ k : ι, f i k := by
    rw [hexpand, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.re_sum _ _
  have e2 : (⟪S, S⟫_ℂ).re = (‖S‖ : ℝ) ^ 2 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) S
    simpa using h
  have hre_sum : (∑ i : ι, ∑ k : ι, f i k) = (Fintype.card ι : ℝ) ^ 2 := by
    rw [← e1, e2, hsum]
  have hslack_sum_zero : (∑ i : ι, ∑ k : ι, ((1 : ℝ) - f i k)) = 0 := by
    have step : ∀ i : ι, ∑ k : ι, ((1 : ℝ) - f i k) = (Fintype.card ι : ℝ) - ∑ k : ι, f i k := by
      intro i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
      simp
    calc (∑ i : ι, ∑ k : ι, ((1 : ℝ) - f i k))
        = ∑ i : ι, ((Fintype.card ι : ℝ) - ∑ k : ι, f i k) :=
          Finset.sum_congr rfl fun i _ => step i
      _ = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) - ∑ i : ι, ∑ k : ι, f i k := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]; ring
      _ = 0 := by rw [← sq, hre_sum]; ring
  have hslack_nonneg : ∀ p : ι, ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ (1 : ℝ) - f p k :=
    fun p k _ => sub_nonneg.mpr (hf_le p k)
  have houter_nonneg : ∀ p ∈ (Finset.univ : Finset ι), 0 ≤ ∑ k : ι, ((1 : ℝ) - f p k) :=
    fun p _ => Finset.sum_nonneg fun k _ => hslack_nonneg p k (Finset.mem_univ k)
  have houter_zero : ∀ p ∈ (Finset.univ : Finset ι), ∑ k : ι, ((1 : ℝ) - f p k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg houter_nonneg).mp hslack_sum_zero
  have hinner_zero : (1 : ℝ) - f i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => hslack_nonneg i k hk)).mp
      (houter_zero i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hfij : f i j = 1 := by linarith
  have hnorm_sub_sq : ‖u i - u j‖ ^ 2 = ‖u i‖ ^ 2 - 2 * (⟪u i, u j⟫_ℂ).re + ‖u j‖ ^ 2 := by
    have h := norm_sub_sq (𝕜 := ℂ) (u i) (u j)
    simpa using h
  have hzero : ‖u i - u j‖ ^ 2 = 0 := by
    rw [hnorm_sub_sq, hu i, hu j, show (⟪u i, u j⟫_ℂ).re = f i j from rfl, hfij]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-! ## The coefficient function and the shared hypothesis bundle -/

variable {G : Type*} [Group G] [Fintype G]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The **matrix-coefficient function** `ζ g := ⟪v, ρ g w⟫`, named for readability (purely
notational relative to FRAMEWORK's `⟪v, ρ g w⟫_ℂ`). -/
def zeta (ρ : G → V →ₗ[ℂ] V) (v w : V) (g : G) : ℂ := ⟪v, ρ g w⟫_ℂ

noncomputable instance instFintypeCommutator : Fintype (commutator G) := Fintype.ofFinite _

variable {ρ : G → V →ₗ[ℂ] V}
variable (hhom : ∀ x y : G, ρ (x * y) = ρ x ∘ₗ ρ y)
variable (hunit : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
variable {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
variable {m : G → ℂ} (hm1 : m 1 = 1) (hmuni : ∀ g, ‖m g‖ = 1)
  (hmq : QuadraticPhase.IsQuadraticPhase m)
variable {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
variable (halign : ∀ g : G, m g * zeta ρ v w g = c₀ * (‖zeta ρ v w g‖ : ℂ))
variable (hζ : ∀ g : G, zeta ρ v w g ≠ 0)
variable (hmaxw : ∀ w' : V, ‖w'‖ = 1 → (∑ g, ‖zeta ρ v w' g‖) ≤ ∑ g, ‖zeta ρ v w g‖)
variable (hmaxv : ∀ v' : V, ‖v'‖ = 1 → (∑ g, ‖zeta ρ v' w g‖) ≤ ∑ g, ‖zeta ρ v w g‖)

/-! ## Preliminaries on `ρ`: injectivity, `ρ 1 = id`, inverses, isometry -/

omit [Group G] [Fintype G] in
include hunit in
theorem rho_injective (g : G) : Function.Injective (ρ g) := by
  intro x y hxy
  have hsub : ρ g (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hzero : ⟪x - y, x - y⟫_ℂ = 0 := by
    have h := hunit g (x - y) (x - y)
    rw [hsub] at h
    simpa using h.symm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

omit [Fintype G] in
include hhom hunit in
theorem rho_one_id : ρ 1 = LinearMap.id := by
  have heq : ρ (1 * 1) = ρ 1 ∘ₗ ρ 1 := hhom 1 1
  rw [one_mul] at heq
  ext x
  have hx : ρ 1 x = ρ 1 (ρ 1 x) := by
    have h2 := congrFun (congrArg DFunLike.coe heq) x
    simpa using h2
  have hxeq : x = ρ 1 x := rho_injective hunit 1 hx
  rw [LinearMap.id_apply]
  exact hxeq.symm

omit [Fintype G] in
include hhom hunit in
theorem rho_inv_comp_left (g : G) : ρ g⁻¹ ∘ₗ ρ g = LinearMap.id := by
  have h := hhom g⁻¹ g
  rw [inv_mul_cancel] at h
  rw [← h]
  exact rho_one_id hhom hunit

omit [Fintype G] in
include hhom hunit in
theorem rho_inv_comp_right (g : G) : ρ g ∘ₗ ρ g⁻¹ = LinearMap.id := by
  have h := hhom g g⁻¹
  rw [mul_inv_cancel] at h
  rw [← h]
  exact rho_one_id hhom hunit

omit [Fintype G] in
include hhom hunit in
theorem rho_apply_inv_left (g : G) (x : V) : ρ g⁻¹ (ρ g x) = x := by
  have h := congrFun (congrArg DFunLike.coe (rho_inv_comp_left hhom hunit g)) x
  simpa using h

omit [Fintype G] in
include hhom hunit in
theorem rho_apply_inv_right (g : G) (x : V) : ρ g (ρ g⁻¹ x) = x := by
  have h := congrFun (congrArg DFunLike.coe (rho_inv_comp_right hhom hunit g)) x
  simpa using h

omit [Fintype G] in
include hhom in
theorem rho_mul_apply (x y : G) (u : V) : ρ (x * y) u = ρ x (ρ y u) := by
  rw [hhom x y, LinearMap.comp_apply]

omit [Group G] [Fintype G] in
include hunit in
theorem rho_isometry (g : G) (x : V) : ‖ρ g x‖ = ‖x‖ := by
  have h := hunit g x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h5 : (‖ρ g x‖ : ℝ) ^ 2 = (‖x‖ : ℝ) ^ 2 := by
    have h' : ((‖ρ g x‖ : ℝ) ^ 2 : ℂ) = ((‖x‖ : ℝ) ^ 2 : ℂ) := by
      linear_combination h
    exact_mod_cast h'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h5

omit [Fintype G] in
include hhom hunit in
/-- The unitarity "adjoint" identity: moving `ρ g` from the second slot of the inner product
to `ρ g⁻¹` acting on the first. -/
theorem inner_rho_adjoint (g : G) (x y : V) : ⟪x, ρ g y⟫_ℂ = ⟪ρ g⁻¹ x, y⟫_ℂ := by
  have h := hunit g (ρ g⁻¹ x) y
  rw [rho_apply_inv_right hhom hunit g x] at h
  exact h

/-! ## Part A: the derived-subgroup character -/

omit [Fintype G] in
include hm1 hmq in
/-- Right-slot multiplicativity of the coboundary (`b(x, y·z) = b(x,y)·b(x,z)`), the
mirror of `QuadraticPhase.coboundary_left_mul` needed for the right-slot vanishing block. -/
private theorem coboundary_right_mul (hmuni : ∀ g, ‖m g‖ = 1) (x y z : G) :
    QuadraticPhase.coboundary m x (y * z)
      = QuadraticPhase.coboundary m x y * QuadraticPhase.coboundary m x z := by
  have hm0 : ∀ g, m g ≠ 0 := fun g => QuadraticPhase.m_ne_zero hmuni g
  have hx : m x ≠ 0 := hm0 x
  have hy : m y ≠ 0 := hm0 y
  have hz : m z ≠ 0 := hm0 z
  have hyz : m (y * z) ≠ 0 := hm0 (y * z)
  have h := hmq x y z
  rw [hm1, mul_one, mul_assoc x y z] at h
  unfold QuadraticPhase.coboundary
  field_simp
  linear_combination h

omit [Fintype G] in
include hm1 in
private theorem coboundary_one_right (hmuni : ∀ g, ‖m g‖ = 1) (z : G) :
    QuadraticPhase.coboundary m z 1 = 1 := by
  unfold QuadraticPhase.coboundary
  rw [mul_one, hm1]
  field_simp [QuadraticPhase.m_ne_zero hmuni z]

omit [Fintype G] in
include hm1 hmq in
private theorem coboundary_inv_right (hmuni : ∀ g, ‖m g‖ = 1) (z w' : G) :
    QuadraticPhase.coboundary m z w'⁻¹ = (QuadraticPhase.coboundary m z w')⁻¹ := by
  have h := coboundary_right_mul hm1 hmq hmuni z w' w'⁻¹
  rw [mul_inv_cancel, coboundary_one_right hm1 hmuni z] at h
  have hnz : QuadraticPhase.coboundary m z w' ≠ 0 :=
    QuadraticPhase.coboundary_ne_zero (fun g => QuadraticPhase.m_ne_zero hmuni g) z w'
  field_simp
  linear_combination -h

omit [Fintype G] in
include hm1 hmq in
private theorem coboundary_right_comm (hmuni : ∀ g, ‖m g‖ = 1) (x y z : G) :
    QuadraticPhase.coboundary m z (y * x) = QuadraticPhase.coboundary m z (x * y) := by
  rw [coboundary_right_mul hm1 hmq hmuni z y x, coboundary_right_mul hm1 hmq hmuni z x y, mul_comm]

open scoped commutatorElement in
omit [Fintype G] in
include hm1 hmq in
private theorem coboundary_commutatorElement_right (hmuni : ∀ g, ‖m g‖ = 1) (x y z : G) :
    QuadraticPhase.coboundary m z ⁅x, y⁆ = 1 := by
  have hxy : (⁅x, y⁆ : G) = (x * y) * (y * x)⁻¹ := by
    rw [commutatorElement_def, mul_inv_rev]; group
  rw [hxy, coboundary_right_mul hm1 hmq hmuni z (x * y) (y * x)⁻¹,
      coboundary_inv_right hm1 hmq hmuni z (y * x), coboundary_right_comm hm1 hmq hmuni x y z]
  exact mul_inv_cancel₀
    (QuadraticPhase.coboundary_ne_zero (fun g => QuadraticPhase.m_ne_zero hmuni g) z (x * y))

omit [Fintype G] in
include hm1 hmq in
private theorem coboundary_eq_one_of_mem_commutator_right (hmuni : ∀ g, ‖m g‖ = 1)
    (z : G) {g : G} (hg : g ∈ commutator G) : QuadraticPhase.coboundary m z g = 1 := by
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g₁, g₂, rfl⟩ := hx
    exact coboundary_commutatorElement_right hm1 hmq hmuni g₁ g₂ z
  | one => exact coboundary_one_right hm1 hmuni z
  | mul x y _ _ ihx ihy =>
    rw [coboundary_right_mul hm1 hmq hmuni z x y, ihx, ihy, mul_one]
  | inv x _ ihx =>
    rw [coboundary_inv_right hm1 hmq hmuni z x, ihx, inv_one]

omit [Fintype G] in
include hm1 hmuni hmq in
/-- **`m` is right-equivariant against `[G,G]`**: `m (g · c) = m g · m c` for `c ∈ [G,G]`. -/
theorem m_mul_right (g : G) (c : commutator G) : m (g * (c : G)) = m g * m (c : G) := by
  have hb := coboundary_eq_one_of_mem_commutator_right hm1 hmq hmuni g c.2
  unfold QuadraticPhase.coboundary at hb
  have hmg : m g ≠ 0 := QuadraticPhase.m_ne_zero hmuni g
  have hmc : m (c : G) ≠ 0 := QuadraticPhase.m_ne_zero hmuni (c : G)
  field_simp at hb
  linear_combination hb

omit [Fintype G] in
include hm1 hmuni hmq in
/-- **`m` is left-equivariant against `[G,G]`**: `m (c · g) = m c · m g` for `c ∈ [G,G]`.
Direct reuse of `QuadraticPhase.coboundary_eq_one_of_mem_commutator` (the left-slot block
already in `QuadraticPhase.lean`). -/
theorem m_mul_left (c : commutator G) (g : G) : m ((c : G) * g) = m (c : G) * m g := by
  have hb := QuadraticPhase.coboundary_eq_one_of_mem_commutator
    (fun x => QuadraticPhase.m_ne_zero hmuni x) hm1 hmq c.2 g
  unfold QuadraticPhase.coboundary at hb
  have hmc : m (c : G) ≠ 0 := QuadraticPhase.m_ne_zero hmuni (c : G)
  have hmg : m g ≠ 0 := QuadraticPhase.m_ne_zero hmuni g
  field_simp at hb
  linear_combination hb

omit [Fintype G] in
include hm1 hmuni hmq in
/-- **`χ := m|_{[G,G]}` is a genuine character of `[G,G]`.** -/
theorem chi_mul (c₁ c₂ : commutator G) :
    m ((c₁ * c₂ : commutator G) : G) = m (c₁ : G) * m (c₂ : G) := by
  rw [Subgroup.coe_mul]
  exact m_mul_right hm1 hmuni hmq (c₁ : G) c₂

omit [Fintype G] in
include hm1 hmuni hmq in
/-- `m` sends inverses in `[G,G]` to conjugates. -/
private theorem m_inv_eq_conj (c : commutator G) :
    m (((c⁻¹ : commutator G) : G)) = starRingEnd ℂ (m (c : G)) := by
  have h := chi_mul hm1 hmuni hmq c c⁻¹
  rw [mul_inv_cancel, Subgroup.coe_one, hm1] at h
  have hinv : m ((c⁻¹ : commutator G) : G) = (m (c : G))⁻¹ :=
    eq_inv_of_mul_eq_one_right h.symm
  exact hinv.trans (inv_eq_conj_of_unimodular (hmuni (c : G)))

omit [Fintype G] in
include hm1 hmuni hmq in
/-- `m` sends `(c:G)⁻¹` (a plain `G`-element inverse) to the conjugate of `m (c:G)`. -/
private theorem m_inv_eq_conj' (c : commutator G) :
    m ((c : G)⁻¹) = starRingEnd ℂ (m (c : G)) := by
  have hcoe : ((c⁻¹ : commutator G) : G) = (c : G)⁻¹ := rfl
  rw [← hcoe]
  exact m_inv_eq_conj hm1 hmuni hmq c

/-! ## Part B: the averaging argument -/

include hhom hunit hw hm1 hmuni hmq hc₀ halign hζ hmaxw in
/-- **Part B (w-side).** The averaged vector `w' := n⁻¹ ∑_{c∈[G,G]} m(c)•ρ(c)w` (`n := |[G,G]|`)
is shown, via the L¹-mass identity + w-slot maximality + strict-convexity rigidity, to force
`w` itself into the `χ̄`-eigenspace: `ρ(c) w = χ̄(c) • w` for every `c ∈ [G,G]`. -/
theorem maximizer_in_eigenspace (c : commutator G) :
    ρ (c : G) w = (starRingEnd ℂ (m (c : G))) • w := by
  classical
  set n : ℕ := Fintype.card (commutator G) with hndef
  have hnpos : 0 < n := Fintype.card_pos_iff.mpr ⟨(1 : commutator G)⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  set S : V := ∑ c : commutator G, m (c : G) • ρ (c : G) w with hSdef
  set w' : V := ((n : ℝ) : ℂ)⁻¹ • S with hw'def
  have step1 : ∀ g : G, zeta ρ v w' g
      = ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, m (c : G) * zeta ρ v w (g * (c : G)) := by
    intro g
    simp only [zeta]
    rw [hw'def, map_smul, inner_smul_right, hSdef, map_sum, inner_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [map_smul, inner_smul_right, ← rho_mul_apply hhom g (c : G) w]
  have step2 : ∀ g : G, ‖zeta ρ v w' g‖
      = (n : ℝ)⁻¹ * ∑ c : commutator G, ‖zeta ρ v w (g * (c : G))‖ := by
    intro g
    have e1 : m g * zeta ρ v w' g
        = ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, m (g * (c : G)) * zeta ρ v w (g * (c : G)) := by
      rw [step1 g, ← mul_assoc, mul_comm (m g) (((n : ℝ) : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      rw [m_mul_right hm1 hmuni hmq g c]; ring
    have e2 : ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, m (g * (c : G)) * zeta ρ v w (g * (c : G))
        = ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, c₀ * (‖zeta ρ v w (g * (c : G))‖ : ℂ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      exact halign (g * (c : G))
    have e3 : ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, c₀ * (‖zeta ρ v w (g * (c : G))‖ : ℂ)
        = c₀ * ((n : ℝ) : ℂ)⁻¹ * ((∑ c : commutator G, ‖zeta ρ v w (g * (c : G))‖ : ℝ) : ℂ) := by
      have hL : ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, c₀ * (‖zeta ρ v w (g * (c : G))‖ : ℂ)
          = ∑ c : commutator G, (((n : ℝ) : ℂ)⁻¹ * c₀) * (‖zeta ρ v w (g * (c : G))‖ : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have hR : c₀ * ((n : ℝ) : ℂ)⁻¹ * ((∑ c : commutator G, ‖zeta ρ v w (g * (c : G))‖ : ℝ) : ℂ)
          = ∑ c : commutator G, (((n : ℝ) : ℂ)⁻¹ * c₀) * (‖zeta ρ v w (g * (c : G))‖ : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [hL, hR]
    have e4 : m g * zeta ρ v w' g
        = c₀ * ((n : ℝ) : ℂ)⁻¹ * ((∑ c : commutator G, ‖zeta ρ v w (g * (c : G))‖ : ℝ) : ℂ) :=
      e1.trans (e2.trans e3)
    have hnorm : ‖m g * zeta ρ v w' g‖
        = (n : ℝ)⁻¹ * ∑ c : commutator G, ‖zeta ρ v w (g * (c : G))‖ := by
      rw [e4, norm_mul, norm_mul, hc₀, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hnR.le, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg (fun c _ => norm_nonneg _))]
    rw [norm_mul, hmuni g, one_mul] at hnorm
    exact hnorm
  have step3 : ∑ g : G, ‖zeta ρ v w' g‖ = ∑ g : G, ‖zeta ρ v w g‖ := by
    have e1 : (∑ g : G, ‖zeta ρ v w' g‖)
        = (n : ℝ)⁻¹ * ∑ g : G, ∑ c : commutator G, ‖zeta ρ v w (g * (c : G))‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => step2 g
    have e2 : (∑ g : G, ∑ c : commutator G, ‖zeta ρ v w (g * (c : G))‖)
        = ∑ c : commutator G, ∑ g : G, ‖zeta ρ v w g‖ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ =>
        Function.Bijective.sum_comp (bijective_mulRight (c : G)) (fun g => ‖zeta ρ v w g‖)
    have e3 : (∑ c : commutator G, ∑ g : G, ‖zeta ρ v w g‖) = (n : ℝ) * ∑ g : G, ‖zeta ρ v w g‖ := by
      rw [Finset.sum_const, Finset.card_univ, ← hndef, nsmul_eq_mul]
    rw [e1, e2, e3, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnR), one_mul]
  have hsum_pos : 0 < ∑ g : G, ‖zeta ρ v w g‖ := by
    haveI : Nonempty G := ⟨1⟩
    exact Finset.sum_pos (fun g _ => norm_pos_iff.mpr (hζ g)) Finset.univ_nonempty
  have hw'_ne : w' ≠ 0 := by
    intro h0
    have hz : (∑ g : G, ‖zeta ρ v w' g‖) = 0 := by
      apply Finset.sum_eq_zero
      intro g _
      simp only [zeta]
      rw [h0, map_zero, inner_zero_right, norm_zero]
    rw [step3] at hz
    linarith
  have hw'_norm_pos : 0 < ‖w'‖ := norm_pos_iff.mpr hw'_ne
  have hterm_norm : ∀ c : commutator G, ‖m (c : G) • ρ (c : G) w‖ = 1 := by
    intro c
    rw [norm_smul, hmuni (c : G), rho_isometry hunit (c : G) w, hw]
    norm_num
  have hS_le : ‖S‖ ≤ (n : ℝ) := by
    rw [hSdef]
    calc ‖∑ c : commutator G, m (c : G) • ρ (c : G) w‖
        ≤ ∑ c : commutator G, ‖m (c : G) • ρ (c : G) w‖ := norm_sum_le _ _
      _ = ∑ _c : commutator G, (1 : ℝ) := Finset.sum_congr rfl fun c _ => hterm_norm c
      _ = (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, ← hndef]; simp
  have hw'_le1 : ‖w'‖ ≤ 1 := by
    rw [hw'def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnR.le]
    calc (n : ℝ)⁻¹ * ‖S‖ ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hS_le (inv_nonneg.mpr hnR.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hnR)
  have hw'_unit_le : ∑ g : G, ‖zeta ρ v (((‖w'‖ : ℝ) : ℂ)⁻¹ • w') g‖ ≤ ∑ g : G, ‖zeta ρ v w g‖ := by
    apply hmaxw
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw'_norm_pos.le,
      inv_mul_cancel₀ (ne_of_gt hw'_norm_pos)]
  have hscale : ∀ g : G,
      zeta ρ v (((‖w'‖ : ℝ) : ℂ)⁻¹ • w') g = ((‖w'‖ : ℝ) : ℂ)⁻¹ * zeta ρ v w' g := by
    intro g
    simp only [zeta]
    rw [map_smul, inner_smul_right]
  have hLHS : ∑ g : G, ‖zeta ρ v (((‖w'‖ : ℝ) : ℂ)⁻¹ • w') g‖ = (‖w'‖)⁻¹ * ∑ g : G, ‖zeta ρ v w' g‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [hscale g, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw'_norm_pos.le]
  rw [hLHS, step3] at hw'_unit_le
  have hmul : (‖w'‖) * ((‖w'‖)⁻¹ * ∑ g : G, ‖zeta ρ v w g‖) ≤ (‖w'‖) * ∑ g : G, ‖zeta ρ v w g‖ :=
    mul_le_mul_of_nonneg_left hw'_unit_le hw'_norm_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hw'_norm_pos), one_mul] at hmul
  have hmul' : 1 * (∑ g : G, ‖zeta ρ v w g‖) ≤ (‖w'‖) * ∑ g : G, ‖zeta ρ v w g‖ := by
    rw [one_mul]; exact hmul
  have hw'_ge1 : 1 ≤ ‖w'‖ := le_of_mul_le_mul_right hmul' hsum_pos
  have hw'_eq1 : ‖w'‖ = 1 := le_antisymm hw'_le1 hw'_ge1
  have hS_norm : ‖S‖ = (n : ℝ) := by
    have h1 : ‖w'‖ = (n : ℝ)⁻¹ * ‖S‖ := by
      rw [hw'def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnR.le]
    rw [hw'_eq1] at h1
    field_simp at h1
    linarith [h1]
  have hall_eq : ∀ c₁ c₂ : commutator G,
      m (c₁ : G) • ρ (c₁ : G) w = m (c₂ : G) • ρ (c₂ : G) w := fun c₁ c₂ =>
    all_eq_of_unit_sum_eq_card (fun c : commutator G => m (c : G) • ρ (c : G) w) hterm_norm
      (by rw [← hSdef, hS_norm, hndef]) c₁ c₂
  have h1 : m (c : G) • ρ (c : G) w = w := by
    have h := hall_eq c 1
    rwa [Subgroup.coe_one, hm1, one_smul, rho_one_id hhom hunit, LinearMap.id_apply] at h
  have hmc : m (c : G) ≠ 0 := QuadraticPhase.m_ne_zero hmuni (c : G)
  have h2 : ρ (c : G) w = (m (c : G))⁻¹ • w := by
    have h3 := congrArg (fun x : V => (m (c : G))⁻¹ • x) h1
    simp only [smul_smul, inv_mul_cancel₀ hmc, one_smul] at h3
    exact h3
  rw [h2, inv_eq_conj_of_unimodular (hmuni (c : G))]

include hhom hunit hv hm1 hmuni hmq hc₀ halign hζ hmaxv in
/-- **Part B (v-side).** Symmetric to `maximizer_in_eigenspace`, using the left-translate
averaging `v' := n⁻¹ ∑_{c∈[G,G]} χ̄(c) • ρ(c⁻¹) v` and the v-slot maximality `hmaxv`. -/
theorem maximizer_in_eigenspace_v (c : commutator G) :
    ρ (c : G) v = (starRingEnd ℂ (m (c : G))) • v := by
  classical
  set n : ℕ := Fintype.card (commutator G) with hndef
  have hnpos : 0 < n := Fintype.card_pos_iff.mpr ⟨(1 : commutator G)⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  set S' : V := ∑ c : commutator G, (starRingEnd ℂ (m (c : G))) • ρ ((c : G)⁻¹) v with hS'def
  set v' : V := ((n : ℝ) : ℂ)⁻¹ • S' with hv'def
  have step1 : ∀ g : G, zeta ρ v' w g
      = ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, m (c : G) * zeta ρ v w ((c : G) * g) := by
    intro g
    simp only [zeta]
    rw [hv'def, inner_smul_left, map_inv₀, Complex.conj_ofReal, hS'def, sum_inner]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [inner_smul_left, Complex.conj_conj, ← inner_rho_adjoint hhom hunit (c : G) v (ρ g w),
      ← rho_mul_apply hhom (c : G) g w]
  have step2 : ∀ g : G, ‖zeta ρ v' w g‖
      = (n : ℝ)⁻¹ * ∑ c : commutator G, ‖zeta ρ v w ((c : G) * g)‖ := by
    intro g
    have e1 : m g * zeta ρ v' w g
        = ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, m ((c : G) * g) * zeta ρ v w ((c : G) * g) := by
      rw [step1 g, ← mul_assoc, mul_comm (m g) (((n : ℝ) : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      rw [m_mul_left hm1 hmuni hmq c g]; ring
    have e2 : ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, m ((c : G) * g) * zeta ρ v w ((c : G) * g)
        = ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, c₀ * (‖zeta ρ v w ((c : G) * g)‖ : ℂ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      exact halign ((c : G) * g)
    have e3 : ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, c₀ * (‖zeta ρ v w ((c : G) * g)‖ : ℂ)
        = c₀ * ((n : ℝ) : ℂ)⁻¹ * ((∑ c : commutator G, ‖zeta ρ v w ((c : G) * g)‖ : ℝ) : ℂ) := by
      have hL : ((n : ℝ) : ℂ)⁻¹ * ∑ c : commutator G, c₀ * (‖zeta ρ v w ((c : G) * g)‖ : ℂ)
          = ∑ c : commutator G, (((n : ℝ) : ℂ)⁻¹ * c₀) * (‖zeta ρ v w ((c : G) * g)‖ : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have hR : c₀ * ((n : ℝ) : ℂ)⁻¹ * ((∑ c : commutator G, ‖zeta ρ v w ((c : G) * g)‖ : ℝ) : ℂ)
          = ∑ c : commutator G, (((n : ℝ) : ℂ)⁻¹ * c₀) * (‖zeta ρ v w ((c : G) * g)‖ : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [hL, hR]
    have e4 : m g * zeta ρ v' w g
        = c₀ * ((n : ℝ) : ℂ)⁻¹ * ((∑ c : commutator G, ‖zeta ρ v w ((c : G) * g)‖ : ℝ) : ℂ) :=
      e1.trans (e2.trans e3)
    have hnorm : ‖m g * zeta ρ v' w g‖
        = (n : ℝ)⁻¹ * ∑ c : commutator G, ‖zeta ρ v w ((c : G) * g)‖ := by
      rw [e4, norm_mul, norm_mul, hc₀, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hnR.le, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg (fun c _ => norm_nonneg _))]
    rw [norm_mul, hmuni g, one_mul] at hnorm
    exact hnorm
  have step3 : ∑ g : G, ‖zeta ρ v' w g‖ = ∑ g : G, ‖zeta ρ v w g‖ := by
    have e1 : (∑ g : G, ‖zeta ρ v' w g‖)
        = (n : ℝ)⁻¹ * ∑ g : G, ∑ c : commutator G, ‖zeta ρ v w ((c : G) * g)‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => step2 g
    have e2 : (∑ g : G, ∑ c : commutator G, ‖zeta ρ v w ((c : G) * g)‖)
        = ∑ c : commutator G, ∑ g : G, ‖zeta ρ v w g‖ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ =>
        Function.Bijective.sum_comp (bijective_mulLeft (c : G)) (fun g => ‖zeta ρ v w g‖)
    have e3 : (∑ c : commutator G, ∑ g : G, ‖zeta ρ v w g‖) = (n : ℝ) * ∑ g : G, ‖zeta ρ v w g‖ := by
      rw [Finset.sum_const, Finset.card_univ, ← hndef, nsmul_eq_mul]
    rw [e1, e2, e3, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnR), one_mul]
  have hsum_pos : 0 < ∑ g : G, ‖zeta ρ v w g‖ := by
    haveI : Nonempty G := ⟨1⟩
    exact Finset.sum_pos (fun g _ => norm_pos_iff.mpr (hζ g)) Finset.univ_nonempty
  have hv'_ne : v' ≠ 0 := by
    intro h0
    have hz : (∑ g : G, ‖zeta ρ v' w g‖) = 0 := by
      apply Finset.sum_eq_zero
      intro g _
      simp only [zeta]
      rw [h0, inner_zero_left, norm_zero]
    rw [step3] at hz
    linarith
  have hv'_norm_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'_ne
  have hterm_norm : ∀ c : commutator G, ‖(starRingEnd ℂ (m (c : G))) • ρ ((c : G)⁻¹) v‖ = 1 := by
    intro c
    rw [norm_smul, Complex.norm_conj, hmuni (c : G), rho_isometry hunit ((c : G)⁻¹) v, hv]
    norm_num
  have hS'_le : ‖S'‖ ≤ (n : ℝ) := by
    rw [hS'def]
    calc ‖∑ c : commutator G, (starRingEnd ℂ (m (c : G))) • ρ ((c : G)⁻¹) v‖
        ≤ ∑ c : commutator G, ‖(starRingEnd ℂ (m (c : G))) • ρ ((c : G)⁻¹) v‖ := norm_sum_le _ _
      _ = ∑ _c : commutator G, (1 : ℝ) := Finset.sum_congr rfl fun c _ => hterm_norm c
      _ = (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, ← hndef]; simp
  have hv'_le1 : ‖v'‖ ≤ 1 := by
    rw [hv'def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnR.le]
    calc (n : ℝ)⁻¹ * ‖S'‖ ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hS'_le (inv_nonneg.mpr hnR.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hnR)
  have hv'_unit_le : ∑ g : G, ‖zeta ρ (((‖v'‖ : ℝ) : ℂ)⁻¹ • v') w g‖ ≤ ∑ g : G, ‖zeta ρ v w g‖ := by
    apply hmaxv
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv'_norm_pos.le,
      inv_mul_cancel₀ (ne_of_gt hv'_norm_pos)]
  have hscale : ∀ g : G,
      zeta ρ (((‖v'‖ : ℝ) : ℂ)⁻¹ • v') w g = ((‖v'‖ : ℝ) : ℂ)⁻¹ * zeta ρ v' w g := by
    intro g
    simp only [zeta]
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal]
  have hLHS : ∑ g : G, ‖zeta ρ (((‖v'‖ : ℝ) : ℂ)⁻¹ • v') w g‖ = (‖v'‖)⁻¹ * ∑ g : G, ‖zeta ρ v' w g‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [hscale g, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv'_norm_pos.le]
  rw [hLHS, step3] at hv'_unit_le
  have hmul : (‖v'‖) * ((‖v'‖)⁻¹ * ∑ g : G, ‖zeta ρ v w g‖) ≤ (‖v'‖) * ∑ g : G, ‖zeta ρ v w g‖ :=
    mul_le_mul_of_nonneg_left hv'_unit_le hv'_norm_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hv'_norm_pos), one_mul] at hmul
  have hmul' : 1 * (∑ g : G, ‖zeta ρ v w g‖) ≤ (‖v'‖) * ∑ g : G, ‖zeta ρ v w g‖ := by
    rw [one_mul]; exact hmul
  have hv'_ge1 : 1 ≤ ‖v'‖ := le_of_mul_le_mul_right hmul' hsum_pos
  have hv'_eq1 : ‖v'‖ = 1 := le_antisymm hv'_le1 hv'_ge1
  have hS'_norm : ‖S'‖ = (n : ℝ) := by
    have h1 : ‖v'‖ = (n : ℝ)⁻¹ * ‖S'‖ := by
      rw [hv'def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnR.le]
    rw [hv'_eq1] at h1
    field_simp at h1
    linarith [h1]
  have hall_eq : ∀ c₁ c₂ : commutator G,
      (starRingEnd ℂ (m (c₁ : G))) • ρ ((c₁ : G)⁻¹) v = (starRingEnd ℂ (m (c₂ : G))) • ρ ((c₂ : G)⁻¹) v :=
    fun c₁ c₂ => all_eq_of_unit_sum_eq_card
      (fun c : commutator G => (starRingEnd ℂ (m (c : G))) • ρ ((c : G)⁻¹) v) hterm_norm
      (by rw [← hS'def, hS'_norm, hndef]) c₁ c₂
  have hall1 : ∀ c' : commutator G, (starRingEnd ℂ (m (c' : G))) • ρ ((c' : G)⁻¹) v = v := by
    intro c'
    have h := hall_eq c' 1
    rwa [Subgroup.coe_one, hm1, map_one, one_smul, inv_one, rho_one_id hhom hunit,
      LinearMap.id_apply] at h
  have hkey := hall1 c⁻¹
  have hcoe : ((c⁻¹ : commutator G) : G) = (c : G)⁻¹ := rfl
  rw [hcoe, inv_inv, m_inv_eq_conj' hm1 hmuni hmq c, Complex.conj_conj] at hkey
  have hmc : m (c : G) ≠ 0 := QuadraticPhase.m_ne_zero hmuni (c : G)
  have h2 : ρ (c : G) v = (m (c : G))⁻¹ • v := by
    have h3 := congrArg (fun x : V => (m (c : G))⁻¹ • x) hkey
    simp only [smul_smul, inv_mul_cancel₀ hmc, one_smul] at h3
    exact h3
  rw [h2, inv_eq_conj_of_unimodular (hmuni (c : G))]

/-! ## Part C: the contradiction half -/

include hhom hunit hv hw hm1 hmuni hmq hc₀ halign hζ hmaxw hmaxv in
/-- **Part C.** If the derived-subgroup character conjugated by `x` differs at `c`, the
coefficient `ζ x` is forced to zero — the mechanism zero-freeness later rules out. -/
theorem coefficient_zero_of_conj_distinct (x : G) (c : commutator G)
    (hne : m (x⁻¹ * (c : G) * x) ≠ m (c : G)) : zeta ρ v w x = 0 := by
  have hmem : x⁻¹ * (c : G) * x ∈ commutator G :=
    Subgroup.Normal.conj_mem' inferInstance (c : G) c.2 x
  set c' : commutator G := ⟨x⁻¹ * (c : G) * x, hmem⟩ with hc'def
  have hcv : ρ (c : G) v = starRingEnd ℂ (m (c : G)) • v :=
    maximizer_in_eigenspace_v hhom hunit hv hm1 hmuni hmq hc₀ halign hζ hmaxv c
  have hc'w : ρ (c' : G) w = starRingEnd ℂ (m (c' : G)) • w :=
    maximizer_in_eigenspace hhom hunit hw hm1 hmuni hmq hc₀ halign hζ hmaxw c'
  set w' : V := ρ x w with hw'def
  have hcw' : ρ (c : G) w' = starRingEnd ℂ (m (c' : G)) • w' := by
    have h1 : ρ (c : G) w' = ρ ((c : G) * x) w := by
      rw [hw'def, ← rho_mul_apply hhom (c : G) x w]
    have h2 : (c : G) * x = x * (c' : G) := by
      show (c : G) * x = x * (x⁻¹ * (c : G) * x)
      group
    rw [h1, h2, rho_mul_apply hhom x (c' : G) w, hc'w, map_smul]
  have hinner : (⟪v, w'⟫_ℂ : ℂ) = m (c : G) * starRingEnd ℂ (m (c' : G)) * ⟪v, w'⟫_ℂ := by
    have h1 : ⟪ρ (c : G) v, ρ (c : G) w'⟫_ℂ = ⟪v, w'⟫_ℂ := hunit (c : G) v w'
    rw [hcv, hcw', inner_smul_left, inner_smul_right, Complex.conj_conj] at h1
    linear_combination -h1
  have hne' : m (c : G) * starRingEnd ℂ (m (c' : G)) ≠ 1 := by
    intro heq
    have h3 : starRingEnd ℂ (m (c' : G)) = (m (c : G))⁻¹ := eq_inv_of_mul_eq_one_right heq
    have h5 : m (c' : G) = starRingEnd ℂ ((m (c : G))⁻¹) := by
      have h6 := congrArg (starRingEnd ℂ) h3
      rwa [Complex.conj_conj] at h6
    have h4 : m (c' : G) = m (c : G) := by
      rw [h5, inv_eq_conj_of_unimodular (hmuni (c : G)), Complex.conj_conj]
    exact hne h4
  have hfactor : (1 - m (c : G) * starRingEnd ℂ (m (c' : G))) * ⟪v, w'⟫_ℂ = 0 := by
    linear_combination hinner
  have hfactor_ne : (1 - m (c : G) * starRingEnd ℂ (m (c' : G))) ≠ 0 := by
    intro h0
    exact hne' (sub_eq_zero.mp h0).symm
  have hzero : (⟪v, w'⟫_ℂ : ℂ) = 0 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · exact absurd h hfactor_ne
    · exact h
  simp only [zeta]
  rw [← hw'def]
  exact hzero

/-! ## Final theorem: the general converse -/

include hhom hunit hv hw hm1 hmuni hmq hc₀ halign hζ hmaxw hmaxv in
/-- **The general converse (FRAMEWORK.md §2.2l), final theorem.** Given self-contained
irreducibility (`hirr`: the only `ρ`-invariant subspaces are `⊥`/`⊤`), `ρ` is
**projectively abelian** on `[G,G]`: `ρ ↑c = χ̄(c) • id` for every `c ∈ [G,G]`. -/
theorem projectively_abelian_of_attained
    (hirr : ∀ U : Submodule ℂ V, (∀ (g : G) (u : V), u ∈ U → ρ g u ∈ U) → U = ⊥ ∨ U = ⊤)
    (c : commutator G) :
    ρ (c : G) = (starRingEnd ℂ (m (c : G))) • (LinearMap.id : V →ₗ[ℂ] V) := by
  have hinv : ∀ (x : G) (c' : commutator G), m (x⁻¹ * (c' : G) * x) = m (c' : G) := by
    intro x c'
    by_contra hne
    exact hζ x (coefficient_zero_of_conj_distinct hhom hunit hv hw hm1 hmuni hmq hc₀ halign
      hζ hmaxw hmaxv x c' hne)
  let U : Submodule ℂ V :=
    { carrier := {u : V | ∀ c' : commutator G, ρ (c' : G) u = (starRingEnd ℂ (m (c' : G))) • u}
      zero_mem' := by intro c'; simp
      add_mem' := by
        intro a b ha hb c'
        simp only [Set.mem_setOf_eq] at ha hb
        rw [map_add, ha c', hb c', smul_add]
      smul_mem' := by
        intro a b hb c'
        simp only [Set.mem_setOf_eq] at hb
        rw [map_smul, hb c', smul_smul, mul_comm, ← smul_smul] }
  have hUinv : ∀ (g : G) (u : V), u ∈ U → ρ g u ∈ U := by
    intro g u hu c'
    have hmem : g⁻¹ * (c' : G) * g ∈ commutator G :=
      Subgroup.Normal.conj_mem' inferInstance (c' : G) c'.2 g
    set c'' : commutator G := ⟨g⁻¹ * (c' : G) * g, hmem⟩ with hc''def
    have h1 : ρ (c' : G) (ρ g u) = ρ (g * (c'' : G)) u := by
      have h2 : (c' : G) * g = g * (c'' : G) := by
        show (c' : G) * g = g * (g⁻¹ * (c' : G) * g)
        group
      rw [← rho_mul_apply hhom (c' : G) g u, h2]
    rw [h1, rho_mul_apply hhom g (c'' : G) u]
    have hu'' := hu c''
    rw [hu'', map_smul]
    congr 1
    have hstep := hinv g c'
    show starRingEnd ℂ (m (g⁻¹ * (c' : G) * g)) = starRingEnd ℂ (m (c' : G))
    rw [hstep]
  have hwU : w ∈ U := fun c' =>
    maximizer_in_eigenspace hhom hunit hw hm1 hmuni hmq hc₀ halign hζ hmaxw c'
  have hUne : U ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hwU
    have h0 : ‖w‖ = 0 := by rw [hwU]; exact norm_zero
    rw [hw] at h0
    norm_num at h0
  have hUtop : U = ⊤ := (hirr U hUinv).resolve_left hUne
  ext u
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  have huU : u ∈ U := by rw [hUtop]; exact Submodule.mem_top
  exact huU c

-- Verified (2026-08-07, `lake env lean Playground/GeneralConverse.lean`): every line below
-- reports exactly `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no extra axioms.
-- #print axioms chi_mul
-- #print axioms m_mul_right
-- #print axioms m_mul_left
-- #print axioms maximizer_in_eigenspace
-- #print axioms maximizer_in_eigenspace_v
-- #print axioms coefficient_zero_of_conj_distinct
-- #print axioms projectively_abelian_of_attained

end GeneralConverse
