/-
# InterleavedSchur — the operator-norm Schur bound and the interleaved factorization bound
(thread A025, push 26)

Ledger thread **A025** ("quantized mixing"), push 26 (see
`research/missing-lemma/threads/A025_quantized_mixing.md`, section "Push 26"). This file
builds on the bilinear-form Schur lemma `SchurBound.schur_modulation_bound` and mechanizes
two further steps of the push-26 program:

1. **The operator-norm form of the Schur bound.** For a finite group `G`, an irreducible
   unitary representation `ρ`, and any unit-disc modulation `u : G → ℂ`, the averaged
   modulated operator `∑_g u(g)·ρc(g)` (as a continuous linear map — every linear map on a
   finite-dimensional space is continuous, so `ρ g` is promoted via `ρc`) obeys
   `‖∑_g u(g)·ρc(g)‖ ≤ |G|/√d`. This is the operator-norm supremum of the bilinear form
   already proved in `SchurBound.lean`, recovered here by a standard normalize-and-apply
   argument (`schur_modulation_opnorm`).

2. **The interleaved factorization bound.** For `ℓ` letters `x₁,…,x_ℓ ∈ G`, unit-disc
   modulations `u₁,…,u_ℓ : G → ℂ`, and "interleaving constants" `A₀,…,A_ℓ : V →L[ℂ] V` with
   `‖Aᵢ‖ ≤ 1`, the sum over `G^ℓ` of the modulated interleaved word
   `A₀·ρc(x₁)·A₁·ρc(x₂)⋯ρc(x_ℓ)·A_ℓ` **factorizes exactly** into an alternating composition
   of the interleaving constants with the averaged operators `∑_g uᵢ(g)·ρc(g)`
   (`interleaved_factorization`, proved by induction on `ℓ`, pure Fubini + linearity — no
   analysis needed). Combined with submultiplicativity of the operator norm
   (`ContinuousLinearMap.opNorm_comp_le`) and part 1, this gives the norm bound
   `‖∑_x (∏ᵢ uᵢ(xᵢ)) • A₀·ρc(x₁)·A₁⋯ρc(x_ℓ)·A_ℓ‖ ≤ (|G|/√d)^ℓ`
   (`interleaved_schur_opnorm`).

This is exactly the special case `L = [ℓ]` (every letter free, independence number `α* = ℓ`)
of the push-26 **L-INDEP** theorem: for support-independent `L`, an interleaved system pays
one Schur factor `s_ρ` per free letter, `‖·‖ ≤ s_ρ^{|L|}`. The general L-INDEP statement
(arbitrary supports, conditioning on the non-independent letters, `LIndepBound` below) is
proved in full further down (`interleaved_lindep`, `interleaved_lindep_aux`) — see the
"L-INDEP, general case" section for the architecture.

## Mathlib inputs used

* `LinearMap.toContinuousLinearMap` (`Mathlib.Topology.Algebra.Module.FiniteDimension`) — the
  finite-dimensional-linear-maps-are-continuous equivalence, used to define `ρc`.
* `ContinuousLinearMap.opNorm_le_bound`, `opNorm_comp_le`
  (`Mathlib.Analysis.Normed.Operator.Basic`) — the defining property of the operator norm and
  its submultiplicativity.
* `Fin.consEquiv`, `Fin.prod_univ_succ`, `Equiv.sum_comp`, `Fintype.sum_prod_type` — the finite
  reindexing machinery for peeling off one letter of `Fin (ℓ+1) → G` at a time.
* `SchurBound.schur_modulation_bound` — the bilinear-form Schur lemma this file is built on.

All theorems in this file are green, zero `sorry`. `#print axioms schur_modulation_opnorm`,
`#print axioms interleaved_schur_opnorm`, and `#print axioms interleaved_lindep` are exactly
`[propext, Classical.choice, Quot.sound]` (verified 2026-08-07; see the commit this file lands
in).
-/
import Playground.SchurBound
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate BigOperators

namespace InterleavedSchur

variable {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)

/-- `ρ g`, promoted to a continuous linear map. Every linear map on a finite-dimensional
normed space is automatically continuous, so this is just a repackaging of `ρ g`. -/
noncomputable def ρc (g : G) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap (ρ g)

/-- The averaged modulated operator `∑_g u(g) · ρc(g)`, as a continuous linear map. -/
noncomputable def modSum (u : G → ℂ) : V →L[ℂ] V := ∑ g : G, u g • ρc ρ g

/-- The interleaved word `A₀ · ρc(x₁) · A₁ · ρc(x₂) ⋯ ρc(x_ℓ) · A_ℓ` for letters
`x : Fin ℓ → G` and interleaving constants `A : Fin (ℓ+1) → V →L[ℂ] V`. -/
noncomputable def interleavedWord :
    (ℓ : ℕ) → (A : Fin (ℓ + 1) → V →L[ℂ] V) → (x : Fin ℓ → G) → (V →L[ℂ] V)
  | 0, A, _ => A 0
  | ℓ + 1, A, x => A 0 ∘L ρc ρ (x 0) ∘L interleavedWord ℓ (fun i => A i.succ) (fun i => x i.succ)

/-- The composed-modulation analogue of `interleavedWord`: same recursive shape, with each
letter's `ρc(xᵢ)` replaced by the averaged operator `modSum(uᵢ) = ∑_g uᵢ(g)·ρc(g)`. This is
exactly the object `interleaved_factorization` identifies as the value of the sum over `G^ℓ`
of the modulated interleaved word. -/
noncomputable def interleavedComp :
    (ℓ : ℕ) → (A : Fin (ℓ + 1) → V →L[ℂ] V) → (u : Fin ℓ → G → ℂ) → (V →L[ℂ] V)
  | 0, A, _ => A 0
  | ℓ + 1, A, u => A 0 ∘L modSum ρ (u 0) ∘L interleavedComp ℓ (fun i => A i.succ) (fun i => u i.succ)

/-- **The interleaved factorization (A025, push 26).** The sum over all letters `x : Fin ℓ → G`
of the modulated interleaved word `(∏ᵢ uᵢ(xᵢ)) • (A₀·ρc(x₁)·A₁⋯ρc(x_ℓ)·A_ℓ)` factorizes exactly
into the alternating composition `A₀ · (∑_g u₁(g)ρc(g)) · A₁ · (∑_g u₂(g)ρc(g)) ⋯ A_ℓ`
(`interleavedComp`). Pure Fubini (peel off one letter via `Fin.consEquiv`) + linearity of each
`Aᵢ`/`ρc(g)` — no analysis, no unit-disc hypothesis needed anywhere in this step. -/
theorem interleaved_factorization :
    (ℓ : ℕ) → (u : Fin ℓ → G → ℂ) → (A : Fin (ℓ + 1) → V →L[ℂ] V) →
      ∑ x : Fin ℓ → G, (∏ i, u i (x i)) • interleavedWord ρ ℓ A x = interleavedComp ρ ℓ A u
  | 0, u, A => by simp [interleavedWord, interleavedComp]
  | ℓ + 1, u, A => by
      have hIH := interleaved_factorization ℓ (fun i => u i.succ) (fun i => A i.succ)
      apply ContinuousLinearMap.ext
      intro v
      set W : (Fin ℓ → G) → (V →L[ℂ] V) := interleavedWord ρ ℓ (fun i => A i.succ) with hW
      set P : (Fin ℓ → G) → ℂ := fun y => ∏ i, u i.succ (y i) with hP
      have step1 :
          (∑ x : Fin (ℓ + 1) → G, (∏ i, u i (x i)) • interleavedWord ρ (ℓ + 1) A x) v
            = ∑ x : Fin (ℓ + 1) → G,
                (∏ i, u i (x i)) • (A 0 (ρc ρ (x 0) (W (fun i => x i.succ) v))) := by
        simp [interleavedWord, hW]
      rw [step1]
      have step2 :
          (∑ x : Fin (ℓ + 1) → G,
              (∏ i, u i (x i)) • (A 0 (ρc ρ (x 0) (W (fun i => x i.succ) v))))
            = ∑ p : G × (Fin ℓ → G), (u 0 p.1 * P p.2) • (A 0 (ρc ρ p.1 (W p.2 v))) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (ℓ + 1) => G))
              (fun x : Fin (ℓ + 1) → G =>
                (∏ i, u i (x i)) • (A 0 (ρc ρ (x 0) (W (fun i => x i.succ) v))))]
        apply Finset.sum_congr rfl
        intro p _
        have e1 : (Fin.consEquiv (fun _ : Fin (ℓ + 1) => G)) p = Fin.cons p.1 p.2 := rfl
        simp only [e1]
        congr 2
        rw [Fin.prod_univ_succ]
        congr 1
      rw [step2, Fintype.sum_prod_type]
      have step3 : ∀ g : G,
          (∑ y : Fin ℓ → G, (u 0 g * P y) • (A 0 (ρc ρ g (W y v))))
            = u 0 g •
                (A 0 (ρc ρ g ((interleavedComp ρ ℓ (fun i => A i.succ) (fun i => u i.succ)) v))) := by
        intro g
        rw [← hIH]
        simp [mul_smul, Finset.smul_sum, hP]
      rw [Finset.sum_congr rfl (fun g _ => step3 g)]
      simp [interleavedComp, modSum]

/-- **The operator-norm Schur bound.** The operator-norm supremum of the bilinear-form Schur
lemma `SchurBound.schur_modulation_bound`: for an irreducible unitary representation `ρ` and a
unit-disc modulation `u`, `‖∑_g u(g)·ρc(g)‖ ≤ |G|/√d`. Proved for unit vectors via the standard
"take `v` proportional to `T w`" trick reducing operator norm to the bilinear form, then
extended to all `w` by homogeneity. -/
theorem schur_modulation_opnorm
    [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (u : G → ℂ) (hu : ∀ g, ‖u g‖ ≤ 1) :
    ‖∑ g : G, u g • ρc ρ g‖ ≤ (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V) := by
  show ‖modSum ρ u‖ ≤ (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)
  set C := (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V) with hCdef
  have hC0 : 0 ≤ C := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  -- Step 1: the bound holds for unit vectors `w`.
  have key : ∀ w : V, ‖w‖ = 1 → ‖modSum ρ u w‖ ≤ C := by
    intro w hw
    by_cases hTw : modSum ρ u w = 0
    · rw [hTw]; simpa using hC0
    · set Tw := modSum ρ u w with hTwdef
      have hTwnorm : ‖Tw‖ ≠ 0 := norm_ne_zero_iff.mpr hTw
      -- `vv` is the unit vector `‖Tw‖⁻¹ • Tw`.
      set vv : V := (‖Tw‖ : ℂ)⁻¹ • Tw with hvvdef
      have hvvnorm : ‖vv‖ = 1 := by
        rw [hvvdef, norm_smul]
        simp
        field_simp
      have hinner : ⟪vv, Tw⟫_ℂ = (‖Tw‖ : ℂ) := by
        rw [hvvdef, inner_smul_left]
        have hconj : (starRingEnd ℂ) ((‖Tw‖ : ℝ) : ℂ)⁻¹ = ((‖Tw‖ : ℝ) : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv, Complex.conj_ofReal]
        rw [hconj, inner_self_eq_norm_sq_to_K]
        have hne : ((‖Tw‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hTwnorm
        field_simp
        rfl
      have hTweq : Tw = ∑ g : G, u g • ρ g w := by
        rw [hTwdef, modSum]
        simp [ρc]
      have hbound := SchurBound.schur_modulation_bound ρ hU u hu vv w hvvnorm hw
      rw [← hTweq] at hbound
      rw [hinner] at hbound
      simpa using hbound
  -- Step 2: extend to all `w` by homogeneity.
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro w
  rcases eq_or_ne w 0 with hw0 | hw0
  · simp [hw0]
  · have hnorm_pos : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw0
    have hunit : ‖(‖w‖ : ℂ)⁻¹ • w‖ = 1 := by
      rw [norm_smul]
      simp
      field_simp
    have hkey := key ((‖w‖ : ℂ)⁻¹ • w) hunit
    rw [map_smul, norm_smul] at hkey
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos] at hkey
    have h2 : ‖w‖ * (‖w‖⁻¹ * ‖(modSum ρ u) w‖) ≤ ‖w‖ * C :=
      mul_le_mul_of_nonneg_left hkey hnorm_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at h2
    linarith [h2]

/-- **The interleaved Schur bound (A025, push 26 / L-INDEP, fully-interleaved case).** For `ℓ`
letters, unit-disc modulations `u₁,…,u_ℓ`, and interleaving constants `A₀,…,A_ℓ` of norm `≤ 1`,
the sum over `G^ℓ` of the modulated interleaved word obeys `‖·‖ ≤ (|G|/√d)^ℓ`: every free letter
pays exactly one Schur factor, independent of `ℓ`, `G`, or the interleaving constants beyond
`‖Aᵢ‖ ≤ 1`. Proved by induction on `ℓ` via `interleaved_factorization` (the sum *is* the
alternating composition) and submultiplicativity of the operator norm
(`ContinuousLinearMap.opNorm_comp_le`) applied at each step together with
`schur_modulation_opnorm`. -/
theorem interleaved_schur_opnorm
    [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ∀ (ℓ : ℕ) (u : Fin ℓ → G → ℂ) (hu : ∀ i g, ‖u i g‖ ≤ 1)
      (A : Fin (ℓ + 1) → V →L[ℂ] V) (hA : ∀ i, ‖A i‖ ≤ 1),
      ‖∑ x : Fin ℓ → G, (∏ i, u i (x i)) • interleavedWord ρ ℓ A x‖
        ≤ ((Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)) ^ ℓ
  | 0, u, _hu, A, hA => by
      simpa [interleaved_factorization, interleavedComp, interleavedWord] using hA 0
  | ℓ + 1, u, hu, A, hA => by
      rw [interleaved_factorization]
      have hIH := interleaved_schur_opnorm hU ℓ (fun i => u i.succ)
        (fun i g => hu i.succ g) (fun i => A i.succ) (fun i => hA i.succ)
      rw [interleaved_factorization] at hIH
      have hmod : ‖modSum ρ (u 0)‖ ≤ (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V) :=
        schur_modulation_opnorm ρ hU (u 0) (hu 0)
      show ‖A 0 ∘L modSum ρ (u 0) ∘L interleavedComp ρ ℓ (fun i => A i.succ) (fun i => u i.succ)‖
        ≤ _
      calc ‖A 0 ∘L modSum ρ (u 0) ∘L interleavedComp ρ ℓ (fun i => A i.succ) (fun i => u i.succ)‖
          ≤ ‖A 0‖ * ‖modSum ρ (u 0) ∘L interleavedComp ρ ℓ (fun i => A i.succ) (fun i => u i.succ)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖modSum ρ (u 0)‖ * ‖interleavedComp ρ ℓ (fun i => A i.succ) (fun i => u i.succ)‖) := by
            gcongr
            · exact hA 0
            · exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (((Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)) *
              ((Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)) ^ ℓ) := by
            gcongr
        _ = ((Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)) ^ (ℓ + 1) := by ring

/-! ## L-INDEP, general case (A025, push 26) — proved

The push-26 thread's general theorem (**L-INDEP**) drops the "every letter free" restriction
of `interleaved_schur_opnorm`: for `k` letters, `m` modulations `u j : (Fin k → G) → ℂ` each
depending only on the coordinates in its support `S j`, and a support-independent set `L`
(no `S j` meets `L` in more than one point), the ordered word `ρword(x) = ρc(x₀)⋯ρc(x_{k-1})`
obeys `‖∑ₓ (∏ⱼ uⱼ x) • ρword(x)‖ ≤ |G|^(k-|L|) · (|G|/√d)^|L|`: every letter outside `L` is
bounded trivially (`‖ρc(g)‖ = 1`, triangle inequality over `|G|` values), every letter in `L`
pays one Schur factor. `interleaved_schur_opnorm` above is the special case `m = k`, `S j = {j}`,
`L = Fin k` (every letter is its own singleton support, hence independent, hence free).

`LIndepBound` records the statement as a `Prop` (kept below, unchanged, for continuity with
the original push-26 formalization plan); it is discharged by `interleaved_lindep`
(`lIndepBound_holds` proves the implication) further down in this file, after `rhoWord`.

The general reduction sketched in the thread — condition on the letters outside `L` (Jensen),
merge the modulations touching each surviving letter into one unit-disc function, apply
`interleaved_schur_opnorm` — turns out to fight a naive "condition first, then recurse" proof
architecture: merging a Schur letter's modulations needs the *other* non-`L` letters already
frozen, which a left-to-right peel hasn't done yet when it reaches that letter. The proof
actually landed (`interleaved_lindep_aux`) instead generalizes the induction on `k` with an
extra operator-valued "prefix" `D` (uniformly bounded by a constant `C`, and depending only on
the `L`-complement of its argument — exactly like an extra modulation of support `Lᶜ`) that
rides along untouched by the letters of `L`; peeling one letter at a time then goes through
uniformly whether or not that letter lies in `L`, and `LIndepBound` is the special case
`D := id`, `C := 1`. See the docstring on `interleaved_lindep_aux` for the induction's two
cases. -/

/-- The ordered product `ρc(x₀) ∘L ρc(x₁) ∘L ⋯ ∘L ρc(x_{k-1})` for a word `x : Fin k → G`. -/
noncomputable def rhoWord (k : ℕ) (x : Fin k → G) : V →L[ℂ] V :=
  (List.ofFn (fun i : Fin k => ρc ρ (x i))).prod

/-- **L-INDEP (A025, push 26), general statement.** See the module docstring above. `S j` is
the support of the `j`-th modulation, `L` is a support-independent subset of the `k` letters
(hypothesis `hL`), and the conclusion bounds the sum over all words by one Schur factor per
letter of `L` and one trivial `|G|` factor per remaining letter. Kept as a `Prop` (rather than
inlined into a theorem statement) for continuity with the original formalization plan;
`lIndepBound_holds` below proves it holds, via `interleaved_lindep`. -/
def LIndepBound (k m : ℕ) (S : Fin m → Finset (Fin k)) (u : Fin m → (Fin k → G) → ℂ)
    (L : Finset (Fin k)) : Prop :=
  (∀ j, ∀ x y : Fin k → G, (∀ i ∈ S j, x i = y i) → u j x = u j y) →
  (∀ j x, ‖u j x‖ ≤ 1) →
  (∀ j, ((S j) ∩ L).card ≤ 1) →
  ‖∑ x : Fin k → G, (∏ j, u j x) • rhoWord ρ k x‖
    ≤ (Fintype.card G : ℝ) ^ (k - L.card) *
        ((Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)) ^ L.card

section Helpers

variable {k : ℕ}

def preimageSucc (T : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter (fun i => i.succ ∈ T)

lemma mem_preimageSucc {T : Finset (Fin (k + 1))} {i : Fin k} :
    i ∈ preimageSucc T ↔ i.succ ∈ T := by
  simp [preimageSucc]

lemma preimageSucc_image (T : Finset (Fin (k + 1))) :
    (preimageSucc T).image Fin.succ = T.erase 0 := by
  ext p
  simp only [Finset.mem_image, mem_preimageSucc, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Fin.succ_ne_zero i, hi⟩
  · rintro ⟨hp0, hpT⟩
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hp0
    exact ⟨i, hpT, rfl⟩

lemma preimageSucc_card (T : Finset (Fin (k + 1))) :
    (preimageSucc T).card = (T.erase 0).card := by
  rw [← preimageSucc_image T, Finset.card_image_of_injective _ (Fin.succ_injective k)]

lemma preimageSucc_card_le (T : Finset (Fin (k + 1))) :
    (preimageSucc T).card ≤ T.card := by
  rw [preimageSucc_card]; exact Finset.card_erase_le

lemma preimageSucc_inter (A B : Finset (Fin (k + 1))) :
    preimageSucc (A ∩ B) = preimageSucc A ∩ preimageSucc B := by
  ext i; simp [mem_preimageSucc]

lemma cons_agree_of_agree {S : Finset (Fin (k + 1))} {g : G} {y y' : Fin k → G}
    (h : ∀ i : Fin k, i.succ ∈ S → y i = y' i) :
    ∀ p ∈ S, (Fin.cons g y : Fin (k + 1) → G) p = (Fin.cons g y' : Fin (k + 1) → G) p := by
  intro p hp
  induction p using Fin.cases with
  | zero => simp
  | succ i => simp [h i hp]

end Helpers

theorem ρc_norm_le_one
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (g : G) : ‖ρc ρ g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have h := congrArg (RCLike.re (K := ℂ)) (hU g x x)
  simp only [inner_self_eq_norm_sq] at h
  show ‖ρc ρ g x‖ ≤ 1 * ‖x‖
  have hh : ‖ρ g x‖ = ‖x‖ := by
    nlinarith [norm_nonneg (ρ g x), norm_nonneg x, sq_nonneg (‖ρ g x‖ - ‖x‖), h]
  simp [ρc, hh]

theorem core_swap {k : ℕ} (D : (Fin k → G) → V →L[ℂ] V) (w : (Fin k → G) → ℂ)
    (Vfun : G → (Fin k → G) → ℂ) (rwd : (Fin k → G) → V →L[ℂ] V) :
    ∑ g : G, ∑ y : Fin k → G, (w y * Vfun g y) • (D y ∘L ρc ρ g ∘L rwd y)
      = ∑ y : Fin k → G, w y • (D y ∘L (modSum ρ (fun g => Vfun g y)) ∘L rwd y) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, modSum]
  rw [map_sum]
  simp only [map_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_smul]

theorem prod_norm_le_one {ι : Type*} (s : Finset ι) (v : ι → ℂ) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ s, v i‖ ≤ 1 := by
  rw [norm_prod]
  calc ∏ i ∈ s, ‖v i‖ ≤ ∏ _i ∈ s, (1:ℝ) := Finset.prod_le_prod (fun i _ => norm_nonneg _) hv
    _ = 1 := by simp

theorem lindep_step [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (k : ℕ)
    (IH : ∀ (m : ℕ) (S : Fin m → Finset (Fin k)) (u : Fin m → (Fin k → G) → ℂ)
      (L : Finset (Fin k)) (D : (Fin k → G) → V →L[ℂ] V) (C : ℝ),
      (∀ j x y, (∀ i ∈ S j, x i = y i) → u j x = u j y) →
      (∀ j x, ‖u j x‖ ≤ 1) →
      (∀ j, ((S j) ∩ L).card ≤ 1) →
      (∀ x y, (∀ i, i ∉ L → x i = y i) → D x = D y) →
      0 ≤ C → (∀ x, ‖D x‖ ≤ C) →
      ‖∑ x : Fin k → G, (∏ j, u j x) • (D x ∘L rhoWord ρ k x)‖
        ≤ C * (Fintype.card G : ℝ) ^ (k - L.card) *
            ((Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)) ^ L.card)
    (m : ℕ) (S : Fin m → Finset (Fin (k + 1))) (u : Fin m → (Fin (k + 1) → G) → ℂ)
    (L : Finset (Fin (k + 1))) (D : (Fin (k + 1) → G) → V →L[ℂ] V) (C : ℝ)
    (hSu : ∀ j x y, (∀ i ∈ S j, x i = y i) → u j x = u j y)
    (hu : ∀ j x, ‖u j x‖ ≤ 1)
    (hL : ∀ j, ((S j) ∩ L).card ≤ 1)
    (hD : ∀ x y, (∀ i, i ∉ L → x i = y i) → D x = D y)
    (hC0 : 0 ≤ C) (hCb : ∀ x, ‖D x‖ ≤ C) :
    ‖∑ x : Fin (k + 1) → G, (∏ j, u j x) • (D x ∘L rhoWord ρ (k + 1) x)‖
      ≤ C * (Fintype.card G : ℝ) ^ ((k + 1) - L.card) *
          ((Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)) ^ L.card := by
  set schur := (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V) with hschur
  have hschur_nn : 0 ≤ schur := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  -- Step 0: peel the front coordinate via `Fin.consEquiv`, rewrite `rhoWord`.
  have hrho : ∀ x : Fin (k+1) → G,
      rhoWord ρ (k+1) x = ρc ρ (x 0) ∘L rhoWord ρ k (fun i => x i.succ) := by
    intro x
    unfold rhoWord
    rw [List.ofFn_succ, List.prod_cons]
    rfl
  have hsplit :
      ∑ x : Fin (k+1) → G, (∏ j, u j x) • (D x ∘L rhoWord ρ (k+1) x)
        = ∑ g : G, ∑ y : Fin k → G,
            (∏ j, u j (Fin.cons g y)) •
              (D (Fin.cons g y) ∘L (ρc ρ g ∘L rhoWord ρ k y)) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => G))
          (fun x : Fin (k+1) → G => (∏ j, u j x) • (D x ∘L rhoWord ρ (k+1) x))]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro y _
    have e1 : (Fin.consEquiv (fun _ : Fin (k+1) => G)) (g, y) = Fin.cons g y := rfl
    rw [e1, hrho (Fin.cons g y)]
    congr 2
  rw [hsplit]
  by_cases h0 : (0 : Fin (k+1)) ∈ L
  · -- case 0 ∈ L: `0` is a Schur (free) letter.
    set L' := preimageSucc L with hL'def
    have hLcardpos : 1 ≤ L.card := Finset.card_pos.mpr ⟨0, h0⟩
    have hLcardle : L.card ≤ k + 1 := by simpa using Finset.card_le_card (Finset.subset_univ L)
    have hL'card : L'.card = L.card - 1 := by
      rw [hL'def, preimageSucc_card, Finset.card_erase_of_mem h0]
    set J0 : Finset (Fin m) := Finset.univ.filter (fun j => (0 : Fin (k+1)) ∈ S j) with hJ0def
    have hJ0mem : ∀ j, j ∈ J0 ↔ (0 : Fin (k+1)) ∈ S j := by
      intro j; simp [hJ0def]
    have hJ0prop : ∀ j, j ∈ J0 → ∀ p ∈ S j, p ∈ L → p = 0 := by
      intro j hj p hp hpL
      have hmem0 : (0 : Fin (k+1)) ∈ S j ∩ L := Finset.mem_inter.mpr ⟨(hJ0mem j).mp hj, h0⟩
      have hmemp : p ∈ S j ∩ L := Finset.mem_inter.mpr ⟨hp, hpL⟩
      exact (Finset.card_le_one_iff.mp (hL j)) hmemp hmem0
    have hJ0c : ∀ j, j ∉ J0 → (0 : Fin (k+1)) ∉ S j :=
      fun j hj => fun hmem => hj ((hJ0mem j).mpr hmem)
    -- `D` is independent of the first coordinate, since `0 ∈ L`.
    have hDindep : ∀ (g g' : G) (y : Fin k → G), D (Fin.cons g y) = D (Fin.cons g' y) := by
      intro g g' y
      apply hD
      intro p hp
      induction p using Fin.cases with
      | zero => exact absurd h0 hp
      | succ i => simp
    set D0 : (Fin k → G) → V →L[ℂ] V := fun y => D (Fin.cons 1 y) with hD0def
    have hD0eq : ∀ (g : G) (y : Fin k → G), D (Fin.cons g y) = D0 y := fun g y => hDindep g 1 y
    -- the merged unit-disc modulation at the peeled (Schur) letter
    set V0 : G → (Fin k → G) → ℂ := fun g y => ∏ j ∈ J0, u j (Fin.cons g y) with hV0def
    -- the frozen constant absorbing all modulations not touching letter `0`
    set w : (Fin k → G) → ℂ :=
      fun y => ∏ j ∈ Finset.univ.filter (fun j => (0 : Fin (k+1)) ∉ S j), u j (Fin.cons 1 y)
      with hwdef
    have hwindep : ∀ (g : G) (y : Fin k → G),
        ∏ j ∈ Finset.univ.filter (fun j => (0 : Fin (k+1)) ∉ S j), u j (Fin.cons g y) = w y := by
      intro g y
      rw [hwdef]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : (0 : Fin (k+1)) ∉ S j := (Finset.mem_filter.mp hj).2
      apply hSu
      intro p hp
      induction p using Fin.cases with
      | zero => exact absurd hp hj'
      | succ i => simp
    have hprodsplit : ∀ (g : G) (y : Fin k → G), (∏ j, u j (Fin.cons g y)) = w y * V0 g y := by
      intro g y
      have h1 := Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j => (0 : Fin (k+1)) ∈ S j) (fun j => u j (Fin.cons g y))
      rw [hwindep g y] at h1
      simp only [hV0def]
      rw [← h1]
      ring
    have heq1 :
        ∑ g : G, ∑ y : Fin k → G,
            (∏ j, u j (Fin.cons g y)) • (D (Fin.cons g y) ∘L (ρc ρ g ∘L rhoWord ρ k y))
          = ∑ g : G, ∑ y : Fin k → G, (w y * V0 g y) • (D0 y ∘L ρc ρ g ∘L rhoWord ρ k y) := by
      apply Finset.sum_congr rfl; intro g _
      apply Finset.sum_congr rfl; intro y _
      rw [hprodsplit g y, hD0eq g y]
    rw [heq1, core_swap ρ D0 w V0 (rhoWord ρ k)]
    set D'' : (Fin k → G) → V →L[ℂ] V := fun y => D0 y ∘L modSum ρ (fun g => V0 g y) with hD''def
    have heq2 : ∀ y : Fin k → G,
        D0 y ∘L (modSum ρ (fun g => V0 g y)) ∘L rhoWord ρ k y = D'' y ∘L rhoWord ρ k y := by
      intro y; rw [hD''def, ContinuousLinearMap.comp_assoc]
    simp_rw [heq2]
    -- the recursive support/modulation system at level `k`
    set S' : Fin m → Finset (Fin k) :=
      fun j => if j ∈ J0 then ∅ else preimageSucc (S j) with hS'def
    set u' : Fin m → (Fin k → G) → ℂ :=
      fun j y => if j ∈ J0 then 1 else u j (Fin.cons 1 y) with hu'def
    have hprodu' : ∀ y : Fin k → G, (∏ j, u' j y) = w y := by
      intro y
      have h1 := Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j => (0 : Fin (k+1)) ∈ S j) (fun j => u' j y)
      rw [← hJ0def] at h1
      have hJ0prod : ∏ j ∈ J0, u' j y = 1 := by
        apply Finset.prod_eq_one; intro j hj; simp [hu'def, hj]
      have hcprod :
          ∏ j ∈ Finset.univ.filter (fun j => (0 : Fin (k+1)) ∉ S j), u' j y = w y := by
        rw [hwdef]
        apply Finset.prod_congr rfl
        intro j hj
        have hj' : j ∉ J0 := by
          rw [hJ0mem]; exact (Finset.mem_filter.mp hj).2
        simp [hu'def, hj']
      rw [hJ0prod, hcprod, one_mul] at h1
      exact h1.symm
    have hSu' : ∀ j x y, (∀ i ∈ S' j, x i = y i) → u' j x = u' j y := by
      intro j x y hxy
      by_cases hj : j ∈ J0
      · simp [hu'def, hj]
      · have hjnot : (0 : Fin (k+1)) ∉ S j := hJ0c j hj
        simp only [hu'def, hj, ite_false]
        apply hSu
        intro p hp
        induction p using Fin.cases with
        | zero => exact absurd hp hjnot
        | succ i =>
            simp only [Fin.cons_succ]
            apply hxy
            simp only [hS'def, hj, ite_false]
            exact mem_preimageSucc.mpr hp
    have hLind' : ∀ j, ((S' j) ∩ L').card ≤ 1 := by
      intro j
      by_cases hj : j ∈ J0
      · simp [hS'def, hj]
      · simp only [hS'def, hj, ite_false]
        rw [hL'def, ← preimageSucc_inter]
        calc (preimageSucc (S j ∩ L)).card ≤ (S j ∩ L).card := preimageSucc_card_le _
          _ ≤ 1 := hL j
    have hD''agree : ∀ x y : Fin k → G, (∀ i, i ∉ L' → x i = y i) → D'' x = D'' y := by
      intro x y hxy
      have hD0eq2 : D0 x = D0 y := by
        simp only [hD0def]
        apply hD
        intro p hp
        induction p using Fin.cases with
        | zero => exact absurd h0 hp
        | succ i =>
            simp only [Fin.cons_succ]
            exact hxy i (fun hiL' => hp (mem_preimageSucc.mp hiL'))
      have hV0eq : ∀ g : G, V0 g x = V0 g y := by
        intro g
        simp only [hV0def]
        apply Finset.prod_congr rfl
        intro j hj
        apply hSu
        intro p hp
        induction p using Fin.cases with
        | zero => simp
        | succ i =>
            simp only [Fin.cons_succ]
            have hpL : i.succ ∉ L := by
              intro hpL
              have := hJ0prop j hj i.succ hp hpL
              exact (Fin.succ_ne_zero i) this
            exact hxy i (fun hiL' => hpL (mem_preimageSucc.mp hiL'))
      have hVfun_eq : (fun g => V0 g x) = (fun g => V0 g y) := funext hV0eq
      simp only [hD''def, hD0eq2, hVfun_eq]
    have hCbD'' : ∀ y : Fin k → G, ‖D'' y‖ ≤ C * schur := by
      intro y
      calc ‖D'' y‖ = ‖D0 y ∘L modSum ρ (fun g => V0 g y)‖ := rfl
        _ ≤ ‖D0 y‖ * ‖modSum ρ (fun g => V0 g y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * schur := by
            apply mul_le_mul (hCb _) _ (norm_nonneg _) hC0
            exact schur_modulation_opnorm ρ hU (fun g => V0 g y)
              (fun g => by
                simp only [hV0def]
                exact prod_norm_le_one J0 (fun j => u j (Fin.cons g y))
                  (fun j _ => hu j (Fin.cons g y)))
    have hu'b : ∀ j y, ‖u' j y‖ ≤ 1 := by
      intro j y
      simp only [hu'def]
      split_ifs
      · simp
      · exact hu j _
    have hIH := IH m S' u' L' D'' (C * schur) hSu' hu'b hLind' hD''agree
      (mul_nonneg hC0 hschur_nn) hCbD''
    rw [show (∑ y : Fin k → G, (∏ j, u' j y) • (D'' y ∘L rhoWord ρ k y))
          = ∑ y : Fin k → G, w y • (D'' y ∘L rhoWord ρ k y) from
        Finset.sum_congr rfl (fun y _ => by rw [hprodu' y])] at hIH
    have hexp2 : L'.card + 1 = L.card := by rw [hL'card]; omega
    calc ‖∑ y : Fin k → G, w y • (D'' y ∘L rhoWord ρ k y)‖
        ≤ (C * schur) * (Fintype.card G : ℝ) ^ (k - L'.card) * schur ^ L'.card := hIH
      _ = C * (Fintype.card G : ℝ) ^ (k + 1 - L.card) * schur ^ L.card := by
          rw [← hexp2]
          have hexp3 : k + 1 - (L'.card + 1) = k - L'.card := by omega
          rw [hexp3, pow_succ]
          ring
  · -- case 0 ∉ L: `0` is bounded trivially by the triangle inequality over its `|G|` values.
    have hLk : L.card ≤ k := by
      have hsub : L ⊆ Finset.univ.erase (0 : Fin (k+1)) := by
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        rintro rfl; exact h0 hx
      simpa using Finset.card_le_card hsub
    set L' := preimageSucc L with hL'def
    have hL'card : L'.card = L.card := by
      rw [hL'def, preimageSucc_card, Finset.erase_eq_self.mpr h0]
    calc ‖∑ g : G, ∑ y : Fin k → G,
          (∏ j, u j (Fin.cons g y)) • (D (Fin.cons g y) ∘L (ρc ρ g ∘L rhoWord ρ k y))‖
        ≤ ∑ g : G, ‖∑ y : Fin k → G,
            (∏ j, u j (Fin.cons g y)) • (D (Fin.cons g y) ∘L (ρc ρ g ∘L rhoWord ρ k y))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _g : G, C * (Fintype.card G:ℝ)^(k - L.card) * schur ^ L.card := by
          apply Finset.sum_le_sum
          intro g _
          set S' : Fin m → Finset (Fin k) := fun j => preimageSucc (S j) with hS'def
          set u' : Fin m → (Fin k → G) → ℂ := fun j y => u j (Fin.cons g y) with hu'def
          set D' : (Fin k → G) → V →L[ℂ] V := fun y => D (Fin.cons g y) ∘L ρc ρ g with hD'def
          have hSu' : ∀ j x y, (∀ i ∈ S' j, x i = y i) → u' j x = u' j y := by
            intro j x y hxy
            apply hSu
            apply cons_agree_of_agree
            intro i hi
            exact hxy i (mem_preimageSucc.mpr hi)
          have hu'b : ∀ j y, ‖u' j y‖ ≤ 1 := fun j y => hu j (Fin.cons g y)
          have hLind' : ∀ j, ((S' j) ∩ L').card ≤ 1 := by
            intro j
            rw [hS'def, hL'def, ← preimageSucc_inter]
            calc (preimageSucc (S j ∩ L)).card ≤ (S j ∩ L).card := preimageSucc_card_le _
              _ ≤ 1 := hL j
          have hD'agree : ∀ x y : Fin k → G, (∀ i, i ∉ L' → x i = y i) → D' x = D' y := by
            intro x y hxy
            have hxy2 : D (Fin.cons g x) = D (Fin.cons g y) := by
              apply hD
              intro p hp
              induction p using Fin.cases with
              | zero => simp
              | succ i =>
                  simp only [Fin.cons_succ]
                  exact hxy i (fun hiL' => hp (mem_preimageSucc.mp hiL'))
            simp [hD'def, hxy2]
          have hCb' : ∀ y, ‖D' y‖ ≤ C := by
            intro y
            calc ‖D' y‖ = ‖D (Fin.cons g y) ∘L ρc ρ g‖ := rfl
              _ ≤ ‖D (Fin.cons g y)‖ * ‖ρc ρ g‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ C * 1 := by
                  apply mul_le_mul (hCb _) (ρc_norm_le_one ρ hU g) (norm_nonneg _) hC0
              _ = C := by ring
          have hIH := IH m S' u' L' D' C hSu' hu'b hLind' hD'agree hC0 hCb'
          have heq :
              ∑ y : Fin k → G, (∏ j, u' j y) • (D' y ∘L rhoWord ρ k y)
                = ∑ y : Fin k → G,
                    (∏ j, u j (Fin.cons g y)) • (D (Fin.cons g y) ∘L (ρc ρ g ∘L rhoWord ρ k y)) := by
            apply Finset.sum_congr rfl
            intro y _
            simp only [hu'def, hD'def, ContinuousLinearMap.comp_assoc]
          rw [← heq]
          rw [hL'card] at hIH
          exact hIH
      _ = C * (Fintype.card G:ℝ) ^ (k - L.card) * schur ^ L.card * (Fintype.card G:ℝ) := by
          rw [Finset.sum_const, Finset.card_univ]; ring
      _ = C * (Fintype.card G:ℝ) ^ (k + 1 - L.card) * schur ^ L.card := by
          have hexp : k + 1 - L.card = (k - L.card) + 1 := by omega
          rw [hexp, pow_succ]
          ring

/-- **L-INDEP, general case (A025, push 26), auxiliary generalized statement.** The `D, C`
generalization needed to make the induction on `k` go through: `D` is an extra operator-valued
"prefix" (with `‖D x‖ ≤ C` uniformly, and depending only on the `L`-complement of `x`, exactly
like a modulation of support `Lᶜ`) that rides along the induction untouched by the letters of
`L`. The `LIndepBound` statement is the special case `D := id`, `C := 1`. -/
theorem interleaved_lindep_aux [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ∀ (k : ℕ) (m : ℕ) (S : Fin m → Finset (Fin k)) (u : Fin m → (Fin k → G) → ℂ)
      (L : Finset (Fin k)) (D : (Fin k → G) → V →L[ℂ] V) (C : ℝ),
      (∀ j x y, (∀ i ∈ S j, x i = y i) → u j x = u j y) →
      (∀ j x, ‖u j x‖ ≤ 1) →
      (∀ j, ((S j) ∩ L).card ≤ 1) →
      (∀ x y, (∀ i, i ∉ L → x i = y i) → D x = D y) →
      0 ≤ C → (∀ x, ‖D x‖ ≤ C) →
      ‖∑ x : Fin k → G, (∏ j, u j x) • (D x ∘L rhoWord ρ k x)‖
        ≤ C * (Fintype.card G : ℝ) ^ (k - L.card) *
            ((Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)) ^ L.card
  | 0, m, S, u, L, D, C, _hSu, hu, _hL, _hD, hC0, hCb => by
      have hLcard : L.card = 0 := by simp [Finset.eq_empty_of_isEmpty L]
      rw [Fintype.sum_unique]
      have hrho : rhoWord ρ 0 default = ContinuousLinearMap.id ℂ V := by
        unfold rhoWord; simp; rfl
      rw [hrho, ContinuousLinearMap.comp_id]
      have hbound : ‖(∏ j, u j default) • D default‖ ≤ C := by
        rw [norm_smul]
        calc ‖∏ j, u j default‖ * ‖D default‖ ≤ 1 * C := by
              apply mul_le_mul _ (hCb default) (norm_nonneg _) (by norm_num)
              exact prod_norm_le_one Finset.univ (fun j => u j default) (fun j _ => hu j default)
          _ = C := by ring
      simpa [hLcard] using hbound
  | k+1, m, S, u, L, D, C, hSu, hu, hL, hD, hC0, hCb =>
      lindep_step ρ hU k (interleaved_lindep_aux hU k) m S u L D C hSu hu hL hD hC0 hCb

/-- **L-INDEP (A025, push 26), general statement — proved.** For `k` letters, `m` modulations
`u j : (Fin k → G) → ℂ` each depending only on the coordinates in its support `S j`
(`hSu`, unit-disc `hu`), and a support-independent `L` (`hL`: no `S j` meets `L` in more than one
point), the ordered word `rhoWord ρ k x = ρc(x₀) ∘L ⋯ ∘L ρc(x_{k-1})` obeys
`‖∑ₓ (∏ⱼ uⱼ x) • rhoWord ρ k x‖ ≤ |G|^(k-|L|) · (|G|/√d)^|L|`: every letter outside `L` pays one
trivial `|G|` factor, every letter of `L` pays one Schur factor. This is the special case
`D := id`, `C := 1` of `interleaved_lindep_aux`. -/
theorem interleaved_lindep [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (k m : ℕ) (S : Fin m → Finset (Fin k)) (u : Fin m → (Fin k → G) → ℂ) (L : Finset (Fin k))
    (hSu : ∀ j x y, (∀ i ∈ S j, x i = y i) → u j x = u j y)
    (hu : ∀ j x, ‖u j x‖ ≤ 1)
    (hL : ∀ j, ((S j) ∩ L).card ≤ 1) :
    ‖∑ x : Fin k → G, (∏ j, u j x) • rhoWord ρ k x‖
      ≤ (Fintype.card G : ℝ) ^ (k - L.card) *
          ((Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ V)) ^ L.card := by
  have h := interleaved_lindep_aux ρ hU k m S u L (fun _ => ContinuousLinearMap.id ℂ V) 1
    hSu hu hL (by intro x y _; rfl) (by norm_num) (fun _ => ContinuousLinearMap.norm_id_le)
  simpa using h

/-- The `LIndepBound` `Prop` (module docstring above) is discharged by `interleaved_lindep`: the
general reduction sketched there (condition on `Lᶜ`, merge modulations per free letter, apply
`interleaved_schur_opnorm`) is exactly what `interleaved_lindep_aux`'s induction on `k`
carries out, letter by letter, via the `D, C` generalization. -/
theorem lIndepBound_holds [Representation.IsIrreducible ρ]
    (hU : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (k m : ℕ) (S : Fin m → Finset (Fin k)) (u : Fin m → (Fin k → G) → ℂ) (L : Finset (Fin k)) :
    LIndepBound ρ k m S u L :=
  fun hSu hu hL => interleaved_lindep ρ hU k m S u L hSu hu hL

end InterleavedSchur
