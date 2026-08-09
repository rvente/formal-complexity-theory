/-
# CommonEigenvector — a common eigenvector for a commuting family, and Schur's lemma

`research/FRAMEWORK.md` §2.2m thread T1: the general-attainment assembly for the
projective-abelianness law needs, as a load-bearing brick, the classical fact that a
family of pairwise-commuting endomorphisms of a nonzero finite-dimensional space over
an algebraically closed field shares a common eigenvector. This file proves that fact
(by induction on `finrank`, peeling off one eigenspace at a time), specializes it to
the image of a subgroup under a representation, and — as the second half of the brick
— proves the Schur commutant lemma: an endomorphism commuting with an irreducible
representation is scalar.

## Main results

* `exists_common_eigenvector_of_commute`: over `ℂ`, any family `T : ι → Module.End ℂ V`
  of pairwise-commuting endomorphisms of a nonzero finite-dimensional `V` has a common
  eigenvector `w ≠ 0` (each `T i` acts on `w` by some scalar `c i`). Proved by strong
  induction on an upper bound `N` for `finrank ℂ V`: if every member of the family is
  already scalar, any nonzero vector works; otherwise some `T i₀` is non-scalar, so
  `Module.End.exists_eigenvalue` (valid since `ℂ` is algebraically closed) produces a
  proper, nonzero eigenspace `E` of `T i₀` that every `T j` preserves (immediate from
  commuting with `T i₀`); the whole family restricts to `E`, `finrank E < finrank V`
  by `Submodule.finrank_lt`, and the induction hypothesis applies.
* `exists_common_eigenvector_subgroup`: the group form — a subgroup `S` whose image
  under a representation `ρ` pairwise-commutes has a common eigenvector. A direct
  instantiation of the family version with `ι := ↥S`.
* `scalar_of_commute`: **Schur's commutant lemma.** An endomorphism `T` commuting with
  an irreducible representation `ρ` (i.e. `T` is a self-intertwiner of `ρ`) is scalar:
  `∃ c, ∀ x, T x = c • x`. Obtained from
  `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`
  (the self-intertwiner algebra of an irreducible representation over an algebraically
  closed field is exactly the scalars), following the same pattern already used in
  `SchurCeiling.sum_sq_coefficient_eq`.

Green, zero `sorry`, no new axioms — see the `#print axioms` lines at the bottom of
this file.
-/
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

noncomputable section

namespace CommonEigenvector

universe u

/-- Strong-induction auxiliary: for every `N`, every nonzero finite-dimensional `ℂ`-space
`V` with `finrank ℂ V ≤ N`, and every pairwise-commuting family `T`, there is a common
eigenvector. Peels off one eigenspace of a non-scalar family member at a time. -/
private theorem aux (N : ℕ) : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] {ι : Type*} (T : ι → Module.End ℂ V),
    (∀ i j : ι, T i * T j = T j * T i) → Module.finrank ℂ V ≤ N →
    ∃ w : V, w ≠ 0 ∧ ∀ i : ι, ∃ c : ℂ, T i w = c • w := by
  induction N with
  | zero =>
    intro V _ _ _ _ ι T _ hle
    exact absurd (Nat.le_zero.mp hle) (Module.finrank_pos (R := ℂ) (M := V)).ne'
  | succ N ih =>
    intro V _ _ _ _ ι T hcomm _hle
    by_cases hscalar : ∀ i : ι, ∃ c : ℂ, ∀ v : V, T i v = c • v
    · -- Every family member is already scalar: any nonzero vector is a common
      -- eigenvector.
      obtain ⟨w, hw⟩ := exists_ne (0 : V)
      exact ⟨w, hw, fun i => (hscalar i).imp fun c hc => hc w⟩
    · -- Some `T i₀` is non-scalar: peel off one of its (proper, nonzero) eigenspaces.
      push Not at hscalar
      obtain ⟨i₀, hi₀⟩ := hscalar
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T i₀)
      set E := Module.End.eigenspace (T i₀) μ with hEdef
      have hEbot : E ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hμ
      have hEtop : E ≠ ⊤ := by
        intro htop
        obtain ⟨v₀, hv₀⟩ := hi₀ μ
        apply hv₀
        have hv₀E : v₀ ∈ E := by rw [htop]; exact Submodule.mem_top
        rw [hEdef] at hv₀E
        exact Module.End.mem_eigenspace_iff.mp hv₀E
      -- Every family member preserves `E`, since it commutes with `T i₀`.
      have hpres : ∀ j : ι, ∀ x ∈ E, T j x ∈ E := by
        intro j x hx
        rw [Module.End.mem_eigenspace_iff] at hx
        rw [Module.End.mem_eigenspace_iff]
        have hcomm' : T i₀ (T j x) = T j (T i₀ x) := by
          have h := congrArg (fun M : Module.End ℂ V => M x) (hcomm i₀ j)
          simpa only [Module.End.mul_apply] using h
        rw [hcomm', hx, map_smul]
      -- Restrict the whole family to `E`.
      let T' : ι → Module.End ℂ E := fun j => (T j).restrict (hpres j)
      have hcomm'' : ∀ i j : ι, T' i * T' j = T' j * T' i := by
        intro i j
        ext x
        have hx1 : ((T' i * T' j) x : V) = T i (T j (x : V)) := rfl
        have hx2 : ((T' j * T' i) x : V) = T j (T i (x : V)) := rfl
        have hbase : T i (T j (x : V)) = T j (T i (x : V)) := by
          have h := congrArg (fun M : Module.End ℂ V => M (x : V)) (hcomm i j)
          simpa only [Module.End.mul_apply] using h
        rw [hx1, hx2, hbase]
      haveI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hEbot
      have hlt : Module.finrank ℂ E < Module.finrank ℂ V := Submodule.finrank_lt hEtop
      have hleE : Module.finrank ℂ E ≤ N := by omega
      obtain ⟨w', hw', hcw'⟩ := ih E T' hcomm'' hleE
      refine ⟨(w' : V), ?_, ?_⟩
      · exact fun h => hw' (Submodule.coe_eq_zero.mp h)
      · intro j
        obtain ⟨c, hc⟩ := hcw' j
        refine ⟨c, ?_⟩
        have hval : (T' j w' : V) = ((c • w' : E) : V) := congrArg Subtype.val hc
        rw [Submodule.coe_smul] at hval
        exact hval

/-- **Common eigenvector for a commuting family.** Over `ℂ` (algebraically closed),
any family of pairwise-commuting endomorphisms of a nonzero finite-dimensional space
has a common eigenvector. Induction on `finrank`. -/
theorem exists_common_eigenvector_of_commute
    {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {ι : Type*} (T : ι → Module.End ℂ V)
    (hcomm : ∀ i j : ι, T i * T j = T j * T i) :
    ∃ w : V, w ≠ 0 ∧ ∀ i : ι, ∃ c : ℂ, T i w = c • w :=
  aux (Module.finrank ℂ V) V T hcomm le_rfl

/-- Group form: a subgroup whose image under a representation pairwise commutes has a
common eigenvector. -/
theorem exists_common_eigenvector_subgroup
    {G : Type*} [Group G] {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (S : Subgroup G)
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, ρ x * ρ y = ρ y * ρ x) :
    ∃ w : V, w ≠ 0 ∧ ∀ x ∈ S, ∃ c : ℂ, ρ x w = c • w := by
  obtain ⟨w, hw, hc⟩ :=
    exists_common_eigenvector_of_commute (fun s : ↥S => ρ (s : G))
      (fun i j => hcomm (i : G) i.2 (j : G) j.2)
  exact ⟨w, hw, fun x hx => hc (⟨x, hx⟩ : ↥S)⟩

/-- **Schur commutant lemma.** An endomorphism commuting with an irreducible
representation is scalar. -/
theorem scalar_of_commute
    {G : Type*} [Group G] {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (T : Module.End ℂ V) (hT : ∀ (g : G) (x : V), T (ρ g x) = ρ g (T x)) :
    ∃ c : ℂ, ∀ x : V, T x = c • x := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective (T.intertwiningMap_of_isIntertwiningMap ρ ρ hT)
  refine ⟨c, fun x => ?_⟩
  have h3 := congrArg (fun M : Representation.IntertwiningMap ρ ρ => M x) hc
  simp only [Representation.IntertwiningMap.algebraMap_apply,
    Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_one,
    LinearMap.toIntertwiningMap, id_eq] at h3
  exact h3.symm

end CommonEigenvector

-- #print axioms CommonEigenvector.exists_common_eigenvector_of_commute
-- [propext, Classical.choice, Quot.sound]
-- #print axioms CommonEigenvector.exists_common_eigenvector_subgroup
-- [propext, Classical.choice, Quot.sound]
-- #print axioms CommonEigenvector.scalar_of_commute
-- [propext, Classical.choice, Quot.sound]
