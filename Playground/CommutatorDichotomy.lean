/-
# CommutatorDichotomy — the commutator-coset dichotomy (A025 framework, Axis 1)

Ledger thread **A025** ("quantized mixing"), framework generalization block 1
(`research/FRAMEWORK.md` §Axis 1, 2026-08-07). This file transcribes the
**commutator-coset dichotomy** (FRAMEWORK.md §1.2): for word-problem fibers over a
finite group `G` with targets `γ, γ'`,

(a) if `γ ≢ γ' (mod [G,G])`, the per-letter abelianization statistic
    `Σᵢ ab(xᵢ) ∈ Gᵃᵇ` distinguishes the fibers **perfectly** — a lossless,
    per-letter-additive summary (the `s = 1` rung);
(b) if `γ ≡ γ' (mod [G,G])`, every 1-dimensional character `χ : G → ℂˣ` has
    `χ(γ) = χ(γ')` (a character into a commutative group kills `[G,G]`, hence factors
    through `Gᵃᵇ`), so all 1-dim Fourier components of the fiber difference `P_γ − P_γ'`
    vanish; the difference is carried entirely by irreps of dimension `≥ 2`, and each
    surviving component is Schur-taxed by `InterleavedSchur.interleaved_lindep`.

## Contents

1. `abelianization_statistic_additive` — the abelian summary is per-letter additive:
   `Abelianization.of ((List.ofFn x).prod) = ∏ i, Abelianization.of (x i)`. Since `G` is
   allowed to be non-abelian, the letter-product on the `G` side is taken via
   `(List.ofFn x).prod` (an ordered fold, meaningful for any `Monoid`) rather than
   `∏ i, x i` (which needs a `CommMonoid` and would silently require `G` commutative);
   the right-hand side product lives in `Abelianization G`, a genuine `CommGroup`, so
   `∏ i, Abelianization.of (x i)` is unproblematic. This is `map_list_prod` for the
   `Abelianization.of` `MonoidHom`, repackaged through `List.map_ofFn` /
   `Fin.prod_ofFn`.
2. `fiber_separation_of_ne_abelianization` — case (a): if the targets have different
   abelianization images, the per-letter statistic of ANY factorization of `γ` differs
   from that of ANY factorization of `γ'`. Immediate from 1.
3. `onedim_char_eq_of_commutator_eq` — case (b)'s vanishing half: any 1-dimensional
   character `χ : G →* ℂˣ` agrees on commutator-equivalent targets. Proof route: `χ`
   factors through `Abelianization G` via `Abelianization.lift` (the universal property
   of `Abelianization.of`), so `χ` only sees the abelianization image.
4. `SchurTaxBound` — case (b)'s Schur-tax half, kept as a documented, **unproved** `Prop`
   (its proof needs a Peter–Weyl-style isotypic decomposition not yet in mathlib; see
   `contrib/mathlib-great-orthogonality/`). Not a theorem.

Items 1–3 are fully proved, zero `sorry`. `#print axioms` on each is exactly
`[propext, Classical.choice, Quot.sound]` (verified at authoring time; see the commit
this file lands in).

## Mathlib inputs used

* `Abelianization.of`, `Abelianization.lift`, `Abelianization.lift_apply_of`
  (`Mathlib.GroupTheory.Abelianization.Defs`) — the canonical projection `G → Gᵃᵇ` and its
  universal property (any hom to a commutative group factors uniquely through it).
* `map_list_prod` (`Mathlib.Algebra.BigOperators.Group.List.Basic`) — a `MonoidHom`
  commutes with an ordered list product; needs only `Monoid` on the source, so it is
  valid for non-abelian `G`.
* `List.map_ofFn`, `Fin.prod_ofFn` (`Mathlib.Data.List.OfFn`,
  `Mathlib.Algebra.BigOperators.Fin`) — repackage a mapped `List.ofFn` as a `Finset.prod`
  over `Fin k` (needs `CommMonoid` on the target — satisfied by `Abelianization G`).
-/
import Playground.InterleavedSchur
import Mathlib.GroupTheory.Abelianization.Defs

set_option autoImplicit false

open scoped BigOperators

namespace CommutatorDichotomy

variable {G : Type*} [Group G]

/-- **The abelian summary is per-letter additive** (FRAMEWORK.md §1.2, case (a) proof).
The abelianization of an ordered product of letters equals the (commutative) product of
the letters' individual abelianizations. The letter-product on the `G` side is taken as
`(List.ofFn x).prod`, the ordered fold — meaningful for any `Monoid`, in particular for
non-abelian `G` — while the right-hand side is a genuine `Finset.prod` over `Fin k`,
valid because `Abelianization G` is a `CommGroup`. -/
theorem abelianization_statistic_additive {k : ℕ} (x : Fin k → G) :
    Abelianization.of ((List.ofFn x).prod) = ∏ i, Abelianization.of (x i) := by
  rw [map_list_prod Abelianization.of (List.ofFn x), List.map_ofFn]
  exact Fin.prod_ofFn (Abelianization.of ∘ x)

/-- **Case (a) of the commutator-coset dichotomy: perfect fiber separation.** If two
targets `γ, γ'` have different abelianization images, then for ANY factorization
`x : Fin k → G` of `γ` and ANY factorization `y : Fin k' → G` of `γ'` (the letter counts
`k, k'` need not agree), the per-letter abelianization statistics differ. So the
statistic distinguishes `fiber_γ` from `fiber_γ'` perfectly — a lossless, per-letter
additive summary. Immediate from `abelianization_statistic_additive`. -/
theorem fiber_separation_of_ne_abelianization {γ γ' : G}
    (h : Abelianization.of γ ≠ Abelianization.of γ')
    {k : ℕ} (x : Fin k → G) (hx : (List.ofFn x).prod = γ)
    {k' : ℕ} (y : Fin k' → G) (hy : (List.ofFn y).prod = γ') :
    (∏ i, Abelianization.of (x i)) ≠ ∏ i, Abelianization.of (y i) := by
  rw [← abelianization_statistic_additive x, ← abelianization_statistic_additive y, hx, hy]
  exact h

/-- **Case (b) of the commutator-coset dichotomy: 1-dim characters vanish on
commutator-equivalent pairs.** Any monoid homomorphism `χ : G →* ℂˣ` (a 1-dimensional
representation of `G`) agrees on `γ` and `γ'` whenever they have the same abelianization
image. Proof route: `χ` maps into the commutative group `ℂˣ`, hence factors uniquely
through `Abelianization G` via `Abelianization.lift` — `χ` only ever sees `Abelianization.of`
applied to its argument, so equal abelianization images force equal character values.
This is the vanishing statement behind FRAMEWORK.md §1.2(b): the Fourier expansion of
`P_γ − P_γ'` over nontrivial 1-dim irreps has coefficients `∝ χ(γ) − χ(γ') = 0`. -/
theorem onedim_char_eq_of_commutator_eq {γ γ' : G} (χ : G →* ℂˣ)
    (h : Abelianization.of γ = Abelianization.of γ') :
    χ γ = χ γ' := by
  have h1 : (Abelianization.lift χ) (Abelianization.of γ) = χ γ := Abelianization.lift_apply_of χ γ
  have h2 : (Abelianization.lift χ) (Abelianization.of γ') = χ γ' :=
    Abelianization.lift_apply_of χ γ'
  rw [← h1, ← h2, h]

/-- **`SchurTaxBound`** — case (b)'s Schur-tax half (FRAMEWORK.md §1.2), kept as a
documented, **unproved** `Prop` (a `def`, not a `theorem`).

Statement shape: for a finite family of irreducible unitary representations `rep ρ` of
`G` (indexed by a finite type `ι`, each of dimension `≥ 2` — the non-abelian Fourier
block singled out by `onedim_char_eq_of_commutator_eq`'s vanishing above), and for any
commutator-equivalent pair `γ, γ'`, the fiber-distinguishing `advantage` of ANY scalar
unit-disc modulation system (in the sense of `InterleavedSchur.LIndepBound` — a support
structure `S`, an independent set `L` of size `α*`, unit-disc modulations `u j`) is
bounded by `C_G · s*(G)^{α*}`, where here `C_G := Σ_ρ d_ρ²` (the sum of squared
dimensions, absorbing the Fourier weights of a Peter–Weyl-style expansion of
`P_γ − P_γ'`) and `s*(G)` is realized concretely as
`sup_ρ (|G| / √d_ρ)` — the same per-irrep Schur constant
`InterleavedSchur.schur_modulation_opnorm` proves, maximized over the family.

**Why this is a `def : Prop` and not a `theorem`.** The intended proof
(FRAMEWORK.md §1.2(b)) is: (i) expand the fiber-difference indicator `P_γ − P_γ'` in the
nonabelian Fourier / Peter–Weyl basis of `G` — this isotypic decomposition, and the
matrix-coefficient orthogonality it rests on, is NOT currently in mathlib (see
`contrib/mathlib-great-orthogonality/` for the prepared orthogonality brick); (ii) bound
each surviving `d_ρ ≥ 2` component's correlation with the modulation system by
`InterleavedSchur.interleaved_lindep` (already machine-checked, group-generic); (iii) sum
the per-component bounds by the triangle inequality, weighted by the Fourier
coefficients' `d_ρ²` normalization. Step (i) is the missing ingredient, so this `Prop` is
recorded — with the shape the eventual theorem would have — rather than proved. -/
def SchurTaxBound
    {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (V : ι → Type*) [∀ ρ, NormedAddCommGroup (V ρ)] [∀ ρ, InnerProductSpace ℂ (V ρ)]
    [∀ ρ, FiniteDimensional ℂ (V ρ)]
    (rep : ∀ ρ, Representation ℂ G (V ρ)) [∀ ρ, Representation.IsIrreducible (rep ρ)]
    (_hdim : ∀ ρ, 2 ≤ Module.finrank ℂ (V ρ))
    (k : ℕ) (L : Finset (Fin k)) (γ γ' : G)
    (advantage : ℝ) : Prop :=
  Abelianization.of γ = Abelianization.of γ' →
    advantage ≤
      (∑ ρ : ι, (Module.finrank ℂ (V ρ) : ℝ) ^ 2) *
        (Finset.univ.sup' Finset.univ_nonempty
            (fun ρ : ι => (Fintype.card G : ℝ) / Real.sqrt (Module.finrank ℂ (V ρ)))) ^
          L.card

end CommutatorDichotomy
