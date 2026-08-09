import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm

/-!
# The solvability obstruction to Barrington's commutator AND-gadget

Barrington's theorem builds a width-5 permutation branching program for `AND(g, h)`
out of programs for `g` and `h` by the **commutator gadget**: if `P` g-computes `g`
with 5-cycle witness `α` and `Q` g-computes `h` with witness `β`, then the conjugated
product `P Q P⁻¹ Q⁻¹` g-computes `AND(g, h)` with witness the commutator `⁅α, β⁆`.
Iterating the gadget to depth `k` (an AND-tree of nesting depth `k`) drives the witness
through nested commutators. This file mechanizes the **negative half** of Barrington's
theorem — the observation that makes the choice of `S₅` load-bearing:

> the depth-`k` nested-commutator gadget can only realize witness values lying in the
> `k`-th derived subgroup, so over a **solvable** group the witness is forced to `1`
> (identity output on all inputs, i.e. the constant-`0` function) once `k` reaches the
> derived length. Non-solvability is exactly what keeps a nontrivial witness alive
> forever, which is why Barrington needs `S₅`.

This is likely a first mechanization of the solvability obstruction, and the entry
point to the open Barrington–Thérien classification (OPEN_PROBLEMS.md §1.3, B9).

## What is proved (all `sorry`-free)

* **(a) The gadget lands in the derived series.** `gadgetSet G k` is the set of witness
  values realizable by a depth-`k` pure-commutator gadget (the *set*-level model: a
  witness at depth `k+1` is an honest commutator `⁅a, b⁆` of two depth-`k` witnesses,
  not merely an element of the subgroup they generate). Then
  `gadgetSet_subset_derivedSeries : gadgetSet G k ⊆ derivedSeries G k`.

* **(b) The obstruction / collapse.** `solvable_gadget_collapse`: if
  `derivedSeries G d = ⊥` then every depth-`d` gadget witness is `1`; and
  `solvable_gadget_collapse_ge` extends this to all depths `≥ d`. Packaged for the
  typeclass in `isSolvable_gadget_collapse`.

* **(c) The contrast.** In `Equiv.Perm (Fin 5)` an explicit five-element set of even
  permutations is closed under commutator-decomposition (`Perm5.T_closed`), so it sits
  inside `gadgetSet` at **every** depth (`Perm5.T_subset_gadgetSet`); hence a nontrivial
  witness persists forever (`Perm5.nonsolvable_gadget_persists`). Combining (b) and (c)
  reproves non-solvability of `S₅` through the gadget
  (`Perm5.perm5_not_solvable_via_gadget`), independently of
  `Equiv.Perm.fin_5_not_solvable`.

* **(d, partial) Quantitative reach.** `solvable_gadget_collapse_ge` is the honest
  quantitative corollary: over a solvable group of derived length `d`, the pure
  commutator calculus reaches only the constant-`0` witness at every nesting depth
  `≥ d`. (A full Boolean-function accounting is out of scope for this self-contained
  module; see the `Barrington/` development.)

* **(e) The bound is exact.** On the solvable group `S₃ = Equiv.Perm (Fin 3)`, of derived
  length exactly `2`, the collapse threshold is pinned to that number: a nontrivial witness
  still survives at depth `1` (`Perm3.gadget_survives_depth_one_S3`: a 3-cycle is a
  commutator of two transpositions) but every witness at depth `2` is `1`
  (`Perm3.gadget_collapses_depth_two_S3`), packaged as `Perm3.gadget_bound_sharp_S3`. So the
  depth bound `d =` derived length in `solvable_gadget_collapse` is sharp, not merely
  sufficient. The depth-2 collapse is proved through the sign homomorphism
  (`Perm3.gadgetSet1_even`, `Perm3.even_commute`) rather than brute force, because deciding
  the `6⁴` nested double commutators of `S₃` directly is intractable.

## Modeling choice: set-level, not subgroup-level

The witness a gadget carries is a single group element, not a subgroup: the AND-gadget's
output witness is literally `⁅α, β⁆`, the commutator of its two input witnesses. So
`gadgetSet` is a `Set G`, and `gadgetSet G (k+1)` is the set of *honest commutators* of
pairs from `gadgetSet G k` — not the subgroup they generate. Had we modeled it as a
subgroup (`⁅gadgetSet G k, gadgetSet G k⁆`), the definition would collapse to `derivedSeries
G` verbatim and part (a) would be `le_refl`, carrying no information. The set model is
strictly smaller than the derived subgroup, so the containment `gadgetSet G k ⊆ derivedSeries
G k` is genuine content: it says the reachable witnesses are confined to the derived series,
without claiming they exhaust it.

## Frontier this opens (Barrington–Thérien)

The two halves — collapse over solvable groups, persistence over `S₅` — are the endpoints
of the **Barrington–Thérien classification** (JACM 1988): which finite monoids' bounded-width
programs capture which circuit classes. The solvable case is exactly the `ACC⁰`-vs-`NC¹`
boundary (open); this module mechanizes the group-level dichotomy that sits underneath it.
See OPEN_PROBLEMS.md §1.3 and entries B8 (AND ∉ `CC⁰`) and B9 (the classification proper).
-/

set_option autoImplicit false

namespace SolvableObstruction

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Depth-`k` gadget **witness values**, modeled as a set.

At depth `0` any witness is available (`Set.univ`). A witness at depth `k+1` is an
honest commutator `⁅a, b⁆` of two depth-`k` witnesses — exactly the value the
commutator AND-gadget produces from its two sub-witnesses. This is deliberately the
set-level model: it tracks the individual reachable elements, and is genuinely smaller
than the subgroup they generate (the containment in (a) is proper information). -/
def gadgetSet (G : Type*) [Group G] : ℕ → Set G
  | 0 => Set.univ
  | (k + 1) => {g | ∃ a ∈ gadgetSet G k, ∃ b ∈ gadgetSet G k, g = ⁅a, b⁆}

@[simp] theorem gadgetSet_zero : gadgetSet G 0 = Set.univ := rfl

theorem mem_gadgetSet_succ {k : ℕ} {g : G} :
    g ∈ gadgetSet G (k + 1) ↔ ∃ a ∈ gadgetSet G k, ∃ b ∈ gadgetSet G k, g = ⁅a, b⁆ :=
  Iff.rfl

/-! ### (a) The depth-`k` gadget lands in the `k`-th derived subgroup -/

/-- Every witness realizable by a depth-`k` commutator gadget lies in the `k`-th term of
the derived series. The engine is `commutator_mem_commutator` composed with
`derivedSeries_succ`: a commutator of two depth-`k` witnesses is a commutator of two
elements of `derivedSeries G k`, hence lands in `⁅derivedSeries G k, derivedSeries G k⁆ =
derivedSeries G (k+1)`. -/
theorem gadgetSet_subset_derivedSeries (k : ℕ) :
    gadgetSet G k ⊆ (derivedSeries G k : Set G) := by
  induction k with
  | zero =>
      intro g _
      rw [derivedSeries_zero]
      exact Subgroup.mem_top g
  | succ k ih =>
      intro g hg
      rw [mem_gadgetSet_succ] at hg
      obtain ⟨a, ha, b, hb, rfl⟩ := hg
      rw [SetLike.mem_coe, derivedSeries_succ]
      exact commutator_mem_commutator (ih ha) (ih hb)

/-! ### (b) The obstruction: over a solvable group the gadget collapses -/

/-- **Headline theorem.** If the derived series of `G` reaches the trivial subgroup at
step `d` (e.g. `d =` the derived length of a solvable group), then every depth-`d` gadget
witness is `1`. Interpreted at the level of the AND-gadget: any AND-tree of nesting depth
`d` built by the pure commutator construction has witness `1`, so it g-computes only the
constant-`0` function. The commutator AND-gadget cannot maintain a nontrivial witness
past the derived length. -/
theorem solvable_gadget_collapse {d : ℕ} (hd : derivedSeries G d = ⊥) :
    ∀ g ∈ gadgetSet G d, g = 1 := by
  intro g hg
  have hmem : g ∈ derivedSeries G d := gadgetSet_subset_derivedSeries d hg
  rw [hd, Subgroup.mem_bot] at hmem
  exact hmem

/-- The collapse is monotone: once the derived series bottoms out at depth `d`, the gadget
witness is `1` at *every* nesting depth `k ≥ d`. This is the honest quantitative statement
of reach — the pure commutator calculus computes only the constant-`0` witness from depth
`d` onward. -/
theorem solvable_gadget_collapse_ge {d : ℕ} (hd : derivedSeries G d = ⊥)
    {k : ℕ} (hk : d ≤ k) : ∀ g ∈ gadgetSet G k, g = 1 := by
  intro g hg
  have hbot : derivedSeries G k = ⊥ := le_bot_iff.mp (hd ▸ derivedSeries_antitone (G := G) hk)
  have hmem : g ∈ derivedSeries G k := gadgetSet_subset_derivedSeries k hg
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hmem

/-- Typeclass-facing form: over any solvable group there is a depth `d` at which — and
beyond which — the commutator gadget can only produce the trivial witness. -/
theorem isSolvable_gadget_collapse [IsSolvable G] :
    ∃ d, ∀ k, d ≤ k → ∀ g ∈ gadgetSet G k, g = 1 := by
  obtain ⟨d, hd⟩ := (isSolvable_def G).mp ‹IsSolvable G›
  exact ⟨d, fun _ hk => solvable_gadget_collapse_ge hd hk⟩

/-! ### (c) The contrast: in `S₅` a nontrivial witness persists at every depth -/

namespace Perm5

open Equiv

/-- Five explicit **even** permutations of `Fin 5` (each is a product of the given
`toFun`/`invFun` arrays). They form a set closed under commutator-decomposition
(`T_closed`): every one of them is an honest commutator of two others. Found by search;
verified by `decide`. -/
def a : Perm (Fin 5) := ⟨![1, 0, 4, 3, 2], ![1, 0, 4, 3, 2], by decide, by decide⟩
def b : Perm (Fin 5) := ⟨![2, 1, 4, 3, 0], ![4, 1, 0, 3, 2], by decide, by decide⟩
def c : Perm (Fin 5) := ⟨![1, 4, 0, 2, 3], ![2, 0, 3, 4, 1], by decide, by decide⟩
def d : Perm (Fin 5) := ⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0], by decide, by decide⟩
def e : Perm (Fin 5) := ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩

/-- The commutator-closed witness set. -/
def T : Set (Perm (Fin 5)) := {a, b, c, d, e}

/-- **Closure under commutator-decomposition.** Each element of `T` is `⁅x, y⁆` for some
`x, y ∈ T`. Concretely: `a = ⁅b,e⁆`, `b = ⁅c,e⁆`, `c = ⁅a,d⁆`, `d = ⁅c,a⁆`, `e = ⁅d,b⁆`
(each equation checked by `decide`). This is precisely the self-reproducing property the
commutator gadget needs to keep firing. -/
theorem T_closed : ∀ t ∈ T, ∃ x ∈ T, ∃ y ∈ T, t = ⁅x, y⁆ := by
  intro t ht
  simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨b, by simp [T], e, by simp [T], by decide⟩
  · exact ⟨c, by simp [T], e, by simp [T], by decide⟩
  · exact ⟨a, by simp [T], d, by simp [T], by decide⟩
  · exact ⟨c, by simp [T], a, by simp [T], by decide⟩
  · exact ⟨d, by simp [T], b, by simp [T], by decide⟩

/-- Because `T` is closed under commutator-decomposition, it sits inside the gadget set at
**every** depth: an AND-tree of any nesting depth can be built keeping its witness in `T`. -/
theorem T_subset_gadgetSet (k : ℕ) : T ⊆ gadgetSet (Perm (Fin 5)) k := by
  induction k with
  | zero => intro t _; exact Set.mem_univ t
  | succ k ih =>
      intro t ht
      obtain ⟨x, hx, y, hy, rfl⟩ := T_closed t ht
      exact ⟨x, ih hx, y, ih hy, rfl⟩

/-- **The contrast, stated.** In `S₅` a nontrivial gadget witness survives at every depth:
non-solvability keeps Barrington's construction alive forever. (Contrast
`solvable_gadget_collapse`, where the witness dies at the derived length.) -/
theorem nonsolvable_gadget_persists (k : ℕ) :
    ∃ g ∈ gadgetSet (Perm (Fin 5)) k, g ≠ 1 := by
  refine ⟨a, T_subset_gadgetSet k (by simp [T]), ?_⟩
  decide

/-- Combining the obstruction (b) with persistence (c) reproves that `S₅` is not solvable,
through the gadget alone — independently of `Equiv.Perm.fin_5_not_solvable`. If it were
solvable the witness would collapse at some depth, contradicting persistence. -/
theorem perm5_not_solvable_via_gadget : ¬ IsSolvable (Perm (Fin 5)) := by
  intro h
  haveI := h
  obtain ⟨d, hcollapse⟩ := isSolvable_gadget_collapse (G := Perm (Fin 5))
  obtain ⟨g, hg, hg1⟩ := nonsolvable_gadget_persists d
  exact hg1 (hcollapse d le_rfl g hg)

end Perm5

/-! ### Tightness: the collapse bound is sharp at the derived length of `S₃`

`Equiv.Perm (Fin 3) = S₃` is solvable with derived length exactly `2`
(`derivedSeries S₃ 0 = ⊤`, `derivedSeries S₃ 1 = A₃`, `derivedSeries S₃ 2 = ⊥`, the
last because `A₃ ≅ ℤ/3` is abelian). The two results below pin the collapse threshold to
that number: a nontrivial witness still survives at depth `1`, but at depth `2` — the
derived length — every witness is forced to `1`. So the depth bound `d =` derived length
in `solvable_gadget_collapse` is exact, not merely sufficient. -/

namespace Perm3

open Equiv

/-- **Survival at depth 1.** A 3-cycle is an honest commutator of two transpositions
(`⁅(0 1), (1 2)⁆ = (0 2 1) ≠ 1`), so the depth-1 gadget over `S₃` already realizes a
nontrivial witness. This is the lower half of the tightness statement: the obstruction has
not yet bitten one step below the derived length. -/
theorem gadget_survives_depth_one_S3 :
    ∃ g ∈ gadgetSet (Perm (Fin 3)) 1, g ≠ 1 := by
  refine ⟨⁅Equiv.swap 0 1, Equiv.swap 1 2⁆,
    ⟨Equiv.swap 0 1, Set.mem_univ _, Equiv.swap 1 2, Set.mem_univ _, rfl⟩, ?_⟩
  decide

/-- Every depth-1 gadget witness over `S₃` is **even** (`sign = 1`), i.e. lands in `A₃`.
Proof is enumeration-free: a witness is a commutator `⁅a, b⁆`, and `sign` is a
homomorphism into the commutative group `ℤˣ`, so `sign ⁅a, b⁆ = ⁅sign a, sign b⁆ = 1`.
This is the element-level form of `commutator (Perm α) ≤ alternatingGroup α`. -/
theorem gadgetSet1_even :
    ∀ u ∈ gadgetSet (Perm (Fin 3)) 1, Equiv.Perm.sign u = 1 := by
  intro u hu
  rw [mem_gadgetSet_succ] at hu
  obtain ⟨a, -, b, -, rfl⟩ := hu
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **Even permutations of `Fin 3` commute.** `A₃ ≅ ℤ/3` is abelian, so any two `sign = 1`
elements have trivial commutator. Checked by `decide` over the `6²` sign-1 pairs of `S₃`
(a genuine, tractable finite check; the full `6⁴` double-commutator search is not, which is
why the collapse is routed through `sign` rather than brute force). -/
theorem even_commute :
    ∀ u v : Perm (Fin 3), Equiv.Perm.sign u = 1 → Equiv.Perm.sign v = 1 → ⁅u, v⁆ = 1 := by
  decide

/-- **Collapse at depth 2.** Every depth-2 gadget witness over `S₃` is `1`: a depth-2
witness is `⁅u, v⁆` with `u, v` depth-1 witnesses, hence both even (`gadgetSet1_even`),
hence commuting (`even_commute`), so their commutator is trivial. This is the upper half of
the tightness statement, and matches `solvable_gadget_collapse` at `d = 2 =` the derived
length of `S₃` (`derivedSeries S₃ 2 = ⁅A₃, A₃⁆ = ⊥`). -/
theorem gadget_collapses_depth_two_S3 :
    ∀ g ∈ gadgetSet (Perm (Fin 3)) 2, g = 1 := by
  intro g hg
  rw [mem_gadgetSet_succ] at hg
  obtain ⟨u, hu, v, hv, rfl⟩ := hg
  exact even_commute u v (gadgetSet1_even u hu) (gadgetSet1_even v hv)

/-- **The bound is exact at the derived length of `S₃` (= 2).** The witness survives at
depth `1` and dies at depth `2`: `solvable_gadget_collapse`'s depth bound `d =` derived
length is sharp, not just an upper bound. -/
theorem gadget_bound_sharp_S3 :
    (∃ g ∈ gadgetSet (Perm (Fin 3)) 1, g ≠ 1) ∧
      (∀ g ∈ gadgetSet (Perm (Fin 3)) 2, g = 1) :=
  ⟨gadget_survives_depth_one_S3, gadget_collapses_depth_two_S3⟩

end Perm3

end SolvableObstruction
