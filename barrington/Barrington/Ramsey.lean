/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Mathlib

/-!
# Finite graph Ramsey, `t` colours

Stage 4a of the Barrington–Straubing–Thérien nilpotent ladder (see
`BST_HANDOFF.md`): the class-2 pilot for stage 3a colours unordered pairs
`{i, j}` of program positions by a coefficient drawn from a finite set, and
needs to extract a large monochromatic subset. Mathlib (at the pin used by
this repo) has no finite graph Ramsey theorem — only `Combinatorics.Hindman`
and `Combinatorics.HalesJewett` live nearby, neither of which specializes to
this statement — so this file proves it from scratch.

This file is **self-contained pure combinatorics**: it does not import or
mention anything from the rest of `Barrington` (branching programs, groups,
etc.), and can be read/reused independently.

## Main results

* `Barrington.RamseyProp V K`: for a `Finset` `V` of vertices in a linear
  order and a colour-indexed family of target clique sizes `K : Fin t → ℕ`,
  every colouring `c` of ordered pairs `i < j` inside `V` by `Fin t` admits,
  for some colour `a`, a subset `s ⊆ V` with `K a ≤ s.card` monochromatic in
  colour `a`.
* `Barrington.ramsey_asymmetric`: `RamseyProp` holds for `V` of large enough
  cardinality (existence of the asymmetric multicolour Ramsey number),
  proved by strong induction on `∑ a, K a` (Paulson/Isabelle-style: peel off
  the least vertex, pigeonhole its outgoing colours, recurse).
* `Barrington.ramsey_pairs`: the headline symmetric-clique-size corollary,
  packaged over `Fin n`, in the exact form the class-2 nilpotent-group
  argument will consume.

## Proof shape

Following Paulson's Isabelle `Ramsey.thy`, we induct on the *Finset of
vertices* rather than re-indexing into `Fin (s.card)` at each recursive step:
`RamseyProp` is stated for an arbitrary `Finset V` inside one fixed ambient
linearly ordered type, so "recurse into a colour class" is literally
`RamseyProp (V.filter ...) K'` for a smaller `Finset` in the *same* type — no
order-isomorphism / reindexing machinery is needed anywhere.
-/

namespace Barrington

variable {V : Type*} [LinearOrder V]

/-- A finset `s` is monochromatic in colour `a` for the pair-colouring `c`,
restricted to pairs `i < j` (the colouring need not be symmetric; only the
lower-triangular part is used). -/
def MonoIn (c : V → V → ℕ) (s : Finset V) (a : ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → c i j = a

theorem monoIn_empty (c : V → V → ℕ) (a : ℕ) : MonoIn c ∅ a := by
  intro i hi; simp at hi

/-- The Ramsey property for a finite vertex set `V ⊆` the ambient linear
order, `t` colours, and target clique sizes `K : Fin t → ℕ`: every
lower-triangular `Fin t`-colouring of pairs inside `V` has a monochromatic
subset of the target size in some colour. -/
def RamseyProp (t : ℕ) (Vs : Finset V) (K : Fin t → ℕ) : Prop :=
  ∀ c : V → V → Fin t, ∃ a : Fin t, ∃ s : Finset V, s ⊆ Vs ∧ K a ≤ s.card ∧
    MonoIn (fun i j => (c i j : ℕ)) s (a : ℕ)

/-- The asymmetric multicolour Ramsey theorem, proved by strong induction on
`∑ a, K a`: for every family of target clique sizes `K : Fin t → ℕ` there is
a threshold cardinality `N` such that `RamseyProp` holds for any vertex set
of at least that size. -/
theorem ramsey_asymmetric (t : ℕ) :
    ∀ K : Fin t → ℕ, ∃ N : ℕ, ∀ Vs : Finset V, N ≤ Vs.card → RamseyProp t Vs K := by
  -- Strong induction on the total budget `∑ a, K a`.
  suffices H : ∀ m : ℕ, ∀ K : Fin t → ℕ, (∑ a, K a) = m →
      ∃ N : ℕ, ∀ Vs : Finset V, N ≤ Vs.card → RamseyProp t Vs K by
    intro K; exact H (∑ a, K a) K rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro K hK
    by_cases hzero : ∃ a, K a = 0
    · -- Trivial: colour `a` with an empty clique works for any `Vs`.
      obtain ⟨a, ha⟩ := hzero
      exact ⟨0, fun Vs _ c => ⟨a, ∅, Finset.empty_subset _, by omega, monoIn_empty _ _⟩⟩
    by_cases ht0 : t = 0
    · -- No colours: `c : V → V → Fin 0` cannot exist on a nonempty `Vs`.
      subst ht0
      refine ⟨1, fun Vs hVs c => ?_⟩
      have hne : Vs.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, _⟩ := hne
      exact (c v v).elim0
    -- Every `K a ≥ 1` and `t ≥ 1`.
    push Not at hzero
    have hKpos : ∀ a, 1 ≤ K a := fun a => Nat.one_le_iff_ne_zero.mpr (hzero a)
    have ht : 0 < t := Nat.pos_of_ne_zero ht0
    haveI : NeZero t := ⟨ht0⟩
    -- For each colour `a`, decrement `K a` by one and invoke the IH.
    set K' : Fin t → Fin t → ℕ := fun a => Function.update K a (K a - 1) with hK'def
    have hsum' : ∀ a : Fin t, (∑ b, K' a b) < m := by
      intro a
      have hmem : a ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ a
      have hupd : ∑ b, K' a b = (K a - 1) + ∑ b ∈ Finset.univ \ {a}, K b := by
        simpa [hK'def] using Finset.sum_update_of_mem hmem (f := K) (b := K a - 1)
      have hsplit : ∑ b, K b = K a + ∑ b ∈ Finset.univ \ {a}, K b := by
        have h := (Finset.add_sum_erase Finset.univ K hmem).symm
        rwa [Finset.erase_eq] at h
      rw [hupd]
      have := hKpos a
      omega
    choose Nfun hNfun using fun a => ih (∑ b, K' a b) (hsum' a) (K' a) rfl
    -- `N := 1 + ∑ a, Nfun a` works: peel off the least vertex.
    refine ⟨1 + ∑ a, Nfun a, fun Vs hVs c => ?_⟩
    have hVsne : Vs.Nonempty := by
      rw [← Finset.card_pos]; omega
    -- pick the least vertex `v` of `Vs`.
    obtain ⟨v, hvVs, hvmin⟩ := Vs.exists_min_image id hVsne
    set W : Finset V := Vs.erase v with hWdef
    have hWcard : Vs.card = W.card + 1 := by
      rw [hWdef, Finset.card_erase_of_mem hvVs]
      have : 1 ≤ Vs.card := Finset.card_pos.mpr hVsne
      omega
    have hWcard' : ∑ a, Nfun a ≤ W.card := by omega
    have hvlt : ∀ w ∈ W, v < w := by
      intro w hw
      simp only [hWdef, Finset.mem_erase] at hw
      exact lt_of_le_of_ne (hvmin w hw.2) (Ne.symm hw.1)
    -- Partition `W` by colour of `c v ·`.
    set fib : Fin t → Finset V := fun a => W.filter (fun w => c v w = a) with hfibdef
    have hunion : W = Finset.univ.biUnion fib := by
      ext w
      simp only [hfibdef, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hw; exact ⟨c v w, hw, rfl⟩
      · rintro ⟨a, hw, -⟩; exact hw
    have hdisjoint : ∀ a ∈ (Finset.univ : Finset (Fin t)), ∀ b ∈ (Finset.univ : Finset (Fin t)),
        a ≠ b → Disjoint (fib a) (fib b) := by
      intro a _ b _ hab
      rw [Finset.disjoint_filter]
      intro w _ ha hb
      exact hab (ha ▸ hb ▸ rfl)
    have hsumcard : ∑ a, (fib a).card = W.card := by
      rw [hunion, Finset.card_biUnion (fun a _ b _ hab => hdisjoint a (Finset.mem_univ a) b
        (Finset.mem_univ b) hab)]
    -- Pigeonhole: some colour class `a₀` has `Nfun a₀ ≤ (fib a₀).card`.
    have hpigeon : ∃ a₀ : Fin t, Nfun a₀ ≤ (fib a₀).card := by
      by_contra hcon
      push Not at hcon
      have : ∑ a, (fib a).card < ∑ a, Nfun a :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hcon a)
      omega
    obtain ⟨a₀, ha₀⟩ := hpigeon
    -- Apply the IH inside `fib a₀`.
    have hfib_sub : fib a₀ ⊆ W := Finset.filter_subset _ _
    obtain ⟨b, s, hsSub, hKb, hmono⟩ := hNfun a₀ (fib a₀) ha₀ c
    by_cases hba : b = a₀
    · -- mono in colour `a₀`, size `K' a₀ a₀ = K a₀ - 1`: adjoin `v`.
      subst hba
      refine ⟨b, insert v s, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hvVs
        · exact Finset.mem_of_mem_erase (hWdef ▸ hfib_sub (hsSub hx) : x ∈ Vs.erase v)
      · have hvnotin : v ∉ s := by
          intro hv
          have hmem := hsSub hv
          simp only [hfibdef, Finset.mem_filter, hWdef, Finset.mem_erase] at hmem
          exact hmem.1.1 rfl
        rw [Finset.card_insert_of_notMem hvnotin]
        have hupd : K' b b = K b - 1 := by simp [hK'def]
        rw [hupd] at hKb
        have := hKpos b
        omega
      · intro i hi j hj hij
        rw [Finset.mem_insert] at hi hj
        rcases hi with rfl | hi
        · rcases hj with rfl | hj
          · exact absurd hij (lt_irrefl _)
          · have hjfib : j ∈ fib b := hsSub hj
            simp only [hfibdef, Finset.mem_filter] at hjfib
            exact congrArg Fin.val hjfib.2
        · rcases hj with rfl | hj
          · have hvi := hvlt i (hfib_sub (hsSub hi))
            exact absurd hij (not_lt.mpr (le_of_lt hvi))
          · exact hmono i hi j hj hij
    · -- mono in colour `b ≠ a₀`, size `K' a₀ b = K b`: done directly.
      refine ⟨b, s, ?_, ?_, hmono⟩
      · intro x hx
        exact Finset.mem_of_mem_erase (hWdef ▸ hfib_sub (hsSub hx) : x ∈ Vs.erase v)
      · have hupd : K' a₀ b = K b := by simp [hK'def, hba]
        rwa [hupd] at hKb

/-- Finite graph Ramsey, `t` colours, symmetric clique size `k`, packaged
over `Fin n`: for every clique size `k` and colour count `t` there is `N`
such that every colouring of the pairs of any `n ≥ N` vertices with `t`
colours admits a subset of size `≥ k` monochromatic on its `i < j` pairs. -/
theorem ramsey_pairs (t k : ℕ) :
    ∃ N, ∀ n, N ≤ n → ∀ c : Fin n → Fin n → Fin t,
      ∃ s : Finset (Fin n), k ≤ s.card ∧ ∃ a : Fin t,
        ∀ i ∈ s, ∀ j ∈ s, i < j → c i j = a := by
  rcases Nat.eq_zero_or_pos t with ht0 | ht0
  · -- No colours: any `n ≥ 1` forces a contradiction from `c 0 0 : Fin 0`.
    subst ht0
    refine ⟨1, fun n hn c => ?_⟩
    have hn0 : (0 : ℕ) < n := by omega
    exact (c ⟨0, hn0⟩ ⟨0, hn0⟩).elim0
  · haveI : NeZero t := ⟨ht0.ne'⟩
    obtain ⟨N, hN⟩ := ramsey_asymmetric (V := ℕ) t (fun _ => k)
    refine ⟨N, fun n hn c => ?_⟩
    classical
    set Vs : Finset ℕ := Finset.range n with hVsdef
    have hcard : Vs.card = n := by rw [hVsdef]; simp
    have hNVs : N ≤ Vs.card := by rw [hcard]; exact hn
    -- Colouring on `ℕ` restricted to `Vs`, pulled back from `c` on `Fin n`.
    set c' : ℕ → ℕ → Fin t := fun x y =>
      if hx : x < n then if hy : y < n then c ⟨x, hx⟩ ⟨y, hy⟩ else Classical.arbitrary (Fin t)
      else Classical.arbitrary (Fin t) with hc'def
    obtain ⟨a, s, hsSub, hKa, hmono⟩ := hN Vs hNVs c'
    have hsrange : ∀ x ∈ s, x < n := by
      intro x hx; have hx' := hsSub hx; rw [hVsdef] at hx'; exact Finset.mem_range.mp hx'
    set s' : Finset (Fin n) := s.attachFin hsrange with hs'def
    refine ⟨s', ?_, a, ?_⟩
    · rw [hs'def, Finset.card_attachFin]; exact hKa
    · intro i hi j hj hij
      simp only [hs'def, Finset.mem_attachFin] at hi hj
      have hci : (fun x y => (c' x y : ℕ)) i.1 j.1 = (a : ℕ) := hmono i.1 hi j.1 hj hij
      simp only [hc'def, dif_pos i.2, dif_pos j.2] at hci
      have : c ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ = a := Fin.val_injective hci
      simpa using this

end Barrington
