/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.Solvable
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# The second rung of Barrington–Thérien: class-2 groups compute AND₂ but not AND_n (n ≥ 3)

`Abelian.lean` is the first rung: abelian programs (commuting instruction
values) cannot compute AND at all. This file is the second rung, stage 3a of
`BST_HANDOFF.md`: programs over a group `G` of **nilpotency class ≤ 2**
(`∀ a b : G, ⁅a, b⁆ ∈ center G`) cannot compute the `n`-ary AND for `n ≥ 3`,
of any length, and this bound is sharp — the quaternion group `Q₈` computes
AND₂.

## The class-2 collection normal form

Every instruction contributes `ins.ifFalse * (if x v then t else 1)` where
`t = ins.ifFalse⁻¹ * ins.ifTrue` and `v = ins.var`. Since `hG` makes *every*
commutator of `G` central (not just those of instruction values, in contrast
to `Abelian.lean`'s `CommValues`), any two elements can be swapped past each
other at the cost of a *central* correction: `a * b = b * a * ⁅a, b⁆`.
Collecting a program's instructions by variable, by induction on the
instruction list, produces the normal form

  `P.eval x = B * Hprod h x * Eprod e x`

(`exists_normalForm`) where `B : G` is a constant, `h : Fin n → G` collects
each variable's solo contribution, and `e : Fin n → Fin n → G` is *central-
valued* and collects pairwise cross terms. The insertion step (an
instruction on variable `v0`, contributing `t`, folding into the state built
from the *rest* of the program) is handled entirely by **structural
recursion on `Fin n` via `List.ofFn_succ`** (peeling the first coordinate) —
no `List.take`/`List.drop`/`List.set` surgery is needed. The key building
block, `Hprod_insert`, gives an *exact* formula (not just an existence
statement) for how updating one coordinate of `h` shifts a product, with the
correction itself expressed as another `Hprod`; this is exactly the shape
needed to update `e`'s new row. A byproduct central correction from swapping
the new instruction's contribution past the accumulated constant `B` is
absorbed back into `h` (`Hprod_update_central`, using that swapping something
*central* past anything is defect-free).

## No Ramsey needed

Because `gComputes` fixes the program's value at *every* input exactly (not
just a majority/threshold, as in the membership model of Barrington–
Straubing–Thérien's original theorem), evaluating the normal form directly at
the all-false, each single-true, each pairwise-true, and the all-true inputs
completely pins down `B`, `h`, and `e` — no pigeonhole or Ramsey coloring
argument is required, in contrast to the general BST induction
(`gComputes_and_eq_one_of_class_two`).

## Sharpness

`Q₈` (`QuaternionGroup 2`, class exactly 2) computes AND₂ via the commutator
of `i` and `j`: `q8And_gComputes`. Combined with
`gComputes_and_eq_one_of_class_two`, class 2 buys *exactly* AND₂.
-/

namespace Barrington

open Subgroup
open scoped commutatorElement

section NormalForm

variable {n : ℕ} {G : Type*} [Group G]

/-- The basic class-2 swap identity: any two elements of a class-≤-2 group
commute up to a central correction. -/
theorem swap_eq (hG : ∀ a b : G, ⁅a, b⁆ ∈ center G) (a b : G) :
    a * b = b * a * ⁅a, b⁆ := by
  have h1 : a * b = ⁅a, b⁆ * (b * a) := by rw [commutatorElement_def]; group
  have h2 := (mem_center_iff.mp (hG a b)) (b * a)
  rw [h1, ← h2]

/-- The "solo" (single-variable) contribution of a program in normal form:
the product, over variables in canonical order, of `h v` when `x v` is true
and `1` otherwise. -/
def Hprod (h : Fin n → G) (x : Fin n → Bool) : G :=
  (List.ofFn (fun v => if x v then h v else 1)).prod

/-- The pairwise cross-term contribution: a nested `Hprod`, i.e. the product
over ordered pairs `(v, w)` in canonical row-major order of `e v w` when both
`x v` and `x w` are true and `1` otherwise. -/
def Eprod (e : Fin n → Fin n → G) (x : Fin n → Bool) : G :=
  Hprod (fun v => Hprod (e v) x) x

@[simp] theorem Hprod_one (x : Fin n → Bool) : Hprod (n := n) (G := G) (fun _ => 1) x = 1 := by
  simp [Hprod]

theorem Hprod_false (h : Fin n → G) : Hprod h (fun _ => false) = 1 := by simp [Hprod]

theorem Eprod_false (e : Fin n → Fin n → G) : Eprod e (fun _ => false) = 1 := by
  simp [Eprod, Hprod_false]

/-- Peel the first coordinate off an `Hprod`. -/
theorem Hprod_succ {m : ℕ} (h : Fin (m + 1) → G) (x : Fin (m + 1) → Bool) :
    Hprod h x = (if x 0 then h 0 else 1) * Hprod (fun i : Fin m => h i.succ)
      (fun i : Fin m => x i.succ) := by
  unfold Hprod
  rw [show (fun v : Fin (m + 1) => if x v then h v else 1)
      = (fun v : Fin (m + 1) => if x v then h v else 1) from rfl]
  rw [List.ofFn_succ]
  simp

/-- Updating one coordinate of the all-ones function. -/
theorem Hprod_update_const :
    ∀ {m : ℕ} (v0 : Fin m) (y : G) (x : Fin m → Bool),
      Hprod (Function.update (fun _ : Fin m => (1 : G)) v0 y) x = if x v0 then y else 1
  | m + 1, v0, y, x => by
      refine Fin.cases ?_ ?_ v0
      · rw [Hprod_succ]
        have h1 : (Function.update (fun _ : Fin (m+1) => (1:G)) 0 y) 0 = y := by simp
        have h2 : (fun i : Fin m => (Function.update (fun _ : Fin (m+1) => (1:G)) 0 y) i.succ)
            = (fun _ : Fin m => (1:G)) := by
          funext i; simp
        rw [h1, h2]
        simp
      · intro i
        rw [Hprod_succ]
        have h1 : (Function.update (fun _ : Fin (m+1) => (1:G)) i.succ y) 0 = 1 := by
          rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        have h2 : (fun j : Fin m => (Function.update (fun _ : Fin (m+1) => (1:G)) i.succ y) j.succ)
            = Function.update (fun _ : Fin m => (1:G)) i y := by
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp
          · simp [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_injective m |>.ne hj)]
        rw [h1, h2, Hprod_update_const i y (fun j : Fin m => x j.succ)]
        simp

/-- `Hprod` at the indicator of a single variable is that variable's value. -/
theorem Hprod_single :
    ∀ {m : ℕ} (h : Fin m → G) (v : Fin m), Hprod h (fun j => decide (j = v)) = h v
  | m + 1, h, v => by
      refine Fin.cases ?_ ?_ v
      · rw [Hprod_succ]
        have h1 : (fun i : Fin m => (decide (i.succ = (0 : Fin (m+1))) : Bool))
            = fun _ => false := by
          funext i; simp
        simp only [decide_true, if_true]
        rw [h1, Hprod_false]
        simp
      · intro i
        rw [Hprod_succ]
        have h0 : (decide ((0 : Fin (m+1)) = i.succ) : Bool) = false := by
          simp [Fin.succ_ne_zero i |>.symm]
        have h1 : (fun j : Fin m => (decide (j.succ = i.succ) : Bool))
            = fun j => decide (j = i) := by
          funext j; simp [Fin.succ_inj]
        rw [h0, h1]
        simp [Hprod_single (fun j : Fin m => h j.succ) i]

/-- Multiplying two `Fin m`-indexed functions pointwise, where the second is
central-valued, splits the `List.ofFn` product. -/
theorem ofFn_prod_mul_of_center :
    ∀ {m : ℕ} (f g : Fin m → G), (∀ i, g i ∈ center G) →
      (List.ofFn (fun i => f i * g i)).prod = (List.ofFn f).prod * (List.ofFn g).prod
  | 0, _, _, _ => by simp
  | m + 1, f, g, hg => by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        List.prod_cons, ofFn_prod_mul_of_center (fun i => f i.succ) (fun i => g i.succ)
          (fun i => hg i.succ)]
      have hcomm := (mem_center_iff.mp (hg 0)) ((List.ofFn (fun i : Fin m => f i.succ)).prod)
      calc f 0 * g 0 * ((List.ofFn (fun i : Fin m => f i.succ)).prod
              * (List.ofFn (fun i : Fin m => g i.succ)).prod)
          = f 0 * (g 0 * (List.ofFn (fun i : Fin m => f i.succ)).prod)
              * (List.ofFn (fun i : Fin m => g i.succ)).prod := by group
        _ = f 0 * ((List.ofFn (fun i : Fin m => f i.succ)).prod * g 0)
              * (List.ofFn (fun i : Fin m => g i.succ)).prod := by rw [hcomm]
        _ = f 0 * (List.ofFn (fun i : Fin m => f i.succ)).prod
              * (g 0 * (List.ofFn (fun i : Fin m => g i.succ)).prod) := by group

/-- `Hprod` version of `ofFn_prod_mul_of_center`, with the `if x v then _ else
1` gating carried along. -/
theorem Hprod_mul_of_center (f g : Fin n → G) (hg : ∀ i, g i ∈ center G) (x : Fin n → Bool) :
    Hprod (fun v => f v * g v) x = Hprod f x * Hprod g x := by
  have hgate : ∀ i, (if x i then g i else (1:G)) ∈ center G := by
    intro i; split
    · exact hg i
    · exact one_mem _
  have key := ofFn_prod_mul_of_center (fun v => if x v then f v else 1)
    (fun v => if x v then g v else 1) hgate
  have hpt : (fun v => if x v then f v * g v else (1:G))
      = (fun v => (if x v then f v else 1) * (if x v then g v else 1)) := by
    funext v; split <;> simp
  change (List.ofFn (fun v => if x v then f v * g v else (1:G))).prod = _
  rw [hpt]; exact key

/-- Multiplying one coordinate of `f` by a central constant shifts `Hprod` by
that constant (gated on whether the variable is true). No swap defect
arises because central elements commute past everything for free. -/
theorem Hprod_update_central (f : Fin n → G) (v0 : Fin n) (c : G) (hc : c ∈ center G)
    (x : Fin n → Bool) :
    Hprod (Function.update f v0 (f v0 * c)) x = Hprod f x * (if x v0 then c else 1) := by
  have hpt : Function.update f v0 (f v0 * c)
      = fun v => f v * (Function.update (fun _ => (1:G)) v0 c) v := by
    funext v
    rcases eq_or_ne v v0 with rfl | hv
    · simp
    · simp [Function.update_of_ne hv]
  rw [hpt, Hprod_mul_of_center f _ (fun i => by
      rcases eq_or_ne i v0 with rfl | hi
      · simpa using hc
      · simp [Function.update_of_ne hi])]
  congr 1
  have := Hprod_update_const v0 c x
  simpa [Hprod] using this

/-- Moving a central element past a product: `a * c * b = a * b * c`. -/
theorem center_comm_move (a b c : G) (hc : c ∈ center G) : a * c * b = a * b * c := by
  have := (mem_center_iff.mp hc) b
  calc a * c * b = a * (c * b) := by rw [mul_assoc]
    _ = a * (b * c) := by rw [this]
    _ = a * b * c := by rw [mul_assoc]

/-- **Exact insertion formula.** Updating `h` at `v0` by left-multiplying in
`t` shifts `Hprod h x` by `(if x v0 then t else 1)` on the left, at the cost
of an exact correction which is *itself* an `Hprod`, built from the
commutators of the coordinates of `h` strictly below `v0` with `t`. This is
the key structural lemma: no `List.take`/`List.drop` splitting is needed,
only recursion via `Hprod_succ`. -/
theorem Hprod_insert (hG : ∀ a b : G, ⁅a, b⁆ ∈ center G) :
    ∀ {m : ℕ} (h : Fin m → G) (v0 : Fin m) (t : G) (x : Fin m → Bool),
      Hprod (Function.update h v0 (t * h v0)) x
        = (if x v0 then t else 1) * Hprod h x *
          (if x v0 then Hprod (fun w => if w.val < v0.val then ⁅h w, t⁆ else 1) x else 1)
  | m + 1, h, v0, t, x => by
      refine Fin.cases ?_ ?_ v0
      · -- v0 = 0
        rw [Hprod_succ]
        have h1 : (Function.update h (0 : Fin (m+1)) (t * h 0)) 0 = t * h 0 := by simp
        have h2 : (fun i : Fin m => (Function.update h (0 : Fin (m+1)) (t * h 0)) i.succ)
            = fun i : Fin m => h i.succ := by
          funext i; simp
        rw [h1, h2]
        have hz : (fun w : Fin (m+1) => if w.val < (0 : Fin (m+1)).val then (⁅h w, t⁆ : G) else 1)
            = fun _ => (1:G) := by
          funext w; simp
        rw [hz, Hprod_one]
        rw [Hprod_succ h x]
        rcases hx0 : x 0 with _ | _ <;> simp [mul_assoc]
      · -- v0 = i.succ
        intro i
        rw [Hprod_succ, Hprod_succ h x]
        have h1 : (Function.update h i.succ (t * h i.succ)) 0 = h 0 := by
          rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        have h2 : (fun j : Fin m => (Function.update h i.succ (t * h i.succ)) j.succ)
            = Function.update (fun j : Fin m => h j.succ) i (t * h i.succ) := by
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp
          · simp [Function.update_of_ne hj,
              Function.update_of_ne (Fin.succ_injective m |>.ne hj)]
        rw [h1, h2]
        have hihyp := Hprod_insert hG (fun j : Fin m => h j.succ) i t (fun j : Fin m => x j.succ)
        rw [hihyp]
        set p : G := (if x 0 then h 0 else 1) with hp
        set q : G := (if x i.succ then t else 1) with hq
        set R : G := Hprod (fun j : Fin m => h j.succ) (fun j : Fin m => x j.succ) with hR
        set ic : G := Hprod (fun j : Fin m => if j.val < i.val then ⁅h j.succ, t⁆ else 1)
              (fun j : Fin m => x j.succ) with hic
        have hcorrect : (fun w : Fin (m+1) => if w.val < i.succ.val then (⁅h w, t⁆ : G) else 1)
            = Fin.cons (if (0:Fin (m+1)).val < i.succ.val then ⁅h 0, t⁆ else (1:G))
                (fun j : Fin m => if j.val < i.val then ⁅h j.succ, t⁆ else 1) := by
          funext w
          refine Fin.cases ?_ ?_ w
          · simp
          · intro j
            simp only [Fin.val_succ, Fin.cons_succ, Nat.succ_lt_succ_iff]
        have hz0 : (if (0:Fin (m+1)).val < i.succ.val then (⁅h 0, t⁆:G) else 1) = ⁅h 0, t⁆ := by
          simp
        -- unpack the correction term via `Hprod_update_central`
        have hupdate : Function.update
                ((Fin.cons (1:G) (fun j : Fin m => if j.val < i.val then ⁅h j.succ, t⁆ else 1)
                  : Fin (m+1) → G))
                0 (if (0:Fin (m+1)).val < i.succ.val then ⁅h 0, t⁆ else 1)
              = Fin.cons (if (0:Fin (m+1)).val < i.succ.val then (⁅h 0, t⁆:G) else 1)
                (fun j : Fin m => if j.val < i.val then ⁅h j.succ, t⁆ else 1) := by
          funext w
          refine Fin.cases ?_ ?_ w
          · simp
          · intro j; simp
        have hcorrterm :
            Hprod (fun w : Fin (m+1) => if w.val < i.succ.val then (⁅h w, t⁆:G) else 1) x
              = (if x 0 then ⁅h 0, t⁆ else 1) * ic := by
          rw [hcorrect, ← hupdate, hz0]
          have key := Hprod_update_central
              ((Fin.cons (1:G) (fun j : Fin m => if j.val < i.val then ⁅h j.succ, t⁆ else 1)
                : Fin (m+1) → G)) 0
              ⁅h 0, t⁆
              (hG (h 0) t) x
          simp only [Fin.cons_zero, one_mul] at key
          have hHcons : Hprod
              ((Fin.cons (1:G) (fun j : Fin m => if j.val < i.val then ⁅h j.succ, t⁆ else 1)
                : Fin (m+1) → G)) x = ic := by
            rw [Hprod_succ]; simp [hic]
          have hcen2 : (if x 0 then (⁅h 0, t⁆:G) else 1) ∈ center G := by
            split
            · exact hG (h 0) t
            · exact one_mem _
          rw [key, hHcons, (mem_center_iff.mp hcen2) ic]
        rw [← mul_assoc, ← mul_assoc]
        rcases hxi : x i.succ with _ | _
        · simp [hxi, hq]
        · rw [hcorrterm]
          simp only [if_true]
          have hpq_center : ⁅p, q⁆ ∈ center G := hG p q
          have hpcomm : (if x 0 then (⁅h 0, t⁆:G) else 1) = ⁅p, q⁆ := by
            rw [hp, hq, hxi]
            rcases hx0 : x 0 with _ | _ <;> simp
          rw [hpcomm]
          have hswap := swap_eq hG p q
          calc p * q * R * ic = q * p * ⁅p,q⁆ * R * ic := by rw [hswap]
            _ = q * p * (⁅p,q⁆ * R) * ic := by rw [mul_assoc (q * p) ⁅p,q⁆ R]
            _ = q * p * (R * ⁅p,q⁆) * ic := by rw [(mem_center_iff.mp hpq_center) R]
            _ = q * (p * R) * (⁅p,q⁆ * ic) := by
                rw [mul_assoc q p (R * ⁅p,q⁆), ← mul_assoc p R ⁅p,q⁆, ← mul_assoc q (p * R) ⁅p,q⁆,
                  mul_assoc (q * (p * R)) ⁅p,q⁆ ic]

/-- **Exact two-active-position formula.** `Hprod` at the indicator of two
variables `p < q` (in canonical order) is simply `h p * h q`, in that order —
a purely structural fact (no `hG` needed): `Hprod` is by definition a product
in canonical index order, so peeling off the front twice reads off exactly
the two active factors in order. -/
theorem Hprod_pair_lt :
    ∀ {m : ℕ} (h : Fin m → G) (p q : Fin m), p.val < q.val →
      Hprod h (fun j => decide (j = p) || decide (j = q)) = h p * h q
  | m + 1, h, p, q, hlt => by
      revert hlt
      refine Fin.cases ?_ ?_ q
      · intro hlt; simp at hlt
      · intro j
        revert p
        refine Fin.cases ?_ ?_
        · intro hlt
          rw [Hprod_succ]
          have h1 : (fun k : Fin m => (decide (k.succ = (0:Fin (m+1))) : Bool)
                || decide (k.succ = j.succ)) = fun k => decide (k = j) := by
            funext k; simp [Fin.succ_inj]
          simp only [decide_true, Bool.true_or, if_true]
          rw [h1, Hprod_single]
        · intro i hlt
          rw [Hprod_succ]
          have h0 : ((decide ((0:Fin (m+1)) = i.succ) : Bool)
              || decide ((0:Fin (m+1)) = j.succ)) = false := by
            simp [(Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
          have h1 : (fun k : Fin m => (decide (k.succ = i.succ) : Bool)
                || decide (k.succ = j.succ)) = fun k => decide (k = i) || decide (k = j) := by
            funext k; simp [Fin.succ_inj]
          rw [h0, h1]
          have hij : i.val < j.val := by
            simpa using hlt
          simp [Hprod_pair_lt (fun k : Fin m => h k.succ) i j hij]

/-- Two-active-position `Hprod`, for an unordered pair. -/
theorem Hprod_pair (h : Fin n → G) (p q : Fin n) (hpq : p ≠ q) :
    Hprod h (fun j => decide (j = p) || decide (j = q))
      = if p.val < q.val then h p * h q else h q * h p := by
  split
  · exact Hprod_pair_lt h p q ‹_›
  · rename_i hnlt
    have hlt : q.val < p.val := by
      rcases lt_or_gt_of_ne (fun he => hpq (Fin.ext he)) with h1 | h1
      · exact absurd h1 hnlt
      · exact h1
    have := Hprod_pair_lt h q p hlt
    rwa [show (fun j => decide (j = q) || decide (j = p))
        = (fun j => decide (j = p) || decide (j = q)) from by
      funext j; exact Bool.or_comm _ _] at this

/-- A product of central elements is central. -/
theorem Hprod_central :
    ∀ {m : ℕ} (f : Fin m → G), (∀ i, f i ∈ center G) → ∀ x : Fin m → Bool, Hprod f x ∈ center G
  | 0, _, _, x => by simp [Hprod]
  | m + 1, f, hf, x => by
      rw [Hprod_succ]
      refine Subgroup.mul_mem _ ?_
          (Hprod_central (fun i => f i.succ) (fun i => hf i.succ) (fun i => x i.succ))
      split
      · exact hf 0
      · exact one_mem _

/-- `Hprod` distributes over pointwise inverses, for central-valued functions. -/
theorem Hprod_inv (f : Fin n → G) (hf : ∀ i, f i ∈ center G) (x : Fin n → Bool) :
    Hprod (fun v => (f v)⁻¹) x = (Hprod f x)⁻¹ := by
  have key := Hprod_mul_of_center f (fun v => (f v)⁻¹) (fun i => (center G).inv_mem (hf i)) x
  have h1 : Hprod (fun v => f v * (f v)⁻¹) x = 1 := by simp
  rw [h1] at key
  exact eq_inv_of_mul_eq_one_right key.symm

theorem MInstr.eval_eq_ifFalse_mul (ins : MInstr G n) (x : Fin n → Bool) :
    ins.eval x = ins.ifFalse * (if x ins.var then ins.ifFalse⁻¹ * ins.ifTrue else 1) := by
  unfold MInstr.eval
  rcases hxv : x ins.var with _ | _ <;> simp

/-- **The class-2 collection normal form.** Every program over a class-≤-2
group factors, at *every* input `x`, as `B * Hprod h x * Eprod e x`, where
`B` is a constant, `h` collects each variable's solo contribution, and `e`
(central-valued) collects pairwise cross terms. Proved by induction on the
instruction list, folding each new instruction's contribution into `h` at
its own coordinate (`Hprod_insert`) and the resulting correction into a new
row of `e`. -/
theorem exists_normalForm (hG : ∀ a b : G, ⁅a, b⁆ ∈ center G) :
    ∀ (P : MProgram G n), ∃ (B : G) (h : Fin n → G) (e : Fin n → Fin n → G),
      (∀ v w, e v w ∈ center G) ∧ (∀ v, e v v = 1) ∧
        ∀ x : Fin n → Bool, P.eval x = B * Hprod h x * Eprod e x
  | [] => ⟨1, fun _ => 1, fun _ _ => 1, fun _ _ => one_mem _, fun _ => rfl,
      fun x => by simp [Hprod, Eprod]⟩
  | ins :: P => by
      obtain ⟨B', h', e', hcen', hdiag', heval'⟩ := exists_normalForm hG P
      set v0 := ins.var with hv0
      set t := ins.ifFalse⁻¹ * ins.ifTrue with ht
      refine ⟨ins.ifFalse * B', Function.update h' v0 (t * h' v0 * ⁅t, B'⁆),
        fun p q => if p = v0 ∧ q.val < v0.val then e' p q * ⁅t, h' q⁆ else e' p q, ?_, ?_, ?_⟩
      · intro p q
        dsimp only
        split_ifs with hcond
        · exact Subgroup.mul_mem _ (hcen' p q) (hG t (h' q))
        · exact hcen' p q
      · intro v
        dsimp only
        rw [if_neg (fun h => absurd h.2 (h.1 ▸ lt_irrefl v.val))]
        exact hdiag' v
      · intro x
        set s : G := if x v0 then t else 1 with hs
        have hins : ins.eval x = ins.ifFalse * s := ins.eval_eq_ifFalse_mul x
        rw [MProgram.eval_cons, hins, heval' x]
        suffices hsuff : s * B' * Hprod h' x * Eprod e' x
            = B' * Hprod (Function.update h' v0 (t * h' v0 * ⁅t, B'⁆)) x *
              Eprod (fun p q => if p = v0 ∧ q.val < v0.val then e' p q * ⁅t, h' q⁆ else e' p q) x by
          calc ins.ifFalse * s * (B' * Hprod h' x * Eprod e' x)
              = ins.ifFalse * (s * B' * Hprod h' x * Eprod e' x) := by group
            _ = ins.ifFalse * (B' * Hprod
                  (Function.update h' v0 (t * h' v0 * ⁅t, B'⁆)) x *
                  Eprod (fun p q =>
                    if p = v0 ∧ q.val < v0.val then e' p q * ⁅t, h' q⁆ else e' p q) x) := by
                rw [hsuff]
            _ = ins.ifFalse * B' * Hprod (Function.update h' v0 (t * h' v0 * ⁅t, B'⁆)) x *
                  Eprod (fun p q =>
                    if p = v0 ∧ q.val < v0.val then e' p q * ⁅t, h' q⁆ else e' p q) x := by
                group
        -- swap `s` past `B'`
        have hswap1 := swap_eq hG s B'
        have hc1_central : ⁅s, B'⁆ ∈ center G := hG s B'
        -- the exact insertion formula for `h`
        have hins2 := Hprod_insert hG h' v0 t x
        set corr : G := if x v0 then
            Hprod (fun w => if w.val < v0.val then ⁅h' w, t⁆ else 1) x else 1 with hcorr
        have hcorr_central : corr ∈ center G := by
          rw [hcorr]; split_ifs
          · exact Hprod_central _ (fun w => by split_ifs; exacts [hG (h' w) t, one_mem _]) x
          · exact one_mem _
        -- fold ⁅t, B'⁆ into `h` at `v0`
        set H1 : Fin n → G := Function.update h' v0 (t * h' v0) with hH1
        have hH1v0 : H1 v0 = t * h' v0 := by simp [hH1]
        have hnewH : Function.update h' v0 (t * h' v0 * ⁅t, B'⁆)
            = Function.update H1 v0 (H1 v0 * ⁅t, B'⁆) := by
          rw [hH1v0, hH1]; simp
        have hkey2 := Hprod_update_central H1 v0 ⁅t, B'⁆ (hG t B') x
        rw [hnewH, hkey2, hins2]
        set c1 : G := if x v0 then ⁅t, B'⁆ else 1 with hc1
        have hc1_eq : ⁅s, B'⁆ = c1 := by rw [hs, hc1]; split_ifs <;> simp
        have hc1_central2 : c1 ∈ center G := by
          rw [hc1]; split_ifs
          · exact hG t B'
          · exact one_mem _
        -- row update for `Eprod`
        have hEprod : Eprod (fun p q =>
            if p = v0 ∧ q.val < v0.val then e' p q * ⁅t, h' q⁆ else e' p q) x
              = Eprod e' x * corr⁻¹ := by
          have hcorrinv : corr⁻¹ = if x v0 then
              Hprod (fun w => if w.val < v0.val then ⁅t, h' w⁆ else 1) x else 1 := by
            rw [hcorr]
            split_ifs
            · rw [← Hprod_inv]
              · congr 1
                funext w
                split_ifs with hw
                · rw [commutatorElement_inv]
                · simp
              · intro w; split_ifs
                · exact hG (h' w) t
                · exact one_mem _
            · simp
          have hrow : (fun q => if v0 = v0 ∧ q.val < v0.val then e' v0 q * ⁅t, h' q⁆ else e' v0 q)
              = fun q => e' v0 q * (if q.val < v0.val then ⁅t, h' q⁆ else 1) := by
            funext q
            by_cases hq : q.val < v0.val <;> simp [hq]
          have hrowprod : Hprod (fun q =>
              if v0 = v0 ∧ q.val < v0.val then e' v0 q * ⁅t, h' q⁆ else e' v0 q) x
                = Hprod (e' v0) x * Hprod (fun w => if w.val < v0.val then ⁅t, h' w⁆ else 1) x := by
            rw [hrow]
            exact Hprod_mul_of_center (e' v0) _
              (fun w => by split_ifs; exacts [hG t (h' w), one_mem _]) x
          have houter : (fun p => Hprod (fun q =>
                if p = v0 ∧ q.val < v0.val then e' p q * ⁅t, h' q⁆ else e' p q) x)
              = Function.update (fun p => Hprod (e' p) x)
                v0 ((fun p => Hprod (e' p) x) v0
                  * Hprod (fun w => if w.val < v0.val then ⁅t, h' w⁆ else 1) x) := by
            funext p
            rcases eq_or_ne p v0 with rfl | hp
            · simp only [Function.update_self]
              simpa using hrowprod
            · simp only [Function.update_of_ne hp]
              have hfun : (fun q => if p = v0 ∧ q.val < v0.val then e' p q * ⁅t, h' q⁆ else e' p q)
                  = e' p := by
                funext q
                simp [hp]
              rw [hfun]
          change Hprod (fun p => Hprod (fun q =>
              if p = v0 ∧ q.val < v0.val then e' p q * ⁅t, h' q⁆ else e' p q) x) x = _
          rw [houter, Hprod_update_central _ v0 _ (Hprod_central _
              (fun w => by split_ifs; exacts [hG t (h' w), one_mem _]) x), hcorrinv]
          rfl
        rw [hEprod]
        have hLHS : s * B' * Hprod h' x * Eprod e' x
            = B' * s * Hprod h' x * Eprod e' x * c1 := by
          rw [hswap1, hc1_eq, center_comm_move (B' * s) (Hprod h' x) c1 hc1_central2,
            center_comm_move (B' * s * Hprod h' x) (Eprod e' x) c1 hc1_central2]
        have hRHS : B' * (s * Hprod h' x * corr * c1) * (Eprod e' x * corr⁻¹)
            = B' * s * Hprod h' x * Eprod e' x * c1 := by
          have step1 : B' * (s * Hprod h' x * corr * c1) * (Eprod e' x * corr⁻¹)
              = B' * s * Hprod h' x * corr * c1 * Eprod e' x * corr⁻¹ := by group
          rw [step1, center_comm_move (B' * s * Hprod h' x) c1 corr hcorr_central,
            center_comm_move (B' * s * Hprod h' x * c1) (Eprod e' x) corr hcorr_central,
            mul_inv_cancel_right,
            center_comm_move (B' * s * Hprod h' x) (Eprod e' x) c1 hc1_central2]
        rw [hLHS, hRHS]

/-- **The all-true collapse.** A central-valued, antisymmetric, zero-diagonal
pairing collapses to `1` once all its variables are set to true — the
row-major product can be freely reordered (everything is central) into
diagonal terms (all `1`) times antisymmetric pairs (each `e p q * e q p = 1`).
Proved by simultaneously peeling off row `0` and column `0`. -/
theorem central_double_prod_eq_one :
    ∀ {m : ℕ} (e : Fin m → Fin m → G), (∀ p q, e p q ∈ center G) → (∀ v, e v v = 1) →
      (∀ p q, p ≠ q → e p q * e q p = 1) → Eprod e (fun _ => true) = 1
  | 0, _, _, _, _ => by simp [Eprod, Hprod]
  | m + 1, e, hcen, hdiag, hanti => by
      unfold Eprod
      rw [Hprod_succ]
      simp only [if_true]
      have h0 : Hprod (e 0) (fun _ : Fin (m + 1) => true)
          = Hprod (fun w : Fin m => e 0 w.succ) (fun _ => true) := by
        rw [Hprod_succ]; simp [hdiag 0]
      have h1 : (fun p : Fin m => Hprod (e p.succ) (fun _ : Fin (m + 1) => true))
          = fun p => Hprod (fun w : Fin m => e p.succ w.succ) (fun _ => true) * e p.succ 0 := by
        funext p
        rw [Hprod_succ]
        simp only [if_true]
        exact (mem_center_iff.mp (hcen p.succ 0) _).symm
      rw [h0, h1, Hprod_mul_of_center _ (fun p => e p.succ 0) (fun p => hcen p.succ 0)]
      have hInner : Hprod
          (fun p : Fin m => Hprod (fun w : Fin m => e p.succ w.succ) (fun _ => true))
            (fun _ => true) = 1 :=
        central_double_prod_eq_one (fun p q => e p.succ q.succ)
          (fun p q => hcen p.succ q.succ) (fun v => hdiag v.succ)
          (fun p q hpq => hanti p.succ q.succ (fun h => hpq (Fin.succ_injective m h)))
      rw [hInner, one_mul]
      have hpt : (fun w : Fin m => e 0 w.succ * e w.succ 0) = fun _ => (1 : G) := by
        funext w; exact hanti 0 w.succ (Fin.succ_ne_zero w).symm
      have hpair := Hprod_mul_of_center (fun w : Fin m => e 0 w.succ) (fun w => e w.succ 0)
          (fun w => hcen w.succ 0) (fun _ => true)
      rw [hpt, Hprod_one] at hpair
      exact hpair.symm

end NormalForm

section MainTheorem

variable {n : ℕ} {G : Type*} [Group G]

/-- **Main theorem: class-2 groups cannot compute AND for `n ≥ 3`, of any
length.** Contrast the sharpness at `n = 2` below (`q8And_gComputes`). No
Ramsey argument is needed: the normal form's value is pinned down directly by
evaluating at the all-false, each single-true, each pairwise-true, and the
all-true inputs — each of which the hypothesis already fixes exactly, since
`gComputes` is an *exact* evaluation model. -/
theorem gComputes_and_eq_one_of_class_two (hG : ∀ a b : G, ⁅a, b⁆ ∈ center G) (hn : 3 ≤ n)
    {P : MProgram G n} {δ : G}
    (h : P.gComputes (fun x => decide (∀ i, x i = true)) δ) : δ = 1 := by
  obtain ⟨B, hf, e, hcen, hdiag, heval⟩ := exists_normalForm hG P
  have hn0 : (0 : ℕ) < n := by omega
  -- there is always a "third" witness distinct from any two given indices
  have hthird : ∀ p q : Fin n, ∃ w : Fin n, w ≠ p ∧ w ≠ q := by
    intro p q
    by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ p ∧ (⟨0, by omega⟩ : Fin n) ≠ q
    · exact ⟨_, h0⟩
    by_cases h1 : (⟨1, by omega⟩ : Fin n) ≠ p ∧ (⟨1, by omega⟩ : Fin n) ≠ q
    · exact ⟨_, h1⟩
    by_cases h2 : (⟨2, by omega⟩ : Fin n) ≠ p ∧ (⟨2, by omega⟩ : Fin n) ≠ q
    · exact ⟨_, h2⟩
    exfalso
    simp only [not_and_or, not_not] at h0 h1 h2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp only [Fin.ext_iff] at h0 h1 h2 <;> omega
  -- all-false: `B = 1`
  have hB : B = 1 := by
    have hev := heval (fun _ => false)
    rw [Hprod_false, Eprod_false, mul_one, mul_one] at hev
    have hcomp := h (fun _ => false)
    simp only [decide_eq_true_eq] at hcomp
    rw [if_neg (fun hall => by simpa using hall ⟨0, hn0⟩)] at hcomp
    rw [hcomp] at hev
    exact hev.symm
  -- single-true: `hf v = 1`
  have hHv : ∀ v : Fin n, hf v = 1 := by
    intro v
    have hev := heval (fun j => decide (j = v))
    rw [Hprod_single, hB, one_mul] at hev
    have hEv : Eprod e (fun j => decide (j = v)) = e v v := by
      change Hprod (fun p => Hprod (e p) (fun j => decide (j = v))) (fun j => decide (j = v)) = _
      rw [Hprod_single, Hprod_single]
    rw [hEv, hdiag v, mul_one] at hev
    obtain ⟨w, hwv, -⟩ := hthird v v
    have hcomp := h (fun j => decide (j = v))
    simp only [decide_eq_true_eq] at hcomp
    rw [if_neg (fun hall => hwv (by simpa using hall w))] at hcomp
    rw [hcomp] at hev
    exact hev.symm
  -- pairwise-true: `e p q * e q p = 1`
  have hEpq : ∀ p q : Fin n, p ≠ q → e p q * e q p = 1 := by
    intro p q hpq
    have hev := heval (fun j => decide (j = p) || decide (j = q))
    rw [Hprod_pair _ p q hpq] at hev
    simp only [hHv, hB, one_mul] at hev
    have hEpqval : Eprod e (fun j => decide (j = p) || decide (j = q))
        = if p.val < q.val then e p q * e q p else e q p * e p q := by
      change Hprod (fun v => Hprod (e v) (fun j => decide (j = p) || decide (j = q)))
        (fun j => decide (j = p) || decide (j = q)) = _
      rw [Hprod_pair _ p q hpq, Hprod_pair (e p) p q hpq, Hprod_pair (e q) p q hpq]
      simp only [hdiag, one_mul, mul_one, ite_self]
    rw [hEpqval] at hev
    obtain ⟨w, hwp, hwq⟩ := hthird p q
    have hcomp := h (fun j => decide (j = p) || decide (j = q))
    simp only [decide_eq_true_eq] at hcomp
    rw [if_neg (by
      intro hall
      have hw := hall w
      simp [hwp, hwq] at hw)] at hcomp
    rw [hcomp] at hev
    split_ifs at hev with hlt
    · simpa using hev.symm
    · have hc : e p q * e q p = e q p * e p q := (mem_center_iff.mp (hcen q p)) (e p q)
      rw [hc]
      simpa using hev.symm
  -- all-true: `δ = 1`
  have hev := heval (fun _ => true)
  have hHall : Hprod hf (fun _ : Fin n => true) = 1 := by
    have hfeq : hf = fun _ => (1 : G) := funext hHv
    rw [hfeq, Hprod_one]
  have hEall : Eprod e (fun _ : Fin n => true) = 1 :=
    central_double_prod_eq_one e hcen hdiag hEpq
  simp only [hB, hHall, hEall, mul_one] at hev
  have hcomp := h (fun _ => true)
  simp only [decide_eq_true_eq] at hcomp
  rw [if_pos (fun _ => trivial)] at hcomp
  rw [hev] at hcomp
  exact hcomp.symm

end MainTheorem

end Barrington
