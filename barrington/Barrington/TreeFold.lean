/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.Main

/-!
# Generic balanced tree folds

A single reusable balanced-tree evaluator that turns a fan-in-2 gate into an
`NC¹` circuit for the *`n`-ary fold* of that gate over the inputs.  It is
parameterized by a `GateFold`: a Boolean monoid `(op, e)` together with a
matching circuit combinator `comb` (with `eval_comb` and a depth increment `d`)
and a constant padding circuit `pad` evaluating to the identity `e`.

* `GateFold.tree k l` folds a length-`2 ^ k` list of subcircuits with a balanced
  binary tree of `comb` gates.
* `GateFold.eval_tree` : the tree computes `(l.map eval).foldr op e`.
* `GateFold.depth_tree_le` : depth `≤ d * k + 2` when every leaf has depth `≤ 2`.
* `GateFold.exists_circuit` : for a positive arity `n`, a circuit computing the
  `n`-ary fold `(List.ofFn x).foldr op e`, of depth `≤ d * ⌈log₂ n⌉ + 2`.

Instantiated three ways (`parity`/`Barrington/Parity.lean`, `and`/`or` in
`Barrington/AndOr.lean`) this retires the bespoke recursion that parity used to
carry.  Also defines the constant circuits `Circuit.constTrue` and the fan-in-2
`Circuit.xor`.
-/

namespace Barrington

variable {n : ℕ}

/-! ### Constant and XOR circuit combinators -/

/-- The constant-true circuit `x₀ ∨ ¬x₀` (needs an input variable to read). -/
def Circuit.constTrue [NeZero n] : Circuit n :=
  (Circuit.input 0).or (Circuit.input 0).not

@[simp] theorem Circuit.eval_constTrue [NeZero n] (x : Fin n → Bool) :
    (Circuit.constTrue (n := n)).eval x = true := by
  simp [Circuit.constTrue]

@[simp] theorem Circuit.depth_constTrue [NeZero n] :
    (Circuit.constTrue (n := n)).depth = 2 := rfl

/-- Fan-in-2 XOR over `{and, or, not}`: `x ⊕ y = (x ∨ y) ∧ ¬(x ∧ y)`. -/
def Circuit.xor (C D : Circuit n) : Circuit n :=
  (C.or D).and (C.and D).not

@[simp] theorem Circuit.eval_xor (C D : Circuit n) (x : Fin n → Bool) :
    (Circuit.xor C D).eval x = Bool.xor (C.eval x) (D.eval x) := by
  simp only [Circuit.xor, Circuit.eval_and, Circuit.eval_or, Circuit.eval_not]
  cases C.eval x <;> cases D.eval x <;> rfl

theorem Circuit.depth_xor (C D : Circuit n) :
    (Circuit.xor C D).depth = max C.depth D.depth + 3 := by
  simp only [Circuit.xor, Circuit.depth_and, Circuit.depth_or, Circuit.depth_not]
  omega

/-! ### The `GateFold` interface -/

/-- Data assembling a fan-in-2 gate into a balanced tree evaluator: a Boolean
monoid `(op, e)`, a circuit combinator `comb` realizing `op` with depth
increment `d`, and a constant padding circuit `pad` evaluating to `e`. -/
structure GateFold (n : ℕ) where
  /-- The Boolean operation folded over the inputs. -/
  op : Bool → Bool → Bool
  /-- The identity element (used for padding). -/
  e : Bool
  /-- The fan-in-2 circuit combinator realizing `op`. -/
  comb : Circuit n → Circuit n → Circuit n
  /-- A constant circuit evaluating to `e`. -/
  pad : Circuit n
  /-- Depth added by one `comb` gate. -/
  d : ℕ
  /-- `op` is associative. -/
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  /-- `e` is a left identity for `op`. -/
  left_id : ∀ a, op e a = a
  /-- `e` is a right identity for `op`. -/
  right_id : ∀ a, op a e = a
  /-- `comb` realizes `op` on evaluations. -/
  eval_comb : ∀ C D x, (comb C D).eval x = op (C.eval x) (D.eval x)
  /-- `comb` adds at most `d` to the depth. -/
  depth_comb : ∀ C D, (comb C D).depth ≤ max C.depth D.depth + d
  /-- `pad` evaluates to the identity. -/
  eval_pad : ∀ x, pad.eval x = e
  /-- `pad` is a constant-size circuit. -/
  depth_pad : pad.depth ≤ 2

namespace GateFold

/-- Folding over a concatenation splits via the monoid structure. -/
theorem foldr_op_append (G : GateFold n) (A B : List Bool) :
    (A ++ B).foldr G.op G.e = G.op (A.foldr G.op G.e) (B.foldr G.op G.e) := by
  induction A with
  | nil => simp [G.left_id]
  | cons a A ih =>
      rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, G.assoc]

/-- Identity-only padding folds away to the identity. -/
theorem foldr_op_replicate_e (G : GateFold n) :
    ∀ m : ℕ, (List.replicate m G.e).foldr G.op G.e = G.e
  | 0 => rfl
  | m + 1 => by
      rw [List.replicate_succ, List.foldr_cons, foldr_op_replicate_e G m, G.left_id]

/-- Fold a length-`2 ^ k` list of subcircuits with a balanced binary tree of
`comb` gates.  (On wrong-length lists the output is `pad`-guarded junk.) -/
def tree (G : GateFold n) : ℕ → List (Circuit n) → Circuit n
  | 0, [c] => c
  | 0, _ => G.pad
  | k + 1, l => G.comb (tree G k (l.take (2 ^ k))) (tree G k (l.drop (2 ^ k)))

theorem eval_tree (G : GateFold n) :
    ∀ (k : ℕ) (l : List (Circuit n)), l.length = 2 ^ k → ∀ (x : Fin n → Bool),
      (G.tree k l).eval x = (l.map fun c => c.eval x).foldr G.op G.e
  | 0, l, hl => by
      match l, hl with
      | [c], _ => intro x; simp [GateFold.tree, G.right_id]
  | k + 1, l, hl => by
      intro x
      have hpow : (2 : ℕ) ^ k ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
      have hA : (l.take (2 ^ k)).length = 2 ^ k := by
        rw [List.length_take, hl]; exact min_eq_left hpow
      have hB : (l.drop (2 ^ k)).length = 2 ^ k := by
        rw [List.length_drop, hl, pow_succ]; omega
      rw [GateFold.tree, G.eval_comb, eval_tree G k _ hA, eval_tree G k _ hB,
        ← G.foldr_op_append, ← List.map_append, List.take_append_drop]

theorem depth_tree_le (G : GateFold n) :
    ∀ (k : ℕ) (l : List (Circuit n)), (∀ c ∈ l, c.depth ≤ 2) →
      (G.tree k l).depth ≤ G.d * k + 2
  | 0, l, hl => by
      match l with
      | [c] => simpa [GateFold.tree] using hl c (by simp)
      | [] => simpa [GateFold.tree] using G.depth_pad
      | _ :: _ :: _ => simpa [GateFold.tree] using G.depth_pad
  | k + 1, l, hl => by
      rw [GateFold.tree]
      refine (G.depth_comb _ _).trans ?_
      have hA := depth_tree_le G k (l.take (2 ^ k))
        (fun c hc => hl c (List.take_subset _ _ hc))
      have hB := depth_tree_le G k (l.drop (2 ^ k))
        (fun c hc => hl c (List.drop_subset _ _ hc))
      have hmax := max_le hA hB
      have hd : G.d * (k + 1) + 2 = G.d * k + 2 + G.d := by ring
      omega

/-- The balanced-tree circuit for the `n`-ary fold, as a *computable
definition*: the input leaves padded with `pad` up to the next power of two,
folded by `tree`.  (`exists_circuit` below packages it Prop-level.) -/
def circuitFor (G : GateFold n) : Circuit n :=
  G.tree (Nat.clog 2 n) ((List.ofFn fun i => Circuit.input i) ++
    List.replicate (2 ^ Nat.clog 2 n - n) G.pad)

theorem eval_circuitFor (G : GateFold n) (x : Fin n → Bool) :
    G.circuitFor.eval x = (List.ofFn x).foldr G.op G.e := by
  have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hlen : ((List.ofFn fun i : Fin n => Circuit.input i) ++
      List.replicate (2 ^ Nat.clog 2 n - n) G.pad).length = 2 ^ Nat.clog 2 n := by
    rw [List.length_append, List.length_ofFn, List.length_replicate]; omega
  rw [circuitFor, G.eval_tree _ _ hlen x, List.map_append, G.foldr_op_append,
    List.map_replicate, G.eval_pad, G.foldr_op_replicate_e, G.right_id,
    List.map_ofFn]
  rfl

theorem depth_circuitFor_le (G : GateFold n) :
    G.circuitFor.depth ≤ G.d * Nat.clog 2 n + 2 := by
  apply G.depth_tree_le
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · rw [List.mem_ofFn', Set.mem_range] at hc
    obtain ⟨i, rfl⟩ := hc
    simp
  · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hc
    exact G.depth_pad

/-- For a positive arity `n`, a circuit computing the `n`-ary fold
`(List.ofFn x).foldr op e` of depth `≤ d * ⌈log₂ n⌉ + 2`. -/
theorem exists_circuit (G : GateFold n) :
    ∃ C : Circuit n, (∀ x, C.eval x = (List.ofFn x).foldr G.op G.e) ∧
      C.depth ≤ G.d * Nat.clog 2 n + 2 :=
  ⟨G.circuitFor, G.eval_circuitFor, G.depth_circuitFor_le⟩

end GateFold

end Barrington
