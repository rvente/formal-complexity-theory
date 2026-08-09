import Playground.ThresholdCircuits
import Mathlib.Data.Nat.Bitwise

/-!
# Bounded fan-in Boolean circuits, `NC1`, and the easy direction `WordS5 ∈ NC1`

This module supplies the `NC1` side of the `TC0`-vs-`NC1` attack kernel, parallel to
`Playground/ThresholdCircuits.lean` (which owns the `TC0` side). Over the **same**
`ThresholdCircuits.BoolFamily` type it defines fan-in-2 Boolean circuits (`BCircuit`), their
`depth`/`size`, and `InNC1` (Definition: `O(log n)` depth, polynomial size). This lets the
separation be stated as a plain (in)equality of predicates, `TC0_ne_NC1`.

It then mechanizes the **easy direction** of the Barrington bridge (see `barrington/BRIEF.md`):
a length-`L` product of `S₅` letters is evaluated by a *balanced binary tree* of group
multiplications, each multiplication a constant-size Boolean subcircuit on the 7-bit encoding
of `S₅` (`120 ≤ 2⁷`), giving depth `O(log L)`. The conclusion `wordS5_mem_NC1` places the
S5 word problem — the very family the `MissingLemma` speaks about — in `NC1`.

## Deviation from the task sketch (flagged, honest)
`ThresholdCircuits.lean` does **not** define a concrete `wordS5Bits : BoolFamily`; it leaves
it as a free parameter of `MissingLemma`. So the concrete 7-bit-encoded family is *defined
here* (`wordS5Bits`), and `wordS5_mem_NC1 : InNC1 wordS5Bits` is proved for it. Feeding this
`wordS5Bits` into `ThresholdCircuits.MissingLemma` is then the honest instantiation.

## Contents
* **§1 Circuits.** `BCircuit` (`input`/`const`/`not`/`and`/`or`), `eval`, `depth`, `size`;
  `subst` (compose a circuit with sub-circuits at its inputs) + its `eval`/`depth`/`size`
  bounds; `bigAnd`/`bigOr` (balanced not required for correctness).
* **§2 NC1.** `InNC1`; `TC0_ne_NC1` (the separation, as predicate inequality); baby facts.
* **§3 Universal realization.** `minterm`, `realize` — any Boolean function of a *fixed* arity
  as a circuit (constant depth/size), with `realize_eval`.
* **§4 S5 encoding.** `enc`/`Valid7`, `enc` injective; `dec7` (total decode, correct on valid).
* **§5 Multiply subcircuit.** `multBits` (spec), `multCirc` (circuit), correctness on valid
  encodings (M5b).
* **§6 Product tree.** balanced `treeFold`, `letterCirc`/`leafCirc`, `wordCirc`, the compare
  layer, `wordS5Bits`, evaluation correctness `fullCirc_eval`, the tree-height function `hgt`
  (with `hgt_le_log : hgt L ≤ log₂ L + 1`), the `O(log)` depth bound (`fullCirc_depth_bound`)
  and `O(n)`-polynomial size bound (`fullCirc_size_bound`), assembled into
  **`wordS5_mem_NC1 : InNC1 wordS5Bits`** (M5c, the block's goal). `wordS5_MissingLemma`
  names the still-open hard half at this concrete family.

Zero `sorry`. `#print axioms wordS5_mem_NC1 = [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open ThresholdCircuits
open Equiv (Perm)

namespace NC1

/-! ## 1. Bounded fan-in Boolean circuits -/

/-- A fan-in-2 Boolean circuit over `n` inputs: input wire, constant, `NOT`, `AND`, `OR`.
Parallels `ThresholdCircuits.TCircuit` and `Barrington/Circuit.lean`. -/
inductive BCircuit (n : ℕ) : Type
  | input : Fin n → BCircuit n
  | const : Bool → BCircuit n
  | not : BCircuit n → BCircuit n
  | and : BCircuit n → BCircuit n → BCircuit n
  | or : BCircuit n → BCircuit n → BCircuit n

namespace BCircuit

/-- Evaluate a Boolean circuit on an input assignment. -/
def eval {n : ℕ} : BCircuit n → (Fin n → Bool) → Bool
  | .input i, x => x i
  | .const b, _ => b
  | .not a, x => !(a.eval x)
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x

/-- Circuit depth: an input/const is depth `0`; a gate is one above its deepest child. -/
def depth {n : ℕ} : BCircuit n → ℕ
  | .input _ => 0
  | .const _ => 0
  | .not a => a.depth + 1
  | .and a b => max a.depth b.depth + 1
  | .or a b => max a.depth b.depth + 1

/-- Circuit size measured in nodes. -/
def size {n : ℕ} : BCircuit n → ℕ
  | .input _ => 1
  | .const _ => 1
  | .not a => a.size + 1
  | .and a b => a.size + b.size + 1
  | .or a b => a.size + b.size + 1

@[simp] lemma eval_input {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (BCircuit.input i).eval x = x i := rfl
@[simp] lemma eval_const {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    (BCircuit.const b : BCircuit n).eval x = b := rfl
@[simp] lemma eval_not {n : ℕ} (a : BCircuit n) (x : Fin n → Bool) :
    (a.not).eval x = !(a.eval x) := rfl
@[simp] lemma eval_and {n : ℕ} (a b : BCircuit n) (x : Fin n → Bool) :
    (a.and b).eval x = (a.eval x && b.eval x) := rfl
@[simp] lemma eval_or {n : ℕ} (a b : BCircuit n) (x : Fin n → Bool) :
    (a.or b).eval x = (a.eval x || b.eval x) := rfl

@[simp] lemma depth_input {n : ℕ} (i : Fin n) : (BCircuit.input i).depth = 0 := rfl
@[simp] lemma depth_const {n : ℕ} (b : Bool) : (BCircuit.const b : BCircuit n).depth = 0 := rfl
@[simp] lemma size_input {n : ℕ} (i : Fin n) : (BCircuit.input i).size = 1 := rfl
@[simp] lemma size_const {n : ℕ} (b : Bool) : (BCircuit.const b : BCircuit n).size = 1 := rfl

lemma size_pos {n : ℕ} (C : BCircuit n) : 0 < C.size := by
  induction C with
  | input i => simp
  | const b => simp
  | not a ih => simp only [size]; omega
  | and a b iha ihb => simp only [size]; omega
  | or a b iha ihb => simp only [size]; omega

/-- Substitute a sub-circuit for every input wire: `subst C σ` replaces `input i` by `σ i`. -/
def subst {n m : ℕ} : BCircuit m → (Fin m → BCircuit n) → BCircuit n
  | .input i, σ => σ i
  | .const b, _ => .const b
  | .not a, σ => .not (a.subst σ)
  | .and a b, σ => .and (a.subst σ) (b.subst σ)
  | .or a b, σ => .or (a.subst σ) (b.subst σ)

@[simp] lemma subst_eval {n m : ℕ} (C : BCircuit m) (σ : Fin m → BCircuit n) (x : Fin n → Bool) :
    (C.subst σ).eval x = C.eval (fun i => (σ i).eval x) := by
  induction C with
  | input i => rfl
  | const b => rfl
  | not a ih => simp [subst, eval, ih]
  | and a b iha ihb => simp [subst, eval, iha, ihb]
  | or a b iha ihb => simp [subst, eval, iha, ihb]

lemma subst_depth_le {n m : ℕ} (C : BCircuit m) (σ : Fin m → BCircuit n) (D : ℕ)
    (h : ∀ i, (σ i).depth ≤ D) : (C.subst σ).depth ≤ C.depth + D := by
  induction C with
  | input i => simpa [subst, depth] using h i
  | const b => simp [subst, depth]
  | not a ih => simp only [subst, depth]; omega
  | and a b iha ihb => simp only [subst, depth]; omega
  | or a b iha ihb => simp only [subst, depth]; omega

lemma subst_size_le {n m : ℕ} (C : BCircuit m) (σ : Fin m → BCircuit n) (S : ℕ)
    (hS : 1 ≤ S) (h : ∀ i, (σ i).size ≤ S) : (C.subst σ).size ≤ C.size * S := by
  induction C with
  | input i => simpa [subst, size] using h i
  | const b => simpa [subst, size] using hS
  | not a ih =>
      simp only [subst, size]
      calc (a.subst σ).size + 1 ≤ a.size * S + S := by omega
        _ = (a.size + 1) * S := by ring
  | and a b iha ihb =>
      simp only [subst, size]
      calc (a.subst σ).size + (b.subst σ).size + 1 ≤ a.size * S + b.size * S + S := by omega
        _ = (a.size + b.size + 1) * S := by ring
  | or a b iha ihb =>
      simp only [subst, size]
      calc (a.subst σ).size + (b.subst σ).size + 1 ≤ a.size * S + b.size * S + S := by omega
        _ = (a.size + b.size + 1) * S := by ring

end BCircuit

/-! ## 2. NC1 and the separation statement -/

/-- **NC1 (non-uniform).** A family is in `NC1` if it is computed by fan-in-2 Boolean circuits
of *logarithmic depth* `c·(log₂ n + 1)` and *polynomial size* `c·nᵏ`. Parallels
`ThresholdCircuits.InTC0` (same `BoolFamily`, same `0 < n` guard); the only change is
`depth ≤ c·(log₂ n+1)` in place of the constant `d`. -/
def InNC1 (F : BoolFamily) : Prop :=
  ∃ c k : ℕ, ∀ n, 0 < n → ∃ C : BCircuit n,
    (∀ x, C.eval x = F n x) ∧ C.depth ≤ c * (Nat.log 2 n + 1) ∧ C.size ≤ c * n ^ k

/-- **The `TC0` vs `NC1` separation, as a predicate inequality.** `InTC0` and `InNC1` are both
`BoolFamily → Prop`; they are *equal as predicates* iff `TC0 = NC1`. By `Function.ne_iff` this
`≠` unfolds to the honest set-inequality form `∃ F, InTC0 F ≠ InNC1 F` (some family lies in
exactly one class). NOT proved — a statement object, like `ThresholdCircuits.MissingLemma`. -/
def TC0_ne_NC1 : Prop := InTC0 ≠ InNC1

/-- Documenting the unfolding: the predicate inequality is exactly "some family separates". -/
lemma TC0_ne_NC1_iff : TC0_ne_NC1 ↔ ∃ F : BoolFamily, InTC0 F ≠ InNC1 F :=
  Function.ne_iff

/-! ### Baby facts: constants and the gates are `NC1`-shaped building blocks -/

/-- A constant family is in `NC1` (depth `0`, size `1`). -/
lemma InNC1_const (b : Bool) : InNC1 (fun _ _ => b) := by
  refine ⟨1, 0, fun n _ => ⟨BCircuit.const b, fun _ => rfl, ?_, ?_⟩⟩
  · simp
  · simp

end NC1

/-! ## 3. Universal realization: any fixed-arity Boolean function as a circuit -/

namespace NC1
namespace BCircuit

/-- Conjunction of a list of circuits (`AND`-fold, empty ↦ `⊤`). -/
def bigAnd {n : ℕ} : List (BCircuit n) → BCircuit n
  | [] => .const true
  | c :: cs => .and c (bigAnd cs)

/-- Disjunction of a list of circuits (`OR`-fold, empty ↦ `⊥`). -/
def bigOr {n : ℕ} : List (BCircuit n) → BCircuit n
  | [] => .const false
  | c :: cs => .or c (bigOr cs)

lemma bigAnd_eval {n : ℕ} (l : List (BCircuit n)) (x : Fin n → Bool) :
    (bigAnd l).eval x = true ↔ ∀ c ∈ l, c.eval x = true := by
  induction l with
  | nil => simp [bigAnd]
  | cons c cs ih => simp [bigAnd, ih]

lemma bigOr_eval {n : ℕ} (l : List (BCircuit n)) (x : Fin n → Bool) :
    (bigOr l).eval x = true ↔ ∃ c ∈ l, c.eval x = true := by
  induction l with
  | nil => simp [bigOr]
  | cons c cs ih => simp [bigOr, ih]

/-- The minterm circuit for a target assignment `a : Fin m → Bool`: fires iff `x = a`. -/
def minterm {m : ℕ} (a : Fin m → Bool) : BCircuit m :=
  bigAnd (List.ofFn (fun i : Fin m => if a i then .input i else .not (.input i)))

lemma minterm_eval {m : ℕ} (a x : Fin m → Bool) :
    (minterm a).eval x = true ↔ x = a := by
  rw [minterm, bigAnd_eval, List.forall_mem_ofFn_iff, funext_iff]
  refine forall_congr' (fun i => ?_)
  cases hai : a i <;> cases hxi : x i <;> simp [eval, hxi]

/-- **Universal realization.** Realize an arbitrary Boolean function `g` of a *fixed* arity `m`
as a `DNF` circuit (OR of the minterms of its satisfying assignments). For fixed `m` this has
constant depth and size — the key fact behind the constant-size multiply block below. -/
noncomputable def realize {m : ℕ} (g : (Fin m → Bool) → Bool) : BCircuit m :=
  bigOr ((Finset.univ.filter (fun a => g a = true)).toList.map minterm)

lemma realize_eval {m : ℕ} (g : (Fin m → Bool) → Bool) (x : Fin m → Bool) :
    (realize g).eval x = g x := by
  have key : (realize g).eval x = true ↔ g x = true := by
    rw [realize, bigOr_eval]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, ⟨a, ha, rfl⟩, hc⟩
      rw [minterm_eval] at hc; subst hc; exact ha
    · intro hx
      exact ⟨minterm x, ⟨x, hx, rfl⟩, by rw [minterm_eval]⟩
  revert key
  cases h : (realize g).eval x <;> cases h2 : g x <;> simp

end BCircuit
end NC1

/-! ## 4. The 7-bit encoding of `S₅`

`|S₅| = 120 ≤ 128 = 2⁷`, so each permutation is a 7-bit string. We fix an arbitrary bijection
`e : S₅ ≃ Fin 120` and read off the 7 low bits of the index. Only two facts are needed
downstream: `enc` is **injective** (so equality of encodings decides equality of permutations),
and a total decoder `dec7` inverts `enc` on valid strings. All value-level; the circuit uses
only these. -/

namespace NC1

open Equiv

/-- `|S₅| = 5! = 120`. -/
lemma card_perm5 : Fintype.card (Perm (Fin 5)) = 120 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

/-- A fixed bijection `S₅ ≃ Fin 120`. -/
noncomputable def e : Perm (Fin 5) ≃ Fin 120 := Fintype.equivFinOfCardEq card_perm5

/-- The index of a permutation, a natural `< 120`. -/
noncomputable def idxOf (σ : Perm (Fin 5)) : ℕ := (e σ).val

lemma idxOf_lt (σ : Perm (Fin 5)) : idxOf σ < 120 := (e σ).isLt

lemma idxOf_lt_pow (σ : Perm (Fin 5)) : idxOf σ < 2 ^ 7 :=
  lt_of_lt_of_le (idxOf_lt σ) (by norm_num)

/-- **The 7-bit encoding** of a permutation: the 7 low bits of its index. -/
noncomputable def enc (σ : Perm (Fin 5)) : Fin 7 → Bool := fun i => Nat.testBit (idxOf σ) i.val

/-- Two naturals `< 2⁷` agreeing on their 7 low bits are equal. -/
lemma testBit_ext_lt {n m : ℕ} (hn : n < 2 ^ 7) (hm : m < 2 ^ 7)
    (h : ∀ i : Fin 7, n.testBit i.val = m.testBit i.val) : n = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · exact h ⟨i, hi⟩
  · rw [Nat.not_lt] at hi
    have h2 : (2:ℕ) ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn h2),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm h2)]

/-- **`enc` is injective**: the encoding determines the permutation. -/
lemma enc_injective : Function.Injective enc := by
  intro σ τ h
  have hidx : idxOf σ = idxOf τ :=
    testBit_ext_lt (idxOf_lt_pow σ) (idxOf_lt_pow τ) (fun i => congrFun h i)
  exact e.injective (Fin.ext hidx)

/-- A 7-bit string is **valid** iff it is the encoding of some permutation. -/
def Valid7 (b : Fin 7 → Bool) : Prop := ∃ σ, enc σ = b

/-- A total decoder: the (unique, by injectivity) preimage on valid strings, `1` otherwise. -/
noncomputable def dec7 (b : Fin 7 → Bool) : Perm (Fin 5) :=
  if h : ∃ σ, enc σ = b then h.choose else 1

/-- The decoder inverts the encoder on valid strings. -/
lemma dec7_enc (σ : Perm (Fin 5)) : dec7 (enc σ) = σ := by
  have h : ∃ ρ, enc ρ = enc σ := ⟨σ, rfl⟩
  rw [dec7, dif_pos h]
  exact enc_injective h.choose_spec

/-! ## 5. The constant-size multiply subcircuit (M5b)

Concatenate two 7-bit strings into 14 bits, decode, multiply in `S₅`, re-encode. As a total
function of 14 bits this is `multBits`; `realize` turns it into a circuit `multCirc` of
constant depth/size. Correctness is stated on **valid** inputs only (the scoped, honest form):
on `pair14 (enc σ) (enc τ)` the block outputs `enc (σ * τ)`. -/

/-- Concatenate two 7-tuples into a 14-tuple (first 7 = `A`, last 7 = `B`). -/
def pair14 {α : Type*} (A B : Fin 7 → α) : Fin 14 → α :=
  fun i => if h : i.val < 7 then A ⟨i.val, h⟩ else B ⟨i.val - 7, by omega⟩

/-- First 7 coordinates of a 14-tuple. -/
def fstHalf {α : Type*} (c : Fin 14 → α) : Fin 7 → α := fun i => c ⟨i.val, by omega⟩

/-- Last 7 coordinates of a 14-tuple. -/
def sndHalf {α : Type*} (c : Fin 14 → α) : Fin 7 → α := fun i => c ⟨i.val + 7, by omega⟩

@[simp] lemma fstHalf_pair14 {α : Type*} (A B : Fin 7 → α) : fstHalf (pair14 A B) = A := by
  funext i
  simp only [fstHalf, pair14]
  split
  · rfl
  · next h => exact absurd i.isLt h

@[simp] lemma sndHalf_pair14 {α : Type*} (A B : Fin 7 → α) : sndHalf (pair14 A B) = B := by
  funext i
  simp only [sndHalf, pair14]
  split
  · next h => omega
  · congr 1

/-- The multiply block as a **total** Boolean function of 14 bits. -/
noncomputable def multBits (c : Fin 14 → Bool) : Fin 7 → Bool :=
  enc (dec7 (fstHalf c) * dec7 (sndHalf c))

/-- On valid encoded inputs the block computes the encoded product. -/
lemma multBits_valid (σ τ : Perm (Fin 5)) :
    multBits (pair14 (enc σ) (enc τ)) = enc (σ * τ) := by
  rw [multBits, fstHalf_pair14, sndHalf_pair14, dec7_enc, dec7_enc]

/-- **The multiply subcircuit**: output bit `j` of the product, as a fan-in-2 Boolean circuit
of constant depth and size on 14 inputs. -/
noncomputable def multCirc (j : Fin 7) : BCircuit 14 := BCircuit.realize (fun c => multBits c j)

@[simp] lemma multCirc_eval (c : Fin 14 → Bool) (j : Fin 7) :
    (multCirc j).eval c = multBits c j := BCircuit.realize_eval _ c

/-! ## 6. The balanced product tree: `WordS5 ∈ NC1` (M5c)

A length-`L` product of `S₅` letters is evaluated by folding the multiply block over a
*balanced* binary tree (`treeFold`, split-in-half): height `O(log L)`, so with each node a
constant-depth block the circuit has depth `O(log L)` and size `O(L)`. -/

/-- Balanced binary fold: split the list in half at each node. Height `⌈log₂ len⌉`. -/
def treeFold {α : Type*} (op : α → α → α) (base : α) : List α → α
  | [] => base
  | [a] => a
  | a :: b :: rest =>
      op (treeFold op base ((a :: b :: rest).take ((a :: b :: rest).length / 2)))
         (treeFold op base ((a :: b :: rest).drop ((a :: b :: rest).length / 2)))
  termination_by xs => xs.length
  decreasing_by
    · simp only [List.length_take, List.length_cons]; omega
    · simp only [List.length_drop, List.length_cons]; omega

/-- The multiply operation at the **value** level (on 7-bit tuples). -/
noncomputable def multVal (a b : Fin 7 → Bool) : Fin 7 → Bool := multBits (pair14 a b)

/-- `multVal` always outputs a valid encoding: `enc (dec7 a * dec7 b)`. Hence `dec7` turns it
into a genuine `S₅` product (a total monoid-homomorphism readout, the key to the fold). -/
lemma multVal_eq (a b : Fin 7 → Bool) : multVal a b = enc (dec7 a * dec7 b) := by
  rw [multVal, multBits, fstHalf_pair14, sndHalf_pair14]

/-- **General readout lemma.** If `r base = 1` and `r` turns `op` into the monoid product, then
`r` of a balanced fold is the ordinary list product. -/
lemma treeFold_readout {α : Type*} {M : Type*} [Monoid M] (op : α → α → α) (base : α)
    (r : α → M) (hbase : r base = 1) (hop : ∀ a b, r (op a b) = r a * r b)
    (xs : List α) : r (treeFold op base xs) = (xs.map r).prod := by
  induction xs using treeFold.induct with
  | case1 => simp [treeFold, hbase]
  | case2 a => simp [treeFold]
  | case3 a b rest ih1 ih2 =>
      rw [treeFold, hop, ih1, ih2, ← List.prod_append, ← List.map_append,
        List.take_append_drop]

/-- The balanced fold of a list whose entries are **all valid encodings** is itself a valid
encoding. (Needed only for the singleton branch, where the fold returns its input unchanged.) -/
lemma treeFold_multVal_valid : ∀ (xs : List (Fin 7 → Bool)), (∀ a ∈ xs, ∃ σ, enc σ = a) →
    ∃ ρ, treeFold multVal (enc 1) xs = enc ρ := by
  intro xs
  induction xs using treeFold.induct with
  | case1 => intro _; exact ⟨1, by simp [treeFold]⟩
  | case2 a =>
      intro h; obtain ⟨σ, hσ⟩ := h a (by simp)
      exact ⟨σ, by simp only [treeFold]; exact hσ.symm⟩
  | case3 a b rest _ _ => intro _; rw [treeFold, multVal_eq]; exact ⟨_, rfl⟩

/-- **The balanced product tree computes the list product** (value level): folding `multVal`
over the encodings of `ys` yields the encoding of `ys.prod`. This is the "balanced-fold-equals-
`List.prod`" math lemma of milestone M5c. -/
lemma treeFold_multVal_prod (ys : List (Perm (Fin 5))) :
    treeFold multVal (enc 1) (ys.map enc) = enc ys.prod := by
  obtain ⟨ρ, hρ⟩ := treeFold_multVal_valid (ys.map enc) (by
    intro a ha; rw [List.mem_map] at ha; obtain ⟨σ, _, rfl⟩ := ha; exact ⟨σ, rfl⟩)
  have hdec := treeFold_readout multVal (enc 1) dec7 (dec7_enc 1)
    (fun a b => by rw [multVal_eq, dec7_enc]) (ys.map enc)
  rw [hρ, dec7_enc, List.map_map] at hdec
  have : ((fun a => dec7 a) ∘ enc) = id := by funext σ; simp [dec7_enc]
  rw [this, List.map_id] at hdec
  rw [hρ, hdec]

/-- **General fold-homomorphism.** A map `φ` sending base to base and commuting with the ops
turns a balanced fold into a balanced fold. Used to push circuit evaluation `evalTup (· x)`
through the tree, reducing circuit correctness to the value lemma above. -/
lemma treeFold_hom {α β : Type*} (opα : α → α → α) (eα : α) (opβ : β → β → β) (eβ : β)
    (φ : α → β) (heφ : φ eα = eβ) (hopφ : ∀ a b, φ (opα a b) = opβ (φ a) (φ b))
    (xs : List α) : φ (treeFold opα eα xs) = treeFold opβ eβ (xs.map φ) := by
  induction xs using treeFold.induct with
  | case1 => simp only [treeFold, List.map_nil, heφ]
  | case2 a => simp only [treeFold, List.map_cons, List.map_nil]
  | case3 a b rest ih1 ih2 =>
      rw [treeFold, hopφ, ih1, ih2]
      conv_rhs => rw [List.map_cons, List.map_cons, treeFold]
      simp only [← List.map_cons, List.length_map, List.map_take, List.map_drop]

/-! ### Circuit-level tree and its evaluation -/

/-- Evaluate a 7-tuple of circuits pointwise. -/
def evalTup {n : ℕ} (A : Fin 7 → BCircuit n) (x : Fin n → Bool) : Fin 7 → Bool :=
  fun i => (A i).eval x

/-- The multiply **block** on circuit tuples: substitute the two argument tuples into the
constant multiply subcircuit. -/
noncomputable def multBlock {n : ℕ} (A B : Fin 7 → BCircuit n) : Fin 7 → BCircuit n :=
  fun j => (multCirc j).subst (pair14 A B)

lemma eval_pair14 {n : ℕ} (A B : Fin 7 → BCircuit n) (x : Fin n → Bool) :
    (fun i => (pair14 A B i).eval x) = pair14 (evalTup A x) (evalTup B x) := by
  funext i
  simp only [pair14, evalTup]
  by_cases h : i.val < 7 <;> simp [h]

/-- **Block evaluation commutes with `multVal`.** -/
lemma multBlock_eval {n : ℕ} (A B : Fin 7 → BCircuit n) (x : Fin n → Bool) :
    evalTup (multBlock A B) x = multVal (evalTup A x) (evalTup B x) := by
  funext j
  simp only [evalTup, multBlock, BCircuit.subst_eval, multCirc_eval, multVal]
  rw [eval_pair14]

/-! ### The word circuit and the S5-word family -/

/-- A fixed accept 5-cycle `γ = (0 1 2 3 4)` (Barrington's `alpha`). -/
def γ : Perm (Fin 5) := finRotate 5

/-- The identity-encoding tuple as constant circuits (the fold's base). -/
noncomputable def baseCirc {N : ℕ} : Fin 7 → BCircuit N := fun j => BCircuit.const (enc 1 j)

@[simp] lemma evalTup_baseCirc {N : ℕ} (x : Fin N → Bool) :
    evalTup (baseCirc : Fin 7 → BCircuit N) x = enc 1 := by
  funext j; simp [evalTup, baseCirc]

/-- Letter `ℓ` as raw input wires: the 7-bit block at offset `7ℓ`. -/
def rawLetterCirc {N : ℕ} (ℓ : Fin (N / 7)) : Fin 7 → BCircuit N :=
  fun j => BCircuit.input ⟨7 * ℓ.val + j.val, by
    have h7 : N / 7 * 7 ≤ N := Nat.div_mul_le_self N 7
    omega⟩

/-- Letter `ℓ` **normalized** through one identity-multiply, so its value is a *valid* encoding
`enc (dec7 block)` (needed so the singleton/leaf carries a genuine group element). -/
noncomputable def leafCirc {N : ℕ} (ℓ : Fin (N / 7)) : Fin 7 → BCircuit N :=
  multBlock (rawLetterCirc ℓ) baseCirc

lemma evalTup_leafCirc {N : ℕ} (ℓ : Fin (N / 7)) (x : Fin N → Bool) :
    evalTup (leafCirc ℓ) x = enc (dec7 (evalTup (rawLetterCirc ℓ) x)) := by
  rw [leafCirc, multBlock_eval, evalTup_baseCirc, multVal_eq, dec7_enc, mul_one]

/-- The list of decoded letters of an input (the group elements to multiply). -/
noncomputable def wordLetters {N : ℕ} (x : Fin N → Bool) : List (Perm (Fin 5)) :=
  List.ofFn (fun ℓ : Fin (N / 7) => dec7 (evalTup (rawLetterCirc ℓ) x))

/-- **The S5 word family** (concrete 7-bit-encoded `BoolFamily`). Input length `N` encodes
`⌊N/7⌋` letters; accept iff their ordered `S₅` product is the fixed 5-cycle `γ`. This is the
concrete family the (parameterised) `ThresholdCircuits.MissingLemma` speaks about. -/
noncomputable def wordS5Bits : BoolFamily := fun _N x => decide ((wordLetters x).prod = γ)

/-- **The balanced product-tree circuit** over the `⌊N/7⌋` letters. -/
noncomputable def wordCirc (N : ℕ) : Fin 7 → BCircuit N :=
  treeFold multBlock baseCirc (List.ofFn (fun ℓ : Fin (N / 7) => leafCirc ℓ))

lemma evalTup_wordCirc {N : ℕ} (x : Fin N → Bool) :
    evalTup (wordCirc N) x = enc (wordLetters x).prod := by
  rw [wordCirc, treeFold_hom multBlock baseCirc multVal (enc 1) (fun A => evalTup A x)
        (evalTup_baseCirc x) (fun A B => multBlock_eval A B x)]
  have hmap : ((List.ofFn (fun ℓ : Fin (N / 7) => leafCirc ℓ)).map (fun A => evalTup A x))
      = (wordLetters x).map enc := by
    rw [List.map_ofFn, wordLetters, List.map_ofFn]
    apply List.ofFn_inj.mpr; funext ℓ
    simp only [Function.comp_apply]
    exact evalTup_leafCirc ℓ x
  rw [hmap, treeFold_multVal_prod]

/-- The comparison layer: a fan-in-2 circuit true iff `P` evaluates to `target`. -/
def compareEnc {N : ℕ} (P : Fin 7 → BCircuit N) (target : Fin 7 → Bool) : BCircuit N :=
  BCircuit.bigAnd (List.ofFn (fun j : Fin 7 => if target j then P j else (P j).not))

lemma compareEnc_eval {N : ℕ} (P : Fin 7 → BCircuit N) (target : Fin 7 → Bool)
    (x : Fin N → Bool) : (compareEnc P target).eval x = true ↔ evalTup P x = target := by
  rw [compareEnc, BCircuit.bigAnd_eval, List.forall_mem_ofFn_iff, funext_iff]
  refine forall_congr' (fun j => ?_)
  simp only [evalTup]
  cases htj : target j <;> cases hpj : (P j).eval x <;> simp [hpj]

/-- **The full word circuit**: product tree, then compare-to-`enc γ`. -/
noncomputable def fullCirc (N : ℕ) : BCircuit N := compareEnc (wordCirc N) (enc γ)

/-- **The circuit computes the S5 word family** (M5c correctness). -/
lemma fullCirc_eval {N : ℕ} (x : Fin N → Bool) : (fullCirc N).eval x = wordS5Bits N x := by
  have key : (fullCirc N).eval x = true ↔ wordS5Bits N x = true := by
    rw [fullCirc, compareEnc_eval, evalTup_wordCirc, wordS5Bits, decide_eq_true_eq]
    constructor
    · intro h; exact enc_injective h
    · intro h; rw [h]
  revert key; cases (fullCirc N).eval x <;> cases hb : wordS5Bits N x <;> simp

/-! ### Tree height and the `O(log)` depth bound -/

/-- Height of the balanced fold on a list of length `L`, mirroring `treeFold` exactly (split at
`L/2`). This makes the depth induction align by definition. -/
def hgt : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | (n + 2) => 1 + max (hgt ((n + 2) / 2)) (hgt ((n + 2) - (n + 2) / 2))
  termination_by n => n
  decreasing_by
    · omega
    · omega

lemma hgt_ge2 {L : ℕ} (h : 2 ≤ L) : hgt L = 1 + max (hgt (L / 2)) (hgt (L - L / 2)) := by
  rcases L with _ | _ | n
  · omega
  · omega
  · rw [hgt]

/-- `L ≤ 2ᵏ ⇒ hgt L ≤ k`. The clean height bound (avoids the `log` arithmetic that fails the
`L = 3` fold step). -/
lemma hgt_le : ∀ k L, L ≤ 2 ^ k → hgt L ≤ k := by
  intro k
  induction k with
  | zero =>
      intro L hL; simp only [pow_zero] at hL
      rcases L with _ | _ | n
      · simp [hgt]
      · simp [hgt]
      · omega
  | succ k ih =>
      intro L hL
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rcases L with _ | _ | n
      · simp [hgt]
      · simp [hgt]
      · rw [hgt]
        have h1 : (n + 2) / 2 ≤ 2 ^ k := by omega
        have h2 : (n + 2) - (n + 2) / 2 ≤ 2 ^ k := by omega
        have := ih _ h1
        have := ih _ h2
        omega

/-- Height is `O(log)`: `hgt L ≤ log₂ L + 1`. -/
lemma hgt_le_log (L : ℕ) : hgt L ≤ Nat.log 2 L + 1 :=
  hgt_le _ L (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) L))

/-- Max depth over a 7-tuple of circuits. -/
def tupDepth {N : ℕ} (T : Fin 7 → BCircuit N) : ℕ := Finset.univ.sup (fun j => (T j).depth)

lemma le_tupDepth {N : ℕ} (T : Fin 7 → BCircuit N) (j : Fin 7) : (T j).depth ≤ tupDepth T :=
  Finset.le_sup (f := fun j => (T j).depth) (Finset.mem_univ j)

/-- Depth of one multiply block: a CONSTANT (independent of `N`, since `multCirc` is closed). -/
noncomputable def d0 : ℕ := Finset.univ.sup (fun j : Fin 7 => (multCirc j).depth)

lemma multCirc_depth_le (j : Fin 7) : (multCirc j).depth ≤ d0 :=
  Finset.le_sup (f := fun j : Fin 7 => (multCirc j).depth) (Finset.mem_univ j)

/-- A multiply block adds `≤ d0` depth over the deeper of its two argument tuples. -/
lemma multBlock_tupDepth {N : ℕ} (A B : Fin 7 → BCircuit N) :
    tupDepth (multBlock A B) ≤ d0 + max (tupDepth A) (tupDepth B) := by
  apply Finset.sup_le
  intro j _
  rw [multBlock]
  refine le_trans (BCircuit.subst_depth_le (multCirc j) (pair14 A B)
    (max (tupDepth A) (tupDepth B)) ?_) ?_
  · intro i
    simp only [pair14]
    split
    · exact le_trans (le_tupDepth A _) (le_max_left _ _)
    · exact le_trans (le_tupDepth B _) (le_max_right _ _)
  · exact Nat.add_le_add_right (multCirc_depth_le j) _

/-- **Balanced fold depth bound**: a tree over `leaves` (all of tuple-depth `≤ D`, base too) has
tuple-depth `≤ D + d0 · hgt(#leaves)`. Proved by `treeFold.induct`; the height recursion matches
`hgt` by definition, so the step is exact. -/
lemma treeFold_tupDepth {N : ℕ} (base : Fin 7 → BCircuit N) (D : ℕ) (hbase : tupDepth base ≤ D) :
    ∀ leaves : List (Fin 7 → BCircuit N), (∀ A ∈ leaves, tupDepth A ≤ D) →
      tupDepth (treeFold multBlock base leaves) ≤ D + d0 * hgt leaves.length := by
  intro leaves
  induction leaves using treeFold.induct with
  | case1 => intro _; simpa [treeFold, hgt] using hbase
  | case2 a => intro h; simpa [treeFold, hgt] using h a (by simp)
  | case3 a b rest ih1 ih2 =>
      intro h
      set L := (a :: b :: rest).length with hLdef
      have hL2 : 2 ≤ L := by simp only [hLdef, List.length_cons]; omega
      have hle1 := ih1 (fun A hA => h A (List.mem_of_mem_take hA))
      have hle2 := ih2 (fun A hA => h A (List.mem_of_mem_drop hA))
      have e1 : ((a :: b :: rest).take (L / 2)).length = L / 2 := by
        rw [List.length_take]; omega
      have e2 : ((a :: b :: rest).drop (L / 2)).length = L - L / 2 := by
        rw [List.length_drop]
      rw [e1] at hle1; rw [e2] at hle2
      rw [treeFold]
      have hmax : max (tupDepth (treeFold multBlock base ((a :: b :: rest).take (L / 2))))
          (tupDepth (treeFold multBlock base ((a :: b :: rest).drop (L / 2))))
          ≤ D + d0 * max (hgt (L / 2)) (hgt (L - L / 2)) := by
        apply max_le
        · refine le_trans hle1 ?_; gcongr; exact le_max_left _ _
        · refine le_trans hle2 ?_; gcongr; exact le_max_right _ _
      calc tupDepth (multBlock (treeFold multBlock base ((a :: b :: rest).take (L / 2)))
                (treeFold multBlock base ((a :: b :: rest).drop (L / 2))))
          ≤ d0 + max (tupDepth (treeFold multBlock base ((a :: b :: rest).take (L / 2))))
              (tupDepth (treeFold multBlock base ((a :: b :: rest).drop (L / 2)))) :=
            multBlock_tupDepth _ _
        _ ≤ d0 + (D + d0 * max (hgt (L / 2)) (hgt (L - L / 2))) := Nat.add_le_add_left hmax d0
        _ = D + d0 * hgt L := by rw [hgt_ge2 hL2]; ring

lemma tupDepth_baseCirc_le {N : ℕ} : tupDepth (baseCirc : Fin 7 → BCircuit N) ≤ d0 := by
  apply Finset.sup_le; intro j _; simp [baseCirc]

lemma tupDepth_rawLetterCirc {N : ℕ} (ℓ : Fin (N / 7)) :
    tupDepth (rawLetterCirc ℓ : Fin 7 → BCircuit N) = 0 := by
  apply Nat.le_zero.mp; apply Finset.sup_le; intro j _; simp [rawLetterCirc]

lemma tupDepth_baseCirc_zero {N : ℕ} : tupDepth (baseCirc : Fin 7 → BCircuit N) = 0 := by
  apply Nat.le_zero.mp; apply Finset.sup_le; intro j _; simp [baseCirc]

lemma tupDepth_leafCirc_le {N : ℕ} (ℓ : Fin (N / 7)) :
    tupDepth (leafCirc ℓ : Fin 7 → BCircuit N) ≤ d0 := by
  rw [leafCirc]
  refine le_trans (multBlock_tupDepth _ _) ?_
  rw [tupDepth_rawLetterCirc, tupDepth_baseCirc_zero]; simp

lemma tupDepth_wordCirc_le {N : ℕ} : tupDepth (wordCirc N) ≤ d0 + d0 * hgt (N / 7) := by
  have h := treeFold_tupDepth baseCirc d0 tupDepth_baseCirc_le
    (List.ofFn (fun ℓ : Fin (N / 7) => leafCirc ℓ))
    (by intro A hA; rw [List.mem_ofFn] at hA; obtain ⟨ℓ, rfl⟩ := hA; exact tupDepth_leafCirc_le ℓ)
  rwa [List.length_ofFn, ← wordCirc] at h

/-- A right-fold `AND` chain has depth `≤ maxdepth + length`. -/
lemma bigAnd_depth_le {N : ℕ} (l : List (BCircuit N)) (D : ℕ) (h : ∀ c ∈ l, c.depth ≤ D) :
    (BCircuit.bigAnd l).depth ≤ D + l.length := by
  induction l with
  | nil => simp [BCircuit.bigAnd]
  | cons c cs ih =>
      simp only [BCircuit.bigAnd, BCircuit.depth, List.length_cons]
      have h1 : c.depth ≤ D := h c (by simp)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
      omega

/-- The compare-and-`bigAnd` layer adds `≤ 8` depth over the word tree. -/
lemma fullCirc_depth_le {N : ℕ} : (fullCirc N).depth ≤ tupDepth (wordCirc N) + 8 := by
  rw [fullCirc, compareEnc]
  refine le_trans (bigAnd_depth_le _ (tupDepth (wordCirc N) + 1) ?_) ?_
  · intro c hc
    rw [List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    split
    · exact le_trans (le_tupDepth _ j) (Nat.le_succ _)
    · simp only [BCircuit.depth]
      exact Nat.add_le_add_right (le_tupDepth _ j) 1
  · rw [List.length_ofFn]

/-- **`O(log)` depth**: the full word circuit has depth `≤ (2·d0+8)·(log₂ N + 1)`. -/
lemma fullCirc_depth_bound {N : ℕ} : (fullCirc N).depth ≤ (2 * d0 + 8) * (Nat.log 2 N + 1) := by
  have h2 : tupDepth (wordCirc N) ≤ d0 + d0 * hgt (N / 7) := tupDepth_wordCirc_le
  have h3 : hgt (N / 7) ≤ Nat.log 2 N + 1 := by
    refine le_trans (hgt_le_log (N / 7)) ?_
    have : Nat.log 2 (N / 7) ≤ Nat.log 2 N := Nat.log_mono_right (Nat.div_le_self N 7)
    omega
  set ell := Nat.log 2 N + 1 with hell
  have hell1 : 1 ≤ ell := by omega
  have hd : d0 * hgt (N / 7) ≤ d0 * ell := Nat.mul_le_mul_left d0 h3
  have goal2 : d0 + d0 * ell + 8 ≤ (2 * d0 + 8) * ell := by nlinarith [hell1]
  calc (fullCirc N).depth ≤ tupDepth (wordCirc N) + 8 := fullCirc_depth_le
    _ ≤ (d0 + d0 * hgt (N / 7)) + 8 := by omega
    _ ≤ (d0 + d0 * ell) + 8 := by omega
    _ ≤ (2 * d0 + 8) * ell := goal2

/-! ### Size and the polynomial bound -/

/-- Max node-size over a 7-tuple of circuits. -/
def tupMaxSize {N : ℕ} (T : Fin 7 → BCircuit N) : ℕ := Finset.univ.sup (fun j => (T j).size)

lemma le_tupMaxSize {N : ℕ} (T : Fin 7 → BCircuit N) (j : Fin 7) : (T j).size ≤ tupMaxSize T :=
  Finset.le_sup (f := fun j => (T j).size) (Finset.mem_univ j)

lemma one_le_tupMaxSize {N : ℕ} (T : Fin 7 → BCircuit N) : 1 ≤ tupMaxSize T :=
  le_trans (BCircuit.size_pos (T 0)) (le_tupMaxSize T 0)

/-- Node-size of one multiply block: a CONSTANT. -/
noncomputable def s0 : ℕ := Finset.univ.sup (fun j : Fin 7 => (multCirc j).size)

lemma multCirc_size_le (j : Fin 7) : (multCirc j).size ≤ s0 :=
  Finset.le_sup (f := fun j : Fin 7 => (multCirc j).size) (Finset.mem_univ j)

lemma one_le_s0 : 1 ≤ s0 := le_trans (BCircuit.size_pos (multCirc 0)) (multCirc_size_le 0)

/-- A multiply block multiplies size by `≤ s0`. -/
lemma multBlock_tupMaxSize {N : ℕ} (A B : Fin 7 → BCircuit N) :
    tupMaxSize (multBlock A B) ≤ s0 * max (tupMaxSize A) (tupMaxSize B) := by
  apply Finset.sup_le
  intro j _
  rw [multBlock]
  refine le_trans (BCircuit.subst_size_le (multCirc j) (pair14 A B)
    (max (tupMaxSize A) (tupMaxSize B)) ?_ ?_) ?_
  · exact le_trans (one_le_tupMaxSize A) (le_max_left _ _)
  · intro i
    simp only [pair14]
    split
    · exact le_trans (le_tupMaxSize A _) (le_max_left _ _)
    · exact le_trans (le_tupMaxSize B _) (le_max_right _ _)
  · exact Nat.mul_le_mul_right _ (multCirc_size_le j)

/-- **Balanced fold size bound**: `s0^height` growth. -/
lemma treeFold_tupMaxSize {N : ℕ} (base : Fin 7 → BCircuit N) (M : ℕ)
    (hbase : tupMaxSize base ≤ M) :
    ∀ leaves : List (Fin 7 → BCircuit N), (∀ A ∈ leaves, tupMaxSize A ≤ M) →
      tupMaxSize (treeFold multBlock base leaves) ≤ M * s0 ^ hgt leaves.length := by
  intro leaves
  induction leaves using treeFold.induct with
  | case1 => intro _; simpa [treeFold, hgt] using hbase
  | case2 a => intro h; simpa [treeFold, hgt] using h a (by simp)
  | case3 a b rest ih1 ih2 =>
      intro h
      set L := (a :: b :: rest).length with hLdef
      have hL2 : 2 ≤ L := by simp only [hLdef, List.length_cons]; omega
      have hle1 := ih1 (fun A hA => h A (List.mem_of_mem_take hA))
      have hle2 := ih2 (fun A hA => h A (List.mem_of_mem_drop hA))
      have e1 : ((a :: b :: rest).take (L / 2)).length = L / 2 := by rw [List.length_take]; omega
      have e2 : ((a :: b :: rest).drop (L / 2)).length = L - L / 2 := by rw [List.length_drop]
      rw [e1] at hle1; rw [e2] at hle2
      rw [treeFold]
      set s := hgt (L / 2)
      set t := hgt (L - L / 2)
      have hmono : max (M * s0 ^ s) (M * s0 ^ t) ≤ M * s0 ^ max s t := by
        apply max_le
        · exact Nat.mul_le_mul_left M (Nat.pow_le_pow_right one_le_s0 (le_max_left s t))
        · exact Nat.mul_le_mul_left M (Nat.pow_le_pow_right one_le_s0 (le_max_right s t))
      calc tupMaxSize (multBlock (treeFold multBlock base ((a :: b :: rest).take (L / 2)))
                (treeFold multBlock base ((a :: b :: rest).drop (L / 2))))
          ≤ s0 * max (tupMaxSize (treeFold multBlock base ((a :: b :: rest).take (L / 2))))
              (tupMaxSize (treeFold multBlock base ((a :: b :: rest).drop (L / 2)))) :=
            multBlock_tupMaxSize _ _
        _ ≤ s0 * max (M * s0 ^ s) (M * s0 ^ t) :=
            Nat.mul_le_mul_left s0 (max_le_max hle1 hle2)
        _ ≤ s0 * (M * s0 ^ max s t) := Nat.mul_le_mul_left s0 hmono
        _ = M * s0 ^ hgt L := by rw [hgt_ge2 hL2, pow_add, pow_one]; ring

lemma tupMaxSize_rawLetterCirc {N : ℕ} (ℓ : Fin (N / 7)) :
    tupMaxSize (rawLetterCirc ℓ : Fin 7 → BCircuit N) = 1 := by
  apply le_antisymm
  · apply Finset.sup_le; intro j _; simp [rawLetterCirc]
  · exact one_le_tupMaxSize _

lemma tupMaxSize_baseCirc {N : ℕ} : tupMaxSize (baseCirc : Fin 7 → BCircuit N) = 1 := by
  apply le_antisymm
  · apply Finset.sup_le; intro j _; simp [baseCirc]
  · exact one_le_tupMaxSize _

lemma tupMaxSize_leafCirc_le {N : ℕ} (ℓ : Fin (N / 7)) :
    tupMaxSize (leafCirc ℓ : Fin 7 → BCircuit N) ≤ s0 := by
  rw [leafCirc]
  refine le_trans (multBlock_tupMaxSize _ _) ?_
  rw [tupMaxSize_rawLetterCirc, tupMaxSize_baseCirc]; simp

lemma tupMaxSize_wordCirc_le {N : ℕ} : tupMaxSize (wordCirc N) ≤ s0 * s0 ^ hgt (N / 7) := by
  have h := treeFold_tupMaxSize baseCirc s0
    (le_trans (le_of_eq tupMaxSize_baseCirc) one_le_s0)
    (List.ofFn (fun ℓ : Fin (N / 7) => leafCirc ℓ))
    (by intro A hA; rw [List.mem_ofFn] at hA; obtain ⟨ℓ, rfl⟩ := hA
        exact tupMaxSize_leafCirc_le ℓ)
  rwa [List.length_ofFn, ← wordCirc] at h

/-- A right-fold `AND` chain has size `≤ (D+1)·length + 1`. -/
lemma bigAnd_size_le {N : ℕ} (l : List (BCircuit N)) (D : ℕ) (h : ∀ c ∈ l, c.size ≤ D) :
    (BCircuit.bigAnd l).size ≤ (D + 1) * l.length + 1 := by
  induction l with
  | nil => simp [BCircuit.bigAnd]
  | cons c cs ih =>
      simp only [BCircuit.bigAnd, BCircuit.size, List.length_cons]
      have h1 : c.size ≤ D := h c (by simp)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
      calc c.size + (BCircuit.bigAnd cs).size + 1
          ≤ D + ((D + 1) * cs.length + 1) + 1 := by omega
        _ = (D + 1) * (cs.length + 1) + 1 := by ring

/-- The compare-and-`bigAnd` layer: size `≤ (tupMaxSize + 2)·7 + 1`. -/
lemma fullCirc_size_le {N : ℕ} :
    (fullCirc N).size ≤ (tupMaxSize (wordCirc N) + 2) * 7 + 1 := by
  rw [fullCirc, compareEnc]
  refine le_trans (bigAnd_size_le _ (tupMaxSize (wordCirc N) + 1) ?_) ?_
  · intro c hc
    rw [List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    split
    · exact le_trans (le_tupMaxSize _ j) (Nat.le_succ _)
    · simp only [BCircuit.size]
      exact Nat.add_le_add_right (le_tupMaxSize _ j) 1
  · rw [List.length_ofFn]

/-- `s0^{log₂ N} ≤ N^{log₂ s0 + 1}` — the crossing identity that makes `s0^height` polynomial. -/
lemma s0_pow_log_le {N : ℕ} (hN : N ≠ 0) :
    s0 ^ Nat.log 2 N ≤ N ^ (Nat.log 2 s0 + 1) := by
  set k := Nat.log 2 s0 + 1 with hk
  have hs0 : s0 ≤ 2 ^ k := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) s0)
  calc s0 ^ Nat.log 2 N ≤ (2 ^ k) ^ Nat.log 2 N := Nat.pow_le_pow_left hs0 _
    _ = (2 ^ Nat.log 2 N) ^ k := by
        rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ N ^ k := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hN) k

/-- **Polynomial size**: `s0^{hgt(N/7)+1} ≤ s0² · N^{log₂ s0 + 1}` for `N ≥ 1`. -/
lemma s0_pow_hgt_le {N : ℕ} (hN : 0 < N) :
    s0 * s0 ^ hgt (N / 7) ≤ s0 * s0 * N ^ (Nat.log 2 s0 + 1) := by
  have h3 : hgt (N / 7) ≤ Nat.log 2 N + 1 := by
    refine le_trans (hgt_le_log (N / 7)) ?_
    have : Nat.log 2 (N / 7) ≤ Nat.log 2 N := Nat.log_mono_right (Nat.div_le_self N 7)
    omega
  calc s0 * s0 ^ hgt (N / 7)
      ≤ s0 * s0 ^ (Nat.log 2 N + 1) :=
        Nat.mul_le_mul_left s0 (Nat.pow_le_pow_right one_le_s0 h3)
    _ = s0 * s0 * s0 ^ Nat.log 2 N := by rw [pow_succ]; ring
    _ ≤ s0 * s0 * N ^ (Nat.log 2 s0 + 1) :=
        Nat.mul_le_mul_left (s0 * s0) (s0_pow_log_le (by omega))

/-- **`O(n)`-polynomial size**: the full word circuit has size `≤ (7·s0²+15)·N^{log₂ s0+1}`. -/
lemma fullCirc_size_bound {N : ℕ} (hN : 0 < N) :
    (fullCirc N).size ≤ (7 * s0 * s0 + 15) * N ^ (Nat.log 2 s0 + 1) := by
  set k := Nat.log 2 s0 + 1 with hk
  have ht : tupMaxSize (wordCirc N) ≤ s0 * s0 * N ^ k :=
    le_trans tupMaxSize_wordCirc_le (s0_pow_hgt_le hN)
  have hNk : 1 ≤ N ^ k := Nat.one_le_pow _ _ hN
  calc (fullCirc N).size ≤ (tupMaxSize (wordCirc N) + 2) * 7 + 1 := fullCirc_size_le
    _ ≤ (s0 * s0 * N ^ k + 2) * 7 + 1 := by gcongr
    _ ≤ (7 * s0 * s0 + 15) * N ^ k := by nlinarith [hNk]

/-! ### The block's goal: `WordS5 ∈ NC1` -/

/-- **M5c — the easy direction, assembled.** The concrete 7-bit-encoded S5 word family is in
`NC1`: computed by fan-in-2 Boolean circuits of depth `O(log N)` and polynomial size. This is
the mechanized "easy direction" of Barrington's bridge over the very family the Allender–Koucky
`MissingLemma` targets. -/
theorem wordS5_mem_NC1 : InNC1 wordS5Bits := by
  refine ⟨max (2 * d0 + 8) (7 * s0 * s0 + 15), Nat.log 2 s0 + 1, ?_⟩
  intro N hN
  refine ⟨fullCirc N, fun x => fullCirc_eval x, ?_, ?_⟩
  · refine le_trans fullCirc_depth_bound ?_
    gcongr
    exact le_max_left _ _
  · refine le_trans (fullCirc_size_bound hN) ?_
    gcongr
    exact le_max_right _ _

/-- The honest instantiation of the (parameterised) Allender–Koucky `MissingLemma` at this
concrete family. `wordS5_mem_NC1` discharges the *easy* half (membership in `NC1`); this `Prop`
names the hard, open half (the `n^{1+ε}` threshold-wire lower bound) — NOT proved. -/
def wordS5_MissingLemma : Prop := ThresholdCircuits.MissingLemma wordS5Bits

end NC1
