import Playground.ThresholdDynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Threshold circuits and the TC0-vs-NC1 attack kernel (step 2)

This module makes Lean formally *hold the hole* in the `TC0` vs `NC1` question: it supplies
the definitions (threshold gate / circuit / depth / wire-size / `InTC0`) and the named
statement objects (the S5 word problem, the Allender-Koucky separation criterion, and the
single missing combinatorial lemma) over exactly the `S₅`-iterated-product vocabulary that
the `Barrington/` development already owns. It proves only *baby* facts — that the
definitions are workable — and states, but does **not** attempt, `TC0 ⊆ NC1` or any lower
bound. See `paper/notes/attack-kernel-and-harmony.md` §2 and `OPEN_PROBLEMS.md` §2.1.

## Design provenance (A4's mechanization-ready signatures)

* **Gate primitive = `netStep`.** A threshold gate `Thrᵥ,θ(y) = [∑ᵢ wᵢ·⟦yᵢ⟧ ≥ θ]` is exactly
  one coordinate of the synchronous threshold update `VectorLogic.netStep` already mechanized
  in `ThresholdDynamics.lean` (ties fire at `≥`, matching that file's convention). We keep the
  circuit's evaluation `Bool`-valued and integer-weighted (the paper's `Thr` formula), and
  record the identification with `netStep` as `thrEval_eq_netStep` rather than redefining the
  threshold rule.
* **`TCircuit` mirrors `Barrington/Circuit.lean`.** Same inductive shape, so `InTC0`, `InNC1`,
  `InPBP5` sit in one signature family and the `TC0 ⊆ NC1` containment (deferred) is a plain
  `→` between predicates.

## Contents

* **Definitions.** `weightedSum`, `thrEval` (the gate); `TCircuit`, `TCircuit.eval`,
  `TCircuit.depth`, `TCircuit.wires`; `BoolFamily`, `InTC0` (Definition 2.1: constant depth,
  polynomial wires).
* **Statement objects (Props/families, not theorems).** `WordS5` (the NC1-complete S5 word
  problem, S5-native); `AK_criterion` (Cor 12.1 — an `n^{1+ε}` wire lower bound with `ε`
  independent of depth); `MissingLemma` (§2.4 — `AK_criterion` at the S5 word problem: the
  whole separation, concentrated). None is proved; each is the open content, named.
* **Baby theorems (proved, zero `sorry`).** constant functions and single threshold gates are
  depth-1; a gate adds one level of depth over its children (`depth_thr`, `depth_thr_le`) and
  its fan-in to the wire count (`wires_thr`); `NOT`, `AND`, `OR` are realizable as threshold
  gates (`notGate`/`andGate`/`orGate` with their `eval` equations).

Zero `sorry`. Nothing here proves or assumes any separation or containment.
-/

set_option autoImplicit false

namespace ThresholdCircuits

open scoped BigOperators Matrix

/-! ## 1. The threshold gate primitive -/

/-- A Boolean as an integer coefficient (`true ↦ 1`, `false ↦ 0`). -/
def boolToInt (b : Bool) : ℤ := if b then 1 else 0

@[simp] lemma boolToInt_true : boolToInt true = 1 := rfl
@[simp] lemma boolToInt_false : boolToInt false = 0 := rfl

/-- The weighted input sum `∑ᵢ wᵢ·⟦yᵢ⟧` of a fan-in-`k` gate. -/
def weightedSum {k : ℕ} (w : Fin k → ℤ) (y : Fin k → Bool) : ℤ :=
  ∑ i, w i * boolToInt (y i)

/-- The threshold gate `Thrᵥ,θ(y) = [∑ᵢ wᵢ·⟦yᵢ⟧ ≥ θ]` with integer weights `w`, integer
threshold `θ`, on Boolean inputs `y`. Ties fire (`≥`), matching `netStep`. `MAJORITY` is the
case `w ≡ 1`, `θ = ⌈k/2⌉`. -/
def thrEval {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (y : Fin k → Bool) : Bool :=
  decide (θ ≤ weightedSum w y)

lemma thrEval_eq_true_iff {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (y : Fin k → Bool) :
    thrEval w θ y = true ↔ θ ≤ weightedSum w y := by
  simp [thrEval]

/-- **The gate is one coordinate of `netStep`.** Embedding the integer weights and threshold
into `ℝ` (row `i` of the weight matrix is `w`, threshold `θ`, Boolean inputs as `0/1`), the
gate `thrEval w θ y` fires iff the `i`-th coordinate of the synchronous threshold update
`VectorLogic.netStep` fires. This is the precise sense in which the network primitive already
mechanized in `ThresholdDynamics.lean` *is* the threshold gate. -/
lemma thrEval_eq_netStep {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (y : Fin k → Bool) (i : Fin k) :
    thrEval w θ y = true ↔
      VectorLogic.netStep (Matrix.of fun _ j => (w j : ℝ)) (fun _ => (θ : ℝ))
        (fun j => ((boolToInt (y j) : ℤ) : ℝ)) i = 1 := by
  set W : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ j => (w j : ℝ) with hW
  set θr : Fin k → ℝ := fun _ => (θ : ℝ) with hθr
  set xr : Fin k → ℝ := fun j => ((boolToInt (y j) : ℤ) : ℝ) with hxr
  have hsum : (W *ᵥ xr) i = ((weightedSum w y : ℤ) : ℝ) := by
    simp only [hW, hxr, weightedSum, Matrix.mulVec, dotProduct, Matrix.of_apply]
    push_cast
    rfl
  have hstep : VectorLogic.netStep W θr xr i
      = if (θ : ℝ) ≤ ((weightedSum w y : ℤ) : ℝ) then (1 : ℝ) else 0 := by
    simp only [VectorLogic.netStep, hθr, hsum]
  rw [thrEval_eq_true_iff, hstep, ← Int.cast_le (R := ℝ)]
  by_cases h : (θ : ℝ) ≤ ((weightedSum w y : ℤ) : ℝ) <;> simp [h]

/-! ## 2. Threshold circuits: `TCircuit`, `eval`, `depth`, `wires`

Nested inductive mirroring `Barrington/Circuit.lean`; unbounded fan-in (needed for
`MAJORITY`). -/

/-- A threshold circuit over `n` Boolean inputs: an input wire, or a threshold gate with
integer weights, integer threshold, and a fan-in of sub-circuits. -/
inductive TCircuit (n : ℕ) : Type
  | input : Fin n → TCircuit n
  | thr : (k : ℕ) → (Fin k → ℤ) → ℤ → (Fin k → TCircuit n) → TCircuit n

/-- Evaluate a threshold circuit on a Boolean input assignment. Gate semantics is `thrEval`
(= a `netStep` coordinate). -/
def TCircuit.eval {n : ℕ} : TCircuit n → (Fin n → Bool) → Bool
  | .input i, x => x i
  | .thr _ w θ c, x => thrEval w θ (fun j => (c j).eval x)

/-- Circuit depth: the longest path of gates (an input has depth `0`; a gate adds one level
above the deepest child). -/
def TCircuit.depth {n : ℕ} : TCircuit n → ℕ
  | .input _ => 0
  | .thr _ _ _ c => (Finset.univ.sup fun j => (c j).depth) + 1

/-- Circuit size measured in wires: the sum of gate fan-ins (matching the AK/Chen-Tell
wire-lower-bound literature). -/
def TCircuit.wires {n : ℕ} : TCircuit n → ℕ
  | .input _ => 0
  | .thr k _ _ c => k + ∑ j, (c j).wires

@[simp] lemma eval_input {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (TCircuit.input i).eval x = x i := rfl

@[simp] lemma eval_thr {n k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (c : Fin k → TCircuit n)
    (x : Fin n → Bool) :
    (TCircuit.thr k w θ c).eval x = thrEval w θ (fun j => (c j).eval x) := rfl

@[simp] lemma depth_input {n : ℕ} (i : Fin n) : (TCircuit.input i).depth = 0 := rfl

lemma depth_thr {n k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (c : Fin k → TCircuit n) :
    (TCircuit.thr k w θ c).depth = (Finset.univ.sup fun j => (c j).depth) + 1 := rfl

@[simp] lemma wires_input {n : ℕ} (i : Fin n) : (TCircuit.input i).wires = 0 := rfl

lemma wires_thr {n k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (c : Fin k → TCircuit n) :
    (TCircuit.thr k w θ c).wires = k + ∑ j, (c j).wires := rfl

/-! ## 3. TC0 and Boolean-function families -/

/-- A non-uniform Boolean-function family: one function per input length. -/
abbrev BoolFamily : Type := (n : ℕ) → (Fin n → Bool) → Bool

/-- **Definition 2.1 (TC0, non-uniform).** A family is in `TC0` if it is computed by threshold
circuits of *constant depth* `d` and *polynomial wires* `c·nᵏ`. Parallels `InNC1`/`InPBP5` in
the `Barrington/` development, so the (deferred) `TC0 ⊆ NC1` containment is a plain `→`. -/
def InTC0 (F : BoolFamily) : Prop :=
  ∃ d c k : ℕ, ∀ n, 0 < n → ∃ C : TCircuit n,
    (∀ x, C.eval x = F n x) ∧ C.depth ≤ d ∧ C.wires ≤ c * n ^ k

/-! ## 4. Statement objects (the open content — stated, not proved)

Each object below is a definition, not a theorem: it *names* a piece of the open problem. No
proof of any separation or containment is attempted or assumed. -/

open Equiv

/-- **The S5 word problem** (`WordS5`, NC1-complete). Input: a length-`n` word of `S₅` letters.
Accept iff the ordered product equals a fixed 5-cycle `γ` (e.g. `(0 1 2 3 4)`). Under the
Barrington matmul bridge `WordS5 γ n w = [ (∏ᵢ permMatrixHom wᵢ) = permMatrixHom γ ]`: deciding
whether an unbounded-length iterated `5×5` permutation-matrix product equals a designated
matrix. This is the S5-native statement object; its binary encoding (7 bits per letter,
`120 ≤ 2⁷`) yields the `BoolFamily` that `AK_criterion`/`MissingLemma` speak about. -/
def WordS5 (γ : Perm (Fin 5)) (n : ℕ) (w : Fin n → Perm (Fin 5)) : Bool :=
  decide ((List.ofFn w).prod = γ)

/-- **The Allender-Koucky separation criterion (Cor 12.1), as a named `Prop`.** `F` requires,
for some `ε > 0` *independent of depth*, more than `c·n^{1+ε}` wires at every constant depth
`d` on all large inputs. AK Cor 12.1: if this holds for the NC1-complete `W5-STCONN`/`WS5`
family then `TC0 ≠ NC1`. NOT proved — this is the hypothesis one would discharge. The gap from
the known Impagliazzo-Paturi-Saks bound (`n^{1+c^{-d}}`, `ε` decaying with `d`) to this
depth-independent `ε` is the entire open content. -/
def AK_criterion (F : BoolFamily) : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ∀ d c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ¬ ∃ C : TCircuit n, (∀ x, C.eval x = F n x) ∧ C.depth ≤ d ∧
      (C.wires : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ (1 + (ε : ℝ))

/-- **The Missing Lemma (§2.4): the whole separation, concentrated.** `AK_criterion`
instantiated at (a binary encoding of) the S5 word problem. Establishing this single finite
combinatorial claim — an `n^{1+ε}` threshold-wire lower bound for `WordS5`, with `ε`
independent of depth — would give `TC0 ≠ NC1` via the AK chain (Prop 4 → Thm 11 → Cor 12.1).
NOT proved: this `Prop` *is* the open problem. The parameter `wordS5Bits` is the encoded
`BoolFamily`; the 7-bits-per-letter layout is orthogonal plumbing, deferred. -/
def MissingLemma (wordS5Bits : BoolFamily) : Prop := AK_criterion wordS5Bits

/-! ## 5. Baby theorems (definitions are workable; all proved) -/

/-- A gate adds exactly one level of depth over its deepest child. -/
lemma depth_thr_le {n k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (c : Fin k → TCircuit n) (D : ℕ)
    (h : ∀ j, (c j).depth ≤ D) : (TCircuit.thr k w θ c).depth ≤ D + 1 := by
  rw [depth_thr]
  exact Nat.add_le_add_right (Finset.sup_le fun j _ => h j) 1

/-- A threshold gate all of whose inputs are input wires has depth `1` (the single-gate case:
a lone `netStep` gate is depth-1). -/
lemma depth_gate_of_inputs {n k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (idx : Fin k → Fin n) :
    (TCircuit.thr k w θ (fun j => TCircuit.input (idx j))).depth = 1 := by
  rw [depth_thr]
  have : (Finset.univ.sup fun j => (TCircuit.input (idx j)).depth) = 0 :=
    le_antisymm (Finset.sup_le fun _ _ => le_refl 0) (Nat.zero_le _)
  rw [this]

/-! ### Constant functions are depth-1 -/

/-- The constant gate: a fan-in-`0` threshold gate. `θ = 0` fires on the empty sum (`⊥`),
`θ = 1` never does. -/
def constGate (n : ℕ) (b : Bool) : TCircuit n :=
  TCircuit.thr 0 Fin.elim0 (if b then 0 else 1) Fin.elim0

@[simp] lemma constGate_eval {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    (constGate n b).eval x = b := by
  cases b <;> simp [constGate, thrEval, weightedSum]

lemma constGate_depth {n : ℕ} (b : Bool) : (constGate n b).depth = 1 := by
  rw [constGate, depth_thr]
  simp

lemma constGate_wires {n : ℕ} (b : Bool) : (constGate n b).wires = 0 := by
  rw [constGate, wires_thr]; simp

/-! ### NOT, AND, OR are threshold gates -/

/-- `NOT a`: fan-in-1 gate with weight `-1`, threshold `0`. Fires iff `⟦a⟧ ≤ 0`, i.e. `a` is
false. -/
def notGate {n : ℕ} (a : TCircuit n) : TCircuit n :=
  TCircuit.thr 1 (fun _ => -1) 0 (fun _ => a)

/-- `AND a b`: fan-in-2 gate with weights `1,1`, threshold `2`. Fires iff `⟦a⟧+⟦b⟧ ≥ 2`. -/
def andGate {n : ℕ} (a b : TCircuit n) : TCircuit n :=
  TCircuit.thr 2 (fun _ => 1) 2 ![a, b]

/-- `OR a b`: fan-in-2 gate with weights `1,1`, threshold `1`. Fires iff `⟦a⟧+⟦b⟧ ≥ 1`. -/
def orGate {n : ℕ} (a b : TCircuit n) : TCircuit n :=
  TCircuit.thr 2 (fun _ => 1) 1 ![a, b]

@[simp] lemma notGate_eval {n : ℕ} (a : TCircuit n) (x : Fin n → Bool) :
    (notGate a).eval x = !(a.eval x) := by
  simp only [notGate, eval_thr, thrEval, weightedSum, Fin.sum_univ_one]
  cases a.eval x <;> simp [boolToInt]

@[simp] lemma andGate_eval {n : ℕ} (a b : TCircuit n) (x : Fin n → Bool) :
    (andGate a b).eval x = (a.eval x && b.eval x) := by
  simp only [andGate, eval_thr, thrEval, weightedSum, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval x <;> cases b.eval x <;> simp [boolToInt]

@[simp] lemma orGate_eval {n : ℕ} (a b : TCircuit n) (x : Fin n → Bool) :
    (orGate a b).eval x = (a.eval x || b.eval x) := by
  simp only [orGate, eval_thr, thrEval, weightedSum, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval x <;> cases b.eval x <;> simp [boolToInt]

/-- `NOT` adds one level of depth. -/
lemma notGate_depth {n : ℕ} (a : TCircuit n) : (notGate a).depth = a.depth + 1 := by
  rw [notGate, depth_thr]
  simp

/-- `AND` sits one level above its two arguments. -/
lemma andGate_depth_le {n : ℕ} (a b : TCircuit n) (D : ℕ) (ha : a.depth ≤ D) (hb : b.depth ≤ D) :
    (andGate a b).depth ≤ D + 1 :=
  depth_thr_le _ _ _ D fun j => by fin_cases j <;> simp_all

/-- `OR` sits one level above its two arguments. -/
lemma orGate_depth_le {n : ℕ} (a b : TCircuit n) (D : ℕ) (ha : a.depth ≤ D) (hb : b.depth ≤ D) :
    (orGate a b).depth ≤ D + 1 :=
  depth_thr_le _ _ _ D fun j => by fin_cases j <;> simp_all

end ThresholdCircuits
