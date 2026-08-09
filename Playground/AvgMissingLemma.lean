/-
# AvgMissingLemma — the average-case Missing Lemma and its trivial direction

Ledger thread **A023 §1** ("Q1-mix made precise"). This file states the *average-case*
Missing Lemma (`AvgMissingLemma_L`) as a Lean object over the existing statement objects
(`ThresholdLayered.LCircuit`, `ThresholdLayered.AK_criterion_L`, `NC1.wordS5Bits`), and
machine-checks the **trivial direction**

    AvgMissingLemma_L → MissingLemma_L    ("an exact circuit is a perfect distinguisher").

This extends the machine-checked kernel `AKKernel.missingLemma_implies_TC0L_ne_NC1`
(`MissingLemma_L → TC0 ≠ NC1`): composing the two, *any future average-case advantage
bound* feeds the separation.

## The mathematical content (A023 §1)

Fix the 5-cycle `γ = NC1.γ` used by `NC1.wordS5Bits`. At bit-length `n` a circuit reads
`L = n / 7` letters (7 bits each, `NC1.enc`). For `α ∈ S₅` let the **fiber** be the finite
set of `L`-letter words with ordered product `α`:

    fiber n α = { w : Fin (n/7) → S₅ | (List.ofFn w).prod = α }   (a `Finset`).

The two relevant fibers are `α = γ` and `α = 1`. A single-output layered circuit `C`
*distinguishes* `D_γ` from `D_id` with advantage

    adv C = | Pr[C accepts | D_γ] − Pr[C accepts | D_id] |
          = | (#accepted in fiber γ)/|fiber γ|  −  (#accepted in fiber 1)/|fiber 1| |.

## The formulation choice for `adv` (documented, as requested)

We take the **literal two-conditional-probability form** above (`adv`, over `ℚ`), i.e. the
difference of the two accept-probabilities, each a `Finset.card` ratio — NOT the single-
denominator counting form `|#γ − #id| / |S₅|^{L-1}`. Reason: it is the shortest correct
route to the only fact the trivial direction needs, `adv C = 1` for a perfect distinguisher.
With this form that proof consumes only the **nonemptiness of `fiber γ`** (one explicit
witness word — all letters `1` except the last `= γ`), because for a distinguisher the
`D_γ` term is `|fiber γ|/|fiber γ| = 1` and the `D_id` term is `0/|fiber 1| = 0`
(and `0/0 = 0`, so `fiber 1` need not even be handled). The single-denominator form would
instead force the exact cardinality bijection `|fiber α| = |S₅|^{L-1}` — strictly more work
for no gain here. (Both fibers do have equal cardinality `|S₅|^{L-1}` for `L ≥ 1`, which is
what makes the two forms agree; we simply never need to prove it for this direction.)

## Quantifier shape

`AvgMissingLemma_L` mirrors `ThresholdLayered.AK_criterion_L` **exactly** — same `∃ ε > 0`,
same `∀ d c`, same "eventually large `n`" (`∃ N, ∀ n ≥ N`), same additive layered wire
measure `LCircuit.wires` and same real-exponent `n^{1+ε}` budget — only the per-circuit
conclusion changes from "does not compute `wordS5Bits`" to "has advantage `≤ 1/3`". As in
`AK_criterion_L`, **no `Valid` side-condition** is imposed on `C`: the trivial direction
must apply to the (not-necessarily-valid) computer produced by `MissingLemma_L`, so adding
validity would break the implication; matching `AK_criterion_L`'s circuit class verbatim is
the faithful choice.

## Status

The trivial direction (`avgMissingLemma_implies_missingLemma`) is fully machine-checked,
zero `sorry`, no new axioms. The **converse** (`MissingLemma_L → AvgMissingLemma_L`) stays
open, and A023 §1 records *why*: it needs Miles–Viola's distinguisher→computer reduction
whose overhead in WIRES (not just in size) is unaccounted — the same wire-accounting layer
where the whole program is stuck. Nothing about the converse is stated here.

Green, zero `sorry`; `#print axioms avgMissingLemma_implies_missingLemma =
[propext, Classical.choice, Quot.sound]`.
-/
import Playground.AKKernel

set_option autoImplicit false

open ThresholdLayered NC1 Equiv

namespace AvgMissingLemma

open scoped BigOperators

/-! ## 1. Encoding a word into input bits -/

/-- Encode an `L = n/7`-letter word `w` into `n` input bits: bit `7ℓ+j` (letter `ℓ`, bit `j`)
is `enc (w ℓ) j`; positions outside the `7·(n/7)` letter block are `false`. This is exactly
the layout `NC1.rawLetterCirc`/`NC1.wordLetters` read (letter `ℓ` at flat offset `7ℓ`). -/
noncomputable def encWord {n : ℕ} (w : Fin (n / 7) → Perm (Fin 5)) : Fin n → Bool :=
  fun i => if h : i.val / 7 < n / 7 then
      enc (w ⟨i.val / 7, h⟩) ⟨i.val % 7, Nat.mod_lt _ (by norm_num)⟩
    else false

/-- **The encoding round-trips through `wordLetters`.** Reading `encWord w` back with
`NC1.wordLetters` (decode each 7-bit block) returns the original word `w`. The one bridge
lemma tying the average-case fibers to the concrete `wordS5Bits` family. -/
lemma wordLetters_encWord {n : ℕ} (w : Fin (n / 7) → Perm (Fin 5)) :
    wordLetters (encWord w) = List.ofFn w := by
  unfold wordLetters
  refine congrArg List.ofFn (funext fun ℓ => ?_)
  have hval : evalTup (rawLetterCirc ℓ) (encWord w) = enc (w ℓ) := by
    funext j
    have hjlt : j.val < 7 := j.isLt
    have hdiv : (7 * ℓ.val + j.val) / 7 = ℓ.val := by omega
    have hmod : (7 * ℓ.val + j.val) % 7 = j.val := by omega
    simp only [evalTup, rawLetterCirc, BCircuit.eval_input]
    simp only [encWord]
    rw [dif_pos (by rw [hdiv]; exact ℓ.isLt)]
    congr 1
    · exact congrArg w (Fin.ext hdiv)
    · exact Fin.ext hmod
  rw [hval, dec7_enc]

/-! ## 2. Fibers, accept-counts and the distinguishing advantage -/

/-- The **fiber** at `α`: words of `L = n/7` letters whose ordered `S₅` product is `α`. -/
def fiber (n : ℕ) (α : Perm (Fin 5)) : Finset (Fin (n / 7) → Perm (Fin 5)) :=
  Finset.univ.filter (fun w => (List.ofFn w).prod = α)

@[simp] lemma mem_fiber {n : ℕ} {α : Perm (Fin 5)} {w : Fin (n / 7) → Perm (Fin 5)} :
    w ∈ fiber n α ↔ (List.ofFn w).prod = α := by
  simp [fiber]

/-- For any target `α` and `L ≥ 1` letters there is a word with ordered product `α`: identity
in every slot but the first, which carries `α`. (Generic in the abstract length `L`, so the
`L = m+1` split is not blocked by the fiber's `n/7`-dependent type.) -/
lemma exists_word_prod {L : ℕ} (hL : 1 ≤ L) (α : Perm (Fin 5)) :
    ∃ w : Fin L → Perm (Fin 5), (List.ofFn w).prod = α := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  refine ⟨Fin.cons α (fun _ => 1), ?_⟩
  rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero]
  simp [Fin.cons_succ]

/-- Every `α`-fiber is nonempty once there is at least one letter (`n ≥ 7`). -/
lemma fiber_nonempty {n : ℕ} (hL : 1 ≤ n / 7) (α : Perm (Fin 5)) : (fiber n α).Nonempty := by
  obtain ⟨w, hw⟩ := exists_word_prod hL α
  exact ⟨w, mem_fiber.mpr hw⟩

/-- Number of words in the `α`-fiber that `C` accepts (output bit `0` is `true`). -/
noncomputable def numAcc {n : ℕ} (C : LCircuit n 1) (α : Perm (Fin 5)) : ℕ :=
  ((fiber n α).filter (fun w => C.eval (encWord w) 0 = true)).card

/-- **The distinguishing advantage** of `C` against `D_γ` vs `D_id`, over `ℚ`: the difference
of the two conditional accept-probabilities `#accepted/#fiber`. (See the module docstring for
why this two-denominator form is the one used.) -/
noncomputable def adv {n : ℕ} (C : LCircuit n 1) : ℚ :=
  |(numAcc C γ : ℚ) / (fiber n γ).card - (numAcc C 1 : ℚ) / (fiber n 1).card|

/-! ## 3. A perfect distinguisher has advantage `1` -/

/-- `γ` is not the identity (it is a 5-cycle), so the two fibers are genuinely different
targets: a `wordS5Bits`-computer accepts all of `fiber γ` and none of `fiber 1`. -/
lemma γ_ne_one : (γ : Perm (Fin 5)) ≠ 1 := by decide

/-- A circuit computing `wordS5Bits` accepts **every** word in `fiber γ`
(product `= γ ⟹ wordS5Bits = true`). -/
lemma numAcc_gamma {n : ℕ} {C : LCircuit n 1}
    (hC : ∀ x, C.eval x 0 = wordS5Bits n x) : numAcc C γ = (fiber n γ).card := by
  unfold numAcc
  congr 1
  apply Finset.filter_true_of_mem
  intro w hw
  rw [mem_fiber] at hw
  rw [hC (encWord w)]
  simp only [wordS5Bits, wordLetters_encWord, decide_eq_true_eq]
  exact hw

/-- A circuit computing `wordS5Bits` accepts **no** word in `fiber 1`
(product `= 1 ≠ γ ⟹ wordS5Bits = false`). -/
lemma numAcc_one {n : ℕ} {C : LCircuit n 1}
    (hC : ∀ x, C.eval x 0 = wordS5Bits n x) : numAcc C 1 = 0 := by
  unfold numAcc
  have : (fiber n 1).filter (fun w => C.eval (encWord w) 0 = true) = ∅ := by
    apply Finset.filter_false_of_mem
    intro w hw
    rw [mem_fiber] at hw
    rw [hC (encWord w)]
    simp only [wordS5Bits, wordLetters_encWord, hw, decide_eq_true_eq]
    exact fun h => γ_ne_one h.symm
  rw [this, Finset.card_empty]

/-- **A perfect distinguisher has advantage exactly `1`.** If `C` computes `wordS5Bits` at
bit-length `n ≥ 7` (so there is `≥ 1` letter and `fiber γ` is nonempty), then the `D_γ`
accept-probability is `1` and the `D_id` one is `0`, so `adv C = |1 − 0| = 1`. -/
lemma adv_eq_one_of_computes {n : ℕ} (hn : 7 ≤ n) (C : LCircuit n 1)
    (hC : ∀ x, C.eval x 0 = wordS5Bits n x) : adv C = 1 := by
  have hpos : (fiber n γ).card ≠ 0 :=
    (Finset.card_pos.mpr (fiber_nonempty (by omega) γ)).ne'
  unfold adv
  rw [numAcc_gamma hC, numAcc_one hC, Nat.cast_zero, zero_div, sub_zero,
    div_self (Nat.cast_ne_zero.mpr hpos), abs_one]

/-! ## 4. The average-case Missing Lemma and the trivial direction -/

/-- **The average-case Missing Lemma (A023 §1, `Q1-mix`).** There is a rational `ε > 0` such
that for every depth `d` and wire multiplier `c`, eventually in `n`, *every* depth-`≤ d`
layered threshold circuit of `≤ c·n^{1+ε}` layered wires distinguishes the product fibers
`D_γ`/`D_id` with advantage `≤ 1/3`. Mirrors `ThresholdLayered.AK_criterion_L` verbatim in
quantifier shape (no `Valid` requirement, matching that class); NOT proved — a statement
object naming the average-case core of the open problem. -/
def AvgMissingLemma_L : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ∀ d c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ C : LCircuit n 1, C.depth ≤ d →
      (C.wires : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ (1 + (ε : ℝ)) →
      adv C ≤ 1 / 3

/-- **The trivial direction: `AvgMissingLemma_L → MissingLemma_L`.** An exact circuit for the
S₅ word problem is a perfect distinguisher (advantage `1 > 1/3`), so the average-case bound at
its own `ε` already rules such a circuit out — which is exactly `MissingLemma_L`. Reuse the
average-case `ε`; at every depth/budget, past `N` (and past `7`, to guarantee a letter), any
`c·n^{1+ε}`-wire computer would have advantage `1` by `adv_eq_one_of_computes`, contradicting
the average-case `≤ 1/3`. -/
theorem avgMissingLemma_implies_missingLemma
    (h : AvgMissingLemma_L) : MissingLemma_L wordS5Bits := by
  obtain ⟨ε, hε, hAvg⟩ := h
  refine ⟨ε, hε, ?_⟩
  intro d c
  obtain ⟨N, hN⟩ := hAvg d c
  refine ⟨max N 7, ?_⟩
  intro n hn
  rintro ⟨C, hComputes, hDepth, hWires⟩
  have hn7 : 7 ≤ n := le_trans (le_max_right N 7) hn
  have hnN : N ≤ n := le_trans (le_max_left N 7) hn
  have hAdvLe : adv C ≤ 1 / 3 := hN n hnN C hDepth hWires
  rw [adv_eq_one_of_computes hn7 C hComputes] at hAdvLe
  norm_num at hAdvLe

end AvgMissingLemma
