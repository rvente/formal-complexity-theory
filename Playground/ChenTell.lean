/-
# ChenTell — the Chen-Tell (2019) shape of the Missing Lemma

Ledger thread **A004**: state the Missing Lemma in the Chen–Tell bootstrapping shape
(`n^{1+c^{-d}}`, for every constant `c > 1`) as a Lean object, next to `ThresholdLayered.AK_criterion_L`,
and machine-check that the existing (open) Missing Lemma implies it. This certifies that the
Chen–Tell shape is a **weaker-or-equal** target than the one already on file: anything that would
close `MissingLemma_L` closes this one too, for free.

## The formalization choice (documented, as requested)

Chen–Tell's bootstrapping theorem (STOC 2019, "Bootstrapping Results for Threshold Circuits
'Just Beyond' Known Lower Bounds") shows that a *depth-dependent, decaying-exponent* lower bound —
wires `> K · n^{1+c^{-d}}` at every sufficiently large constant depth `d`, for every constant base
`c > 1` — is already enough to bootstrap into a genuine separation. The key qualitative difference
from `AK_criterion_L` is quantifier strength on the exponent:

* `AK_criterion_L` demands **one fixed `ε > 0`** that works **simultaneously at every depth `d`**
  (`∃ ε, ∀ d c, …`) — the exponent `1+ε` never shrinks as `d` grows.
* The Chen–Tell shape only demands, **for each constant `c > 1`**, a depth threshold `D` beyond
  which the (now depth-dependent and *decaying*) exponent `1 + c^{-d}` still can't be beaten by any
  constant-multiple wire budget. As `d → ∞`, `c^{-d} → 0`, so the required excess shrinks — this
  is exactly the "just beyond known lower bounds" easing that makes the statement more tractable to
  attack at large depth, at the cost of only pinning down large-enough depths (`d ≥ D`) instead of
  all depths at once.

Formal shape chosen here, mirroring `AK_criterion_L`'s idiom **exactly** (same `LCircuit.wires`
additive layered measure, same "eventually large `n`" idiom via `∃ N, ∀ n ≥ N`, same real-exponent
`Real.rpow` machinery for `n^{1+·}`):

```
CT_criterion_L F :=
  ∀ c : ℚ, 1 < c → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ¬ ∃ C : LCircuit n 1, (∀ x, C.eval x 0 = F n x) ∧ C.depth ≤ d ∧
      (C.wires : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ (1 + (c : ℝ)⁻¹ ^ d)
```

Choices made explicit:

* **Base `c : ℚ` with `1 < c`.** Chen–Tell's decay `c^{-d}` needs a base strictly greater than `1`
  for `c^{-d}` to actually decay to `0`; `ℚ` matches `AK_criterion_L`'s `ε : ℚ` (a discrete,
  computable index of "for every constant") rather than reaching for `ℝ` gratuitously.
* **`(c : ℝ)⁻¹ ^ d` is a `ℕ`-power (`Monoid.npow`) of a real, not `Real.rpow`.** `d : ℕ` is a
  genuine natural exponent (a depth), so the plain power is both the more honest reading and the
  one whose monotonicity lemmas (`pow_le_pow_of_le_one`) are immediate; only the *outer* exponent
  on `n` (`1 + c^{-d}`, a real number) needs `Real.rpow`, exactly as `AK_criterion_L` already uses
  `Real.rpow` for `n^{1+ε}`.
* **Quantifier order `∀ c, ∃ D, ∀ d ≥ D, ∀ K, ∃ N, ∀ n ≥ N`.** This is the direct transcription of
  the task's prose ("for every constant `c > 1` there exists `D` such that for all depth `d ≥ D`,
  for every constant `K`, wire bound `K·n^{1+c^{-d}}` is eventually insufficient"); it is also
  exactly the reading that makes `missingLemma_implies_CT` below true and provable with the natural
  "pick `D` so `c^{-D} ≤ ε`" argument — a stronger reading (e.g. one `D` uniform in `c`, or dropping
  the `d ≥ D` threshold and demanding all `d`) would either be false in general or collapse back to
  (a form stronger than) `AK_criterion_L`, defeating the point of a *weaker* bootstrapping target.

## The implication (machine-checked)

`AK_criterion_L F → CT_criterion_L F`, stated generically (no `S5`-specific content is used —
it is pure real-exponent monotonicity), then specialized to `MissingLemma_L NC1.wordS5Bits` as
`missingLemma_implies_CT`. Proof idea: fix `c > 1`; since `0 ≤ c⁻¹ < 1`, `c⁻¹ ^ d → 0`, so pick `D`
with `c⁻¹ ^ D ≤ ε` (`exists_pow_lt_of_lt_one`). For `d ≥ D`, monotonicity of `a ↦ a^d` on `[0,1]`
gives `c⁻¹ ^ d ≤ c⁻¹ ^ D ≤ ε`, hence (for `n ≥ 1`) `n^{1+c⁻¹^d} ≤ n^{1+ε}`
(`Real.rpow_le_rpow_of_exponent_le`) — so any circuit within the Chen–Tell budget
`K·n^{1+c⁻¹^d}` is also within the AK budget `K·n^{1+ε}`, which `AK_criterion_L`'s own witness `N`
already rules out.

## `CT_implies_sep` (§4, NOT proved — an honest open-statement object)

Chen–Tell's paper does not stop at the lower-bound *shape*; its main theorem *bootstraps* a
Chen–Tell-shaped lower bound into an unconditional circuit lower bound / separation. That
bootstrapping argument (a genuinely different, involved proof technique — hardness amplification
via a Karp–Lipton-style / random self-reducibility argument, not the AK amplification mechanized in
`AKKernel.thm11`) is **not mechanized here**. `CT_implies_sep` names it as a target object only —
a `def : Prop`, deliberately **not** a `theorem`, so nothing is claimed or `sorry`'d.

Green, zero `sorry`; `#print axioms missingLemma_implies_CT =
[propext, Classical.choice, Quot.sound]`.
-/
import Playground.AKKernel

set_option autoImplicit false

namespace ChenTell

open ThresholdLayered AKKernel

/-! ## 1. The Chen-Tell criterion (statement object; mirrors `AK_criterion_L`) -/

/-- **The Chen–Tell (2019) bootstrapping-shape criterion.** `F` requires, for every constant
`c > 1`, a depth threshold `D` beyond which every constant depth `d ≥ D` and every constant wire
multiplier `K` are eventually insufficient at the *decaying* exponent `1 + c^{-d}` — as opposed to
`AK_criterion_L`'s single `ε` fixed uniformly across all depths. See the module docstring for why
this is the honest Chen–Tell weakening and for the choice of quantifier order. NOT proved: this
`Prop`, like `AK_criterion_L`, names a piece of the open problem. -/
def CT_criterion_L (F : ThresholdCircuits.BoolFamily) : Prop :=
  ∀ c : ℚ, 1 < c → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ¬ ∃ C : LCircuit n 1, (∀ x, C.eval x 0 = F n x) ∧ C.depth ≤ d ∧
      (C.wires : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ (1 + (c : ℝ)⁻¹ ^ d)

/-! ## 2. `AK_criterion_L → CT_criterion_L` (generic, machine-checked) -/

/-- **The Missing Lemma's shape implies the Chen–Tell shape.** Generic in `F`: a single `ε`
working at every depth (`AK_criterion_L`) certifies, for every `c > 1`, the depth-dependent decaying
bound (`CT_criterion_L`) — the Chen–Tell target is honestly weaker-or-equal. -/
theorem AK_criterion_L_implies_CT (F : ThresholdCircuits.BoolFamily)
    (hAK : AK_criterion_L F) : CT_criterion_L F := by
  obtain ⟨ε, hε, hAKd⟩ := hAK
  intro c hc
  have hcR : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < (c : ℝ) := lt_trans zero_lt_one hcR
  have hcinv_pos : (0 : ℝ) ≤ (c : ℝ)⁻¹ := (inv_pos.mpr hc0).le
  have hcinv_lt1 : (c : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcR
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one hεR hcinv_lt1
  refine ⟨D, ?_⟩
  intro d hd K
  obtain ⟨N, hN⟩ := hAKd d K
  refine ⟨max N 1, ?_⟩
  intro n hn hCex
  obtain ⟨C, hCeval, hCdepth, hCwires⟩ := hCex
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : (1 : ℕ) ≤ n := le_trans (le_max_right N 1) hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hcpow_le : (c : ℝ)⁻¹ ^ d ≤ (c : ℝ)⁻¹ ^ D := pow_le_pow_of_le_one hcinv_pos hcinv_lt1.le hd
  have hcpow_le_eps : (c : ℝ)⁻¹ ^ d ≤ (ε : ℝ) := le_trans hcpow_le hD.le
  have hexp_le : (n : ℝ) ^ (1 + (c : ℝ)⁻¹ ^ d) ≤ (n : ℝ) ^ (1 + (ε : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
  have hwiresEps : (C.wires : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ (1 + (ε : ℝ)) := by
    calc (C.wires : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ (1 + (c : ℝ)⁻¹ ^ d) := hCwires
      _ ≤ (K : ℝ) * (n : ℝ) ^ (1 + (ε : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  exact hN n hnN ⟨C, hCeval, hCdepth, hwiresEps⟩

/-- **The Missing Lemma implies the Chen–Tell criterion, at the S5 word family.** Corollary of
`AK_criterion_L_implies_CT`: `MissingLemma_L` unfolds to `AK_criterion_L` by definition. -/
theorem missingLemma_implies_CT (hML : MissingLemma_L NC1.wordS5Bits) :
    CT_criterion_L NC1.wordS5Bits :=
  AK_criterion_L_implies_CT NC1.wordS5Bits hML

/-! ## 3. `CT_implies_sep` — the UNMECHANIZED Chen–Tell bootstrapping direction

Named as a target `Prop` only (not a `theorem`, no `sorry`): Chen–Tell's actual bootstrapping
argument that turns the decaying-exponent lower bound into a genuine separation is a different,
involved technique that this file does not attempt to mechanize. -/

/-- **(Stated, NOT proved) the Chen–Tell 2019 bootstrapping theorem, as a target object.**
`CT_criterion_L` at the S5 word family would, by the (unmechanized) Chen–Tell bootstrapping
argument, yield the layered-TC0-vs-NC1 separation `AKKernel.TC0L_ne_NC1`. This is the open half of
the Chen–Tell route: nothing here proves it, and it is deliberately a `def : Prop`
(not a `theorem`) so no `sorry` is introduced. -/
def CT_implies_sep : Prop := CT_criterion_L NC1.wordS5Bits → TC0L_ne_NC1

end ChenTell
