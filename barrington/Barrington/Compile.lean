/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.Main

/-!
# The hard direction, constructively: a computable circuit → program compiler

`Barrington/Hard.lean` proves *existence* of a width-5 program for every
circuit.  This file upgrades the existence proof to a computable **compiler**
`Circuit.compile : Circuit n → Program n`, with the same correctness and
length guarantees:

* `Circuit.compile_gComputes` — the compiled program `alpha`-computes the
  circuit;
* `Circuit.compile_computes` — hence `computes` in the acceptance sense of the
  theorem;
* `Circuit.length_compile_le` — `length ≤ 4 ^ depth`, exactly the bound of the
  Prop-level hard direction.

The only classical ingredient in `Hard.lean`'s proof was choosing conjugators
between 5-cycles (`IsFiveCycle.exists_conj`).  The compiler avoids choice by
fixing the accept value to `alpha` throughout the recursion, so the only
conjugators ever needed are between the three *concrete* 5-cycles
`alpha⁻¹ ↦ alpha`, `alpha ↦ beta`, and `⁅alpha,beta⁆ ↦ alpha` — hard-coded
permutations verified by `decide`:

* `pnot P` — the NOT gadget renormalized back to `alpha` (length-preserving on
  nonempty programs);
* `pand P Q` — the commutator AND gadget, with `Q` first conjugated to run at
  `beta`, then the whole gadget renormalized from `⁅alpha,beta⁆` to `alpha`
  (length `2 (|P| + |Q|)`);
* `por P Q` — De Morgan from the previous two.

Everything `#eval`s: see the `example`s at the bottom, which check compiled
programs by `decide` (and note the compiler is *only* practical on small
circuits — the `4 ^ depth` blowup is intrinsic, as `Barrington/Easy.lean`'s
decompilation direction forces).
-/

namespace Barrington

open scoped commutatorElement

variable {n : ℕ}

/-! ### The three hard-coded conjugators -/

/-- A permutation conjugating `alpha⁻¹` to `alpha` (mapping the cycle
`(0 4 3 2 1)` of `alpha⁻¹` onto the cycle `(0 1 2 3 4)` of `alpha`). -/
def gInvAlpha : S5 := ⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩

/-- A permutation conjugating `alpha` to `beta`. -/
def gBeta : S5 := ⟨![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3], by decide, by decide⟩

/-- A permutation conjugating `⁅alpha, beta⁆` to `alpha` (mapping the cycle
`(0 4 1 3 2)` of the commutator onto the cycle of `alpha`). -/
def gComm : S5 := ⟨![0, 2, 4, 3, 1], ![0, 4, 1, 3, 2], by decide, by decide⟩

theorem gInvAlpha_spec : gInvAlpha * alpha⁻¹ * gInvAlpha⁻¹ = alpha := by decide

theorem gBeta_spec : gBeta * alpha * gBeta⁻¹ = beta := by decide

theorem gComm_spec : gComm * ⁅alpha, beta⁆ * gComm⁻¹ = alpha := by decide

/-! ### The gadget combinators, normalized to accept value `alpha` -/

/-- NOT gadget at fixed accept value: absorb `alpha⁻¹`, then conjugate
`alpha⁻¹` back to `alpha`. -/
def pnot [NeZero n] (P : Program n) : Program n :=
  Program.conj gInvAlpha (Program.mulLeft alpha⁻¹ P)

/-- AND gadget at fixed accept value: conjugate `Q` to run at `beta`, take the
commutator gadget with `P` (at `alpha`), and renormalize `⁅alpha,beta⁆` back
to `alpha`. -/
def pand [NeZero n] (P Q : Program n) : Program n :=
  Program.conj gComm
    (P ++ Program.conj gBeta Q ++ P.inv ++ (Program.conj gBeta Q).inv)

/-- OR gadget by De Morgan. -/
def por [NeZero n] (P Q : Program n) : Program n := pnot (pand (pnot P) (pnot Q))

theorem pnot_gComputes [NeZero n] {P : Program n} {f : (Fin n → Bool) → Bool}
    (h : P.gComputes f alpha) : (pnot P).gComputes (fun x => !f x) alpha := by
  have h2 := h.not.conj gInvAlpha
  rw [gInvAlpha_spec] at h2
  exact h2

theorem pand_gComputes [NeZero n] {P Q : Program n}
    {f g : (Fin n → Bool) → Bool} (hP : P.gComputes f alpha)
    (hQ : Q.gComputes g alpha) :
    (pand P Q).gComputes (fun x => f x && g x) alpha := by
  have hQ' := hQ.conj gBeta
  rw [gBeta_spec] at hQ'
  have h := (hP.and hQ').conj gComm
  rw [gComm_spec] at h
  exact h

theorem por_gComputes [NeZero n] {P Q : Program n}
    {f g : (Fin n → Bool) → Bool} (hP : P.gComputes f alpha)
    (hQ : Q.gComputes g alpha) :
    (por P Q).gComputes (fun x => f x || g x) alpha := by
  have h := pnot_gComputes (pand_gComputes (pnot_gComputes hP) (pnot_gComputes hQ))
  exact h.congr fun x => by cases f x <;> cases g x <;> rfl

@[simp] theorem length_pnot [NeZero n] (P : Program n) :
    (pnot P).length = max 1 P.length := by
  simp [pnot]

@[simp] theorem length_pand [NeZero n] (P Q : Program n) :
    (pand P Q).length = 2 * (P.length + Q.length) := by
  simp only [pand, Program.length_conj, List.length_append, Program.length_inv]
  omega

/-! ### The compiler -/

/-- **The compiler**: a computable translation from circuits to width-5
permutation branching programs that `alpha`-compute them. -/
def Circuit.compile [NeZero n] : Circuit n → Program n
  | .input i => [⟨i, 1, alpha⟩]
  | .not C => pnot C.compile
  | .and C D => pand C.compile D.compile
  | .or C D => por C.compile D.compile

/-- The compiled program `alpha`-computes the circuit. -/
theorem Circuit.compile_gComputes [NeZero n] :
    ∀ C : Circuit n, C.compile.gComputes C.eval alpha
  | .input i => fun x => by
      simp [Circuit.compile, Program.eval, Instr.eval, Circuit.eval]
  | .not C => (pnot_gComputes C.compile_gComputes).congr fun x => rfl
  | .and C D =>
      (pand_gComputes C.compile_gComputes D.compile_gComputes).congr fun x => rfl
  | .or C D =>
      (por_gComputes C.compile_gComputes D.compile_gComputes).congr fun x => rfl

theorem Circuit.one_le_length_compile [NeZero n] :
    ∀ C : Circuit n, 1 ≤ C.compile.length
  | .input _ => by simp [Circuit.compile]
  | .not C => by
      simp only [Circuit.compile, length_pnot]
      omega
  | .and C D => by
      have hC := C.one_le_length_compile
      simp only [Circuit.compile, length_pand]
      omega
  | .or C D => by
      have hC := C.one_le_length_compile
      have hD := D.one_le_length_compile
      simp only [Circuit.compile, por, length_pnot, length_pand]
      omega

/-- The compiler meets the hard direction's length bound: `≤ 4 ^ depth`. -/
theorem Circuit.length_compile_le [NeZero n] :
    ∀ C : Circuit n, C.compile.length ≤ 4 ^ C.depth
  | .input _ => by simp [Circuit.compile, Circuit.depth]
  | .not C => by
      have hC := C.length_compile_le
      have h1 := C.one_le_length_compile
      simp only [Circuit.compile, length_pnot, Circuit.depth_not]
      have : (4 : ℕ) ^ C.depth ≤ 4 ^ (C.depth + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
      omega
  | .and C D => by
      have hC := C.length_compile_le
      have hD := D.length_compile_le
      simp only [Circuit.compile, length_pand, Circuit.depth_and]
      have h4C : (4 : ℕ) ^ C.depth ≤ 4 ^ max C.depth D.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h4D : (4 : ℕ) ^ D.depth ≤ 4 ^ max C.depth D.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have hp : (4 : ℕ) ^ (max C.depth D.depth + 1) = 4 ^ max C.depth D.depth * 4 :=
        pow_succ 4 _
      omega
  | .or C D => by
      have hC := C.length_compile_le
      have hD := D.length_compile_le
      have h1C := C.one_le_length_compile
      have h1D := D.one_le_length_compile
      simp only [Circuit.compile, por, length_pnot, length_pand, Circuit.depth_or]
      have h4C : (4 : ℕ) ^ C.depth ≤ 4 ^ max C.depth D.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h4D : (4 : ℕ) ^ D.depth ≤ 4 ^ max C.depth D.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have hp : (4 : ℕ) ^ (max C.depth D.depth + 1) = 4 ^ max C.depth D.depth * 4 :=
        pow_succ 4 _
      omega

/-- The compiled program computes the circuit in the acceptance sense of
Barrington's theorem (accept value the designated 5-cycle `alpha`). -/
theorem Circuit.compile_computes [NeZero n] (C : Circuit n) :
    C.compile.computes C.eval :=
  ⟨alpha, isFiveCycle_alpha, C.compile_gComputes⟩

/-! ### Sanity checks, by `decide`

The compiled AND-of-two-inputs program: 4 instructions, product `alpha` on the
accepting input and `1` on the three rejecting ones. -/

example : ((Circuit.and (.input 0) (.input 1)).compile (n := 2)).length = 4 := by
  decide

set_option maxRecDepth 4000 in
example : ((Circuit.and (.input 0) (.input 1)).compile (n := 2)).eval
    ![true, true] = alpha := by decide

set_option maxRecDepth 4000 in
example : ((Circuit.and (.input 0) (.input 1)).compile (n := 2)).eval
    ![true, false] = 1 := by decide

set_option maxRecDepth 8000 in
example : ∀ x, ((Circuit.or (.input 0) ((Circuit.input 1).not)).compile
    (n := 2)).eval x = if x 0 || !x 1 then alpha else 1 := by decide

end Barrington
