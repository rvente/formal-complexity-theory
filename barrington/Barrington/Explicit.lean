/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.Compile
import Barrington.Parity
import Barrington.AndOr
import Barrington.Majority

/-!
# Explicit families: uniform-in-spirit `NC¹` and width-5 programs

`InNC1`/`InPBP5` are the standard *non-uniform* classes: they only assert
that a circuit/program exists at every arity.  This file records the stronger,
constructive fact true of every concrete family in this development: one
*computable definition* produces the witness at every arity.

* `ExplicitNC1 F` — a computable circuit builder `(n : ℕ) → 0 < n → Circuit n`
  with the `NC¹` depth bound; `ExplicitNC1.inNC1` forgets down to `InNC1`.
* `ExplicitPBP5 F` — a computable program builder with the polynomial length
  bound; `ExplicitPBP5.inPBP5` forgets down to `InPBP5`.
* `ExplicitNC1.compile` — the constructive hard direction at family level:
  running `Circuit.compile` at every arity turns an explicit `NC¹` family into
  an explicit program family (same `2^{2c} · n^{2c}` bound as `InNC1.inPBP5`,
  but with no choice anywhere — the witness is a program you can `#eval`).
* Instances for every family in the repo: `explicitParity`, `explicitAnd`,
  `explicitOr`, `explicitMajority`, and their compiled program families.

This is "uniformity in spirit": the honest machine-uniform `NC¹` (DLOGTIME- or
logspace-uniformity) would need a formalized machine model generating the
circuits and remains out of scope; but every family below is given by a single
uniform algorithm, which is what that notion is after.
-/

namespace Barrington

/-- An explicit `NC¹` family: a *computable* circuit builder achieving the
`NC¹` depth bound at every positive arity. -/
structure ExplicitNC1 (F : FunFamily) where
  /-- The circuit builder. -/
  circuit : (n : ℕ) → 0 < n → Circuit n
  /-- The depth constant. -/
  c : ℕ
  /-- The circuits compute the family. -/
  eval_eq : ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → Bool),
    (circuit n hn).eval x = F n x
  /-- The circuits satisfy the `NC¹` depth bound. -/
  depth_le : ∀ (n : ℕ) (hn : 0 < n),
    (circuit n hn).depth ≤ c * (Nat.log 2 n + 1)

/-- Explicit families are in (non-uniform) `NC¹`. -/
theorem ExplicitNC1.inNC1 {F : FunFamily} (E : ExplicitNC1 F) : InNC1 F :=
  ⟨E.c, fun n hn => ⟨E.circuit n hn, E.eval_eq n hn, E.depth_le n hn⟩⟩

/-- An explicit width-5 program family: a *computable* program builder
achieving the polynomial length bound at every positive arity. -/
structure ExplicitPBP5 (F : FunFamily) where
  /-- The program builder. -/
  program : (n : ℕ) → 0 < n → Program n
  /-- The length-bound coefficient. -/
  c : ℕ
  /-- The length-bound exponent. -/
  k : ℕ
  /-- The programs compute the family. -/
  computes : ∀ (n : ℕ) (hn : 0 < n), (program n hn).computes (F n)
  /-- The programs satisfy the polynomial length bound. -/
  length_le : ∀ (n : ℕ) (hn : 0 < n), (program n hn).length ≤ c * n ^ k

/-- Explicit program families are in `PBP5`. -/
theorem ExplicitPBP5.inPBP5 {F : FunFamily} (E : ExplicitPBP5 F) : InPBP5 F :=
  ⟨E.c, E.k, fun n hn => ⟨E.program n hn, E.computes n hn, E.length_le n hn⟩⟩

/-- **The constructive hard direction, at family level**: compiling an
explicit `NC¹` family circuit-by-circuit yields an explicit width-5 program
family, with the same `2^{2c} · n^{2c}` length bound as `InNC1.inPBP5` — but
the witness is now a computable function of `n`. -/
def ExplicitNC1.compile {F : FunFamily} (E : ExplicitNC1 F) : ExplicitPBP5 F where
  program n hn :=
    haveI : NeZero n := ⟨hn.ne'⟩
    (E.circuit n hn).compile
  c := 2 ^ (2 * E.c)
  k := 2 * E.c
  computes n hn := by
    haveI : NeZero n := ⟨hn.ne'⟩
    exact ((E.circuit n hn).compile_computes).congr (E.eval_eq n hn)
  length_le n hn := by
    haveI : NeZero n := ⟨hn.ne'⟩
    calc ((E.circuit n hn).compile).length
        ≤ 4 ^ (E.circuit n hn).depth := (E.circuit n hn).length_compile_le
      _ ≤ 4 ^ (E.c * (Nat.log 2 n + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (E.depth_le n hn)
      _ = 2 ^ (2 * E.c + Nat.log 2 n * (2 * E.c)) := by
          rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
          congr 1
          ring
      _ = 2 ^ (2 * E.c) * (2 ^ Nat.log 2 n) ^ (2 * E.c) := by
          rw [pow_add]
          ring
      _ ≤ 2 ^ (2 * E.c) * n ^ (2 * E.c) :=
          Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn.ne') _)

/-! ### The concrete families, explicitly -/

private theorem clog_le_log_succ (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
  (Nat.clog_le_iff_le_pow (by norm_num)).mpr
    (Nat.lt_pow_succ_log_self (by norm_num) n).le

/-- Parity, explicitly: the balanced XOR tree at every arity. -/
def explicitParity : ExplicitNC1 (fun n => parityFun n) where
  circuit n hn :=
    haveI : NeZero n := ⟨hn.ne'⟩
    (xorFold n).circuitFor
  c := 5
  eval_eq n hn x := by
    haveI : NeZero n := ⟨hn.ne'⟩
    rw [(xorFold n).eval_circuitFor]
    rfl
  depth_le n hn := by
    haveI : NeZero n := ⟨hn.ne'⟩
    have h := (xorFold n).depth_circuitFor_le
    have hd : (xorFold n).d = 3 := rfl
    have hclog := clog_le_log_succ n
    rw [hd] at h
    omega

/-- `n`-ary AND, explicitly: the balanced AND tree at every arity. -/
def explicitAnd : ExplicitNC1 (fun n => andFun n) where
  circuit n hn :=
    haveI : NeZero n := ⟨hn.ne'⟩
    (andFold n).circuitFor
  c := 3
  eval_eq n hn x := by
    haveI : NeZero n := ⟨hn.ne'⟩
    rw [(andFold n).eval_circuitFor]
    rfl
  depth_le n hn := by
    haveI : NeZero n := ⟨hn.ne'⟩
    have h := (andFold n).depth_circuitFor_le
    have hd : (andFold n).d = 1 := rfl
    have hclog := clog_le_log_succ n
    rw [hd] at h
    omega

/-- `n`-ary OR, explicitly: the balanced OR tree at every arity. -/
def explicitOr : ExplicitNC1 (fun n => orFun n) where
  circuit n hn :=
    haveI : NeZero n := ⟨hn.ne'⟩
    (orFold n).circuitFor
  c := 3
  eval_eq n hn x := by
    haveI : NeZero n := ⟨hn.ne'⟩
    rw [(orFold n).eval_circuitFor]
    rfl
  depth_le n hn := by
    haveI : NeZero n := ⟨hn.ne'⟩
    have h := (orFold n).depth_circuitFor_le
    have hd : (orFold n).d = 1 := rfl
    have hclog := clog_le_log_succ n
    rw [hd] at h
    omega

/-- Majority, explicitly: the carry-save counting circuit at every arity. -/
def explicitMajority : ExplicitNC1 (fun n => majorityFun n) where
  circuit n hn :=
    haveI : NeZero n := ⟨hn.ne'⟩
    majCircuit n
  c := 34
  eval_eq n hn x := by
    haveI : NeZero n := ⟨hn.ne'⟩
    exact eval_majCircuit n x
  depth_le n hn := by
    haveI : NeZero n := ⟨hn.ne'⟩
    have h := depth_majCircuit n
    have hW : majW n = Nat.log 2 n + 1 := rfl
    omega

/-- The explicit width-5 program family for parity. -/
def explicitParityProgram : ExplicitPBP5 (fun n => parityFun n) :=
  explicitParity.compile

/-- The explicit width-5 program family for majority: a computable function
of `n` producing a program of length `≤ 2^68 · n^68` that accepts exactly the
majority inputs — the certified but astronomically long object the
compilation direction of Barrington's theorem promises. -/
def explicitMajorityProgram : ExplicitPBP5 (fun n => majorityFun n) :=
  explicitMajority.compile

end Barrington
