import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

def hello := "world"

example : Nat.Prime 101 := by norm_num

theorem infinitely_many_primes (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime :=
  Nat.exists_infinite_primes n
