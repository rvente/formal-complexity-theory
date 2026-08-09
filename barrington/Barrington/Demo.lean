/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.Main

/-!
# Executable sanity checks

Everything in the development is computable, so the branching-program
constructions can be *run*, not just reasoned about.  Here the two-variable
commutator AND gadget is written out concretely and its defining property is
checked by `decide` — the kernel literally evaluates the program on all four
inputs and multiplies out the permutations.
-/

namespace Barrington

open scoped commutatorElement

/-- The commutator AND gadget for two variables, written out explicitly:
`P ++ Q ++ P⁻¹ ++ Q⁻¹` where `P` reads bit 0 (contributing `alpha` when set)
and `Q` reads bit 1 (contributing `beta` when set). -/
def andBP : Program 2 :=
  [⟨0, 1, alpha⟩] ++ [⟨1, 1, beta⟩] ++
    Program.inv [⟨0, 1, alpha⟩] ++ Program.inv [⟨1, 1, beta⟩]

/-- Checked by evaluation: `andBP` multiplies out to the 5-cycle
`⁅alpha, beta⁆` exactly on the input `(true, true)`, and to the identity on
the other three inputs. -/
example : andBP.gComputes (fun x => x 0 && x 1) ⁅alpha, beta⁆ := by
  unfold Program.gComputes
  decide

/-- Hence `andBP` computes AND in the official acceptance sense. -/
example : andBP.computes (fun x => x 0 && x 1) :=
  ⟨_, isFiveCycle_commutator, by unfold Program.gComputes; decide⟩

/-- The NOT gadget, similarly concrete: absorbing `alpha⁻¹` into the head
instruction of the one-instruction program for `x 0`. -/
example : (Program.mulLeft alpha⁻¹ [⟨0, 1, alpha⟩] : Program 2).gComputes
    (fun x => !x 0) alpha⁻¹ := by
  unfold Program.gComputes
  decide

end Barrington
