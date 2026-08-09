import Playground.TensorLogic

/-!
# Trace identifiability: intermediate steps determine the program

A small formalization experiment (roadmap Track B1) probing the claim that
an objective rewarding *prediction of an algorithm's intermediate steps*
identifies the algorithm, while rewarding only the *final answer* does not.
Here the "algorithm" is the chain-Datalog path program `consequenceOp r`,
parameterized by its edge relation `r`; the "intermediate steps" are the
naive-evaluation trace `k ↦ (consequenceOp r)^[k] ⊥`; the "final answer"
is the least fixed point.

* **Process supervision identifies**: one round of the trace already equals
  the program data (`iterate_consequenceOp_bot_one`), so equal traces force
  equal programs (`trace_eq_iff`).
* **Outcome supervision does not**: distinct programs share a least fixed
  point (`exists_ne_lfp_eq`) — the identifiability gap is exactly
  transitive-closure equivalence.
* **Probe complexity**: in matrix form, a one-hot probe of the one-step map
  reads off a column of the program (`step_mulVec_single`), so `|α|` basis
  probes identify it (`basis_probes_identify`); a single aggregate (all-ones)
  probe does not (`exists_ne_ones_probe_eq`) — "enough representational
  information" is a real, quantifiable condition on the probe family.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix
open scoped Classical

variable {α : Type*}

/-! ## Process supervision identifies the program -/

/-- One round of naive evaluation recovers the program's edge relation:
the first intermediate step *is* the program data. -/
theorem iterate_consequenceOp_bot_one (r : α → α → Prop) :
    (consequenceOp r)^[1] ⊥ = r := by
  funext a b
  apply propext
  rw [iterate_consequenceOp_bot]
  constructor
  · rintro ⟨m, hm, hm1, hpow⟩
    have hm' : m = 1 := by omega
    subst hm'
    obtain ⟨c, hac, hcb⟩ := hpow
    exact hcb ▸ hac
  · intro h
    exact ⟨1, one_pos, le_refl 1, ⟨b, h, rfl⟩⟩

/-- **Process supervision identifies.** Two programs produce the same
naive-evaluation trace iff they are the same program (round 1 suffices). -/
theorem trace_eq_iff (r₁ r₂ : α → α → Prop) :
    (∀ k, (consequenceOp r₁)^[k] ⊥ = (consequenceOp r₂)^[k] ⊥) ↔ r₁ = r₂ := by
  constructor
  · intro h
    have h1 := h 1
    rwa [iterate_consequenceOp_bot_one, iterate_consequenceOp_bot_one] at h1
  · rintro rfl k
    rfl

/-! ## Outcome supervision does not identify -/

/-- On `Bool`, the inequality relation reaches everything in at most two
steps. -/
lemma transGen_ne_bool (a b : Bool) : Relation.TransGen Ne a b := by
  by_cases hab : a = b
  · subst hab
    exact Relation.TransGen.head (b := !a) (by simp)
      (Relation.TransGen.single (by simp))
  · exact Relation.TransGen.single hab

/-- **Outcome supervision does not identify.** Distinct programs can share
their final answer: `Ne` and the complete relation on `Bool` have the same
transitive closure. -/
theorem exists_ne_transGen_eq :
    ∃ r₁ r₂ : Bool → Bool → Prop, r₁ ≠ r₂ ∧
      Relation.TransGen r₁ = Relation.TransGen r₂ := by
  refine ⟨Ne, fun _ _ => True, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h true) true
    simp at this
  · funext a b
    apply propext
    constructor
    · intro _
      exact Relation.TransGen.single trivial
    · intro _
      exact transGen_ne_bool a b

/-- The least-fixed-point (model-theoretic) phrasing: distinct programs with
the same lfp semantics. -/
theorem exists_ne_lfp_eq :
    ∃ r₁ r₂ : Bool → Bool → Prop, r₁ ≠ r₂ ∧
      (consequenceOp r₁).lfp = (consequenceOp r₂).lfp := by
  obtain ⟨r₁, r₂, hne, htg⟩ := exists_ne_transGen_eq
  exact ⟨r₁, r₂, hne, by rw [lfp_consequenceOp, lfp_consequenceOp, htg]⟩

/-! ## Probe complexity: how much representational information suffices -/

/-- A one-hot (basis) probe of the one-step inference map reads off one
column of the program: `step((R *ᵥ e_y) x) = R x y`. -/
theorem step_mulVec_single [Fintype α] (r : α → α → Prop) (x y : α) :
    step ((relMatrix r *ᵥ predVec (· = y)) x) = relMatrix r x y := by
  rw [step_relMatrix_mulVec]
  unfold predVec
  rw [relMatrix_apply]
  by_cases h : r x y
  · rw [if_pos ⟨y, h, rfl⟩, if_pos h]
  · rw [if_neg ?_, if_neg h]
    rintro ⟨c, hrc, rfl⟩
    exact h hrc

/-- **`|α|` one-hot probes identify the program**: if two programs answer
every basis probe identically, they are equal. -/
theorem basis_probes_identify [Fintype α] (r₁ r₂ : α → α → Prop)
    (h : ∀ x y, step ((relMatrix r₁ *ᵥ predVec (· = y)) x)
              = step ((relMatrix r₂ *ᵥ predVec (· = y)) x)) :
    r₁ = r₂ := by
  funext a b
  apply propext
  have hm : relMatrix r₁ a b = relMatrix r₂ a b := by
    have := h a b
    rwa [step_mulVec_single, step_mulVec_single] at this
  rw [← relMatrix_pos_iff (r := r₁), ← relMatrix_pos_iff (r := r₂), hm]

/-- **A single aggregate probe is insufficient.** Probing with the all-ones
vector only reveals row-nonemptiness: `Eq` and `Ne` on `Bool` are distinct
programs indistinguishable by it. Identification needs a probe family rich
enough to separate columns — the memo's "enough representational
information" condition, made exact. -/
theorem exists_ne_ones_probe_eq :
    ∃ r₁ r₂ : Bool → Bool → Prop, r₁ ≠ r₂ ∧
      ∀ x, step ((relMatrix r₁ *ᵥ predVec (fun _ => True)) x)
         = step ((relMatrix r₂ *ᵥ predVec (fun _ => True)) x) := by
  refine ⟨Eq, Ne, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h true) true
    simp at this
  · intro x
    rw [step_relMatrix_mulVec, step_relMatrix_mulVec]
    unfold predVec
    rw [if_pos ⟨x, rfl, trivial⟩, if_pos ⟨!x, by simp, trivial⟩]

end VectorLogic
