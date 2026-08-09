import Playground.TraceIdentifiability

/-!
# Teaching dimension of chain Datalog

The first teaching-dimension result for any logic-program class (roadmap
Tier 1.2, catalog C26). Programs are chain-Datalog path programs, identified
with their edge relation `r : α → α → Prop` on a finite domain. A *probe* is a
unary predicate `s : α → Prop`; probing program `r` with `s` returns, for each
`x`, the thresholded matrix–vector read

`probeResponse r s x = step ((relMatrix r *ᵥ predVec s) x)`,

which by `step_relMatrix_mulVec` is exactly "does row `x` of `r` meet the set
`s`" (`∃ y, r x y ∧ s y`). A probe family `F` **identifies** the (unrestricted)
program class when equal responses on every probe in `F` force equal programs.

`TraceIdentifiability.lean` supplies the two endpoints: the `|α|` one-hot probes
identify (`basis_probes_identify`), a single aggregate probe does not
(`exists_ne_ones_probe_eq`). This file proves the theorem in the middle — the
**exact characterization**:

* `identifies_iff` — `F` identifies **iff** `F` contains every one-hot probe
  `(· = y)`. Sufficiency is `basis_probes_identify`; necessity is the honest
  content: over the unrestricted program class, distinguishing a row `S` from
  `S ∪ {y}` for *arbitrary* `S ∌ y` forces the singleton `{y}` itself into `F`.
* `card_le_card_of_identifies` + `singletonFinset_card` — hence the minimum
  identifying family has size **exactly `|α|`**: the teaching dimension of the
  chain-Datalog path-program class is `|α|`.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix
open scoped Classical

variable {α : Type*}

/-! ## Probes and responses -/

/-- Probing program `r` with the unary predicate `s`: the thresholded
matrix–vector read at row `x`. Equals `∃ y, r x y ∧ s y` (row `x` meets `s`). -/
noncomputable def probeResponse [Fintype α] (r : α → α → Prop) (s : α → Prop)
    (x : α) : ℝ :=
  step ((relMatrix r *ᵥ predVec s) x)

/-- Two 0/1 predicate vectors agree at `x` iff their predicates are equivalent
there. -/
lemma predVec_eq_iff (p q : α → Prop) (x : α) :
    predVec p x = predVec q x ↔ (p x ↔ q x) := by
  unfold predVec
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

/-- The probe response is the "row meets the set" predicate: two programs give
the same response to `s` at `x` iff each meets `s` from `x` exactly when the
other does. -/
lemma probeResponse_eq_iff [Fintype α] (r₁ r₂ : α → α → Prop) (s : α → Prop)
    (x : α) :
    probeResponse r₁ s x = probeResponse r₂ s x ↔
      ((∃ y, r₁ x y ∧ s y) ↔ (∃ y, r₂ x y ∧ s y)) := by
  unfold probeResponse
  rw [step_relMatrix_mulVec, step_relMatrix_mulVec]
  exact predVec_eq_iff _ _ x

/-- A probe family `F` **identifies** the program class: equal responses on
every probe in `F` (at every row) force equal programs. -/
def Identifies [Fintype α] (F : Set (α → Prop)) : Prop :=
  ∀ r₁ r₂ : α → α → Prop,
    (∀ s ∈ F, ∀ x, probeResponse r₁ s x = probeResponse r₂ s x) → r₁ = r₂

/-! ## Sufficiency: one-hot probes identify -/

/-- **Sufficiency.** If `F` contains every one-hot probe `(· = y)` then it
identifies — the `|α|` basis probes read off the program column by column
(`basis_probes_identify`). -/
theorem identifies_of_singletons_subset [Fintype α] (F : Set (α → Prop))
    (hF : ∀ y : α, (fun z => z = y) ∈ F) : Identifies F := by
  intro r₁ r₂ h
  apply basis_probes_identify
  intro x y
  exact h (fun z => z = y) (hF y) x

/-! ## Necessity: identification forces every one-hot probe -/

/-- **Necessity.** If `F` identifies the unrestricted class, it must contain
every one-hot probe. To distinguish the program whose only edges out of `y₀`
avoid `y₀` from the one whose row `y₀` is total, the *only* separating probe is
the singleton `{y₀}`, so `{y₀} ∈ F`. -/
theorem singletons_of_identifies [Fintype α] (F : Set (α → Prop))
    (hid : Identifies F) (y₀ : α) : (fun z => z = y₀) ∈ F := by
  -- Two programs differing only at the pair `(y₀, y₀)`.
  set r₁ : α → α → Prop := fun a b => a = y₀ ∧ b ≠ y₀ with hr1
  set r₂ : α → α → Prop := fun a b => a = y₀ with hr2
  have hne : r₁ ≠ r₂ := by
    intro h
    have hc := congrFun (congrFun h y₀) y₀
    simp [hr1, hr2] at hc
  -- Identification yields a separating probe.
  have hnot : ¬ (∀ s ∈ F, ∀ x, probeResponse r₁ s x = probeResponse r₂ s x) :=
    fun hall => hne (hid r₁ r₂ hall)
  push Not at hnot
  obtain ⟨s, hsF, x, hsx⟩ := hnot
  rw [ne_eq, probeResponse_eq_iff] at hsx
  -- The separating row must be `y₀` (all other rows are empty in both programs).
  have hxy : x = y₀ := by
    by_contra hx
    apply hsx
    constructor
    · rintro ⟨y, hxy1, -⟩; exact absurd hxy1.1 hx
    · rintro ⟨y, hxy2, -⟩; exact absurd hxy2 hx
  subst hxy
  -- At row `x`: `P = (s meets α∖{x})`, `Q = (s nonempty)`, and `P → Q`.
  have hPQ : (∃ y, r₁ x y ∧ s y) → (∃ y, r₂ x y ∧ s y) := by
    rintro ⟨y, ⟨hxx, -⟩, hsy⟩; exact ⟨y, hxx, hsy⟩
  -- So the separation is `Q ∧ ¬P`: `s` is nonempty and lies entirely in `{x}`.
  have hQ : ∃ y, r₂ x y ∧ s y := by
    by_contra hQ; exact hsx ⟨fun hP => absurd (hPQ hP) hQ, fun hQ' => absurd hQ' hQ⟩
  have hnP : ¬ ∃ y, r₁ x y ∧ s y := fun hP => hsx ⟨fun _ => hPQ hP, fun _ => hP⟩
  -- Extract: `s x` holds, and every element of `s` equals `x`.
  obtain ⟨y₁, -, hsy₁⟩ := hQ
  have hall : ∀ y, s y → y = x := by
    intro y hsy
    by_contra hyx
    exact hnP ⟨y, ⟨rfl, hyx⟩, hsy⟩
  have hsx' : s x := by
    have := hall y₁ hsy₁; exact this ▸ hsy₁
  -- Hence `s = (· = x)`, and it lives in `F`.
  have hs_eq : s = (fun z => z = x) := by
    funext z
    apply propext
    exact ⟨fun hz => hall z hz, fun hz => hz ▸ hsx'⟩
  exact hs_eq ▸ hsF

/-! ## The exact characterization and teaching dimension -/

/-- **The teaching-dimension characterization.** A probe family identifies the
chain-Datalog path-program class **iff** it contains every one-hot probe. -/
theorem identifies_iff [Fintype α] (F : Set (α → Prop)) :
    Identifies F ↔ ∀ y : α, (fun z => z = y) ∈ F :=
  ⟨fun h => singletons_of_identifies F h, identifies_of_singletons_subset F⟩

/-- The family of all `|α|` one-hot probes. -/
noncomputable def singletonFinset [Fintype α] : Finset (α → Prop) :=
  Finset.univ.image (fun y : α => (fun z => z = y : α → Prop))

lemma singleton_map_injective :
    Function.Injective (fun y : α => (fun z => z = y : α → Prop)) := by
  intro y y' h
  by_contra hyy
  have hc := congrFun h y
  simp [hyy] at hc

/-- The all-singletons family has exactly `|α|` probes. -/
theorem singletonFinset_card [Fintype α] :
    (singletonFinset (α := α)).card = Fintype.card α := by
  rw [singletonFinset, Finset.card_image_of_injective _ singleton_map_injective,
    Finset.card_univ]

/-- The all-singletons family identifies: the sufficiency endpoint at exactly
`|α|` probes. -/
theorem singletonFinset_identifies [Fintype α] :
    Identifies (↑(singletonFinset (α := α)) : Set (α → Prop)) := by
  apply identifies_of_singletons_subset
  intro y
  rw [singletonFinset, Finset.mem_coe, Finset.mem_image]
  exact ⟨y, Finset.mem_univ y, rfl⟩

/-- **Lower bound: teaching dimension `≥ |α|`.** Every identifying family has at
least `|α|` probes, because it must contain the `|α|` distinct one-hot probes. -/
theorem card_le_card_of_identifies [Fintype α] (F : Finset (α → Prop))
    (hid : Identifies (↑F : Set (α → Prop))) :
    Fintype.card α ≤ F.card := by
  have hsub : singletonFinset (α := α) ⊆ F := by
    intro s hs
    rw [singletonFinset, Finset.mem_image] at hs
    obtain ⟨y, -, rfl⟩ := hs
    exact Finset.mem_coe.mp (singletons_of_identifies (↑F) hid y)
  calc Fintype.card α
      = (singletonFinset (α := α)).card := (singletonFinset_card).symm
    _ ≤ F.card := Finset.card_le_card hsub

/-! ## Stretch: the functional (row-degree ≤ 1) class costs only `~log |α|`

For *functional* programs — each vertex has at most one out-edge — the masking
obstruction of the unrestricted case disappears: a lone out-neighbor cannot be
hidden behind other edges of its row. Identification then needs only a
**separating** family (every pair of vertices split by some probe) that is also
**covering** (every vertex in some probe, to tell a singleton row from the empty
row). Such families exist at size `O(log |α|)` — an exponential supervision
saving over the `|α|` the unrestricted class forces. -/

/-- A **functional** program: each vertex has at most one out-edge. -/
def IsFunctional (r : α → α → Prop) : Prop := ∀ a b b', r a b → r a b' → b = b'

/-- For a functional program, "row `a` meets `s`" holds iff its unique
out-neighbor `b` lies in `s`: no other edge can mask or fake the membership. -/
lemma functional_meet_iff {r : α → α → Prop} (hf : IsFunctional r) {a b : α}
    (hab : r a b) (s : α → Prop) : (∃ y, r a y ∧ s y) ↔ s b := by
  constructor
  · rintro ⟨y, hay, hsy⟩; rwa [hf a y b hay hab] at hsy
  · intro hsb; exact ⟨b, hab, hsb⟩

/-- A **separating** family: every pair of distinct vertices is split by some
probe (exactly one of the two lies in it). -/
def Separating (F : Set (α → Prop)) : Prop :=
  ∀ y y' : α, y ≠ y' → ∃ s ∈ F, s y ≠ s y'

/-- A **covering** family: every vertex lies in some probe. -/
def Covering (F : Set (α → Prop)) : Prop := ∀ y : α, ∃ s ∈ F, s y

/-- Identification restricted to the functional class. -/
def IdentifiesFunctional [Fintype α] (F : Set (α → Prop)) : Prop :=
  ∀ r₁ r₂ : α → α → Prop, IsFunctional r₁ → IsFunctional r₂ →
    (∀ s ∈ F, ∀ x, probeResponse r₁ s x = probeResponse r₂ s x) → r₁ = r₂

/-- **Sufficiency within the functional class.** A separating + covering family
identifies every functional program. -/
theorem functional_identifies_of_separating [Fintype α] (F : Set (α → Prop))
    (hsep : Separating F) (hcov : Covering F) : IdentifiesFunctional F := by
  have hkey : ∀ (ra rb : α → α → Prop), IsFunctional ra → IsFunctional rb →
      (∀ s ∈ F, ∀ x, probeResponse ra s x = probeResponse rb s x) →
      ∀ a b, ra a b → rb a b := by
    intro ra rb hfa hfb hr a b hab
    obtain ⟨s₀, hs₀F, hs₀b⟩ := hcov b
    have h0 := hr s₀ hs₀F a
    rw [probeResponse_eq_iff] at h0
    obtain ⟨b₂, hab₂, -⟩ := h0.mp ⟨b, hab, hs₀b⟩
    by_cases hbb2 : b₂ = b
    · rwa [hbb2] at hab₂
    · exfalso
      obtain ⟨s₁, hs₁F, hs₁⟩ := hsep b b₂ (Ne.symm hbb2)
      have h1 := hr s₁ hs₁F a
      rw [probeResponse_eq_iff, functional_meet_iff hfa hab s₁,
          functional_meet_iff hfb hab₂ s₁] at h1
      exact hs₁ (propext h1)
  intro r₁ r₂ hf₁ hf₂ hresp
  funext a b
  exact propext ⟨hkey r₁ r₂ hf₁ hf₂ hresp a b,
    hkey r₂ r₁ hf₂ hf₁ (fun s hs x => (hresp s hs x).symm) a b⟩

/-! ### The explicit `O(log |α|)` construction: a bit-code plus complements -/

/-- Distinct booleans give distinct `(· = true)` propositions. -/
lemma bool_prop_ne {a b : Bool} (h : a ≠ b) : (a = true) ≠ (b = true) := by
  cases a <;> cases b <;> simp_all

open scoped Classical in
/-- The probe family read off a bit-code `code : α → (Fin k → Bool)`: for each
coordinate `j`, the probe `{y | code y j = true}` and its complement. -/
noncomputable def bitFamily {k : ℕ} (code : α → Fin k → Bool) : Finset (α → Prop) :=
  (Finset.univ.image (fun j : Fin k => (fun y => code y j = true : α → Prop)))
    ∪ (Finset.univ.image (fun j : Fin k => (fun y => code y j = false : α → Prop)))

/-- An injective bit-code yields a separating family: distinct vertices differ
in some coordinate, whose `(· = true)` probe splits them. -/
lemma bitFamily_separating {k : ℕ} {code : α → Fin k → Bool}
    (hcode : Function.Injective code) :
    Separating (↑(bitFamily code) : Set (α → Prop)) := by
  intro y y' hyy
  have hne : code y ≠ code y' := fun h => hyy (hcode h)
  obtain ⟨j, hj⟩ : ∃ j, code y j ≠ code y' j := by
    by_contra h; push Not at h; exact hne (funext h)
  refine ⟨fun z => code z j = true, ?_, bool_prop_ne hj⟩
  simp only [bitFamily, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact Or.inl ⟨j, rfl⟩

/-- With at least one coordinate, the bit-code family covers every vertex: a
vertex with a set bit lands in a `(· = true)` probe, an all-zero vertex in a
`(· = false)` probe. -/
lemma bitFamily_covering {k : ℕ} (hk : 0 < k) {code : α → Fin k → Bool} :
    Covering (↑(bitFamily code) : Set (α → Prop)) := by
  intro y
  by_cases hy : ∃ j, code y j = true
  · obtain ⟨j, hj⟩ := hy
    refine ⟨fun z => code z j = true, ?_, hj⟩
    simp only [bitFamily, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact Or.inl ⟨j, rfl⟩
  · push Not at hy
    refine ⟨fun z => code z ⟨0, hk⟩ = false, ?_, by simpa using hy ⟨0, hk⟩⟩
    simp only [bitFamily, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨⟨0, hk⟩, rfl⟩

/-- The bit-code family has at most `2k` probes. -/
lemma bitFamily_card_le {k : ℕ} (code : α → Fin k → Bool) :
    (bitFamily code).card ≤ 2 * k := by
  classical
  rw [bitFamily]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.univ.image
      (fun j : Fin k => (fun y => code y j = true : α → Prop))).card ≤ k := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.univ.image
      (fun j : Fin k => (fun y => code y j = false : α → Prop))).card ≤ k := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
  omega

/-- **Capacity payoff for the sparse class.** On a domain of at least two
vertices, an explicit family of at most `2 · ⌈log₂ |α|⌉` probes identifies every
*functional* program — exponentially fewer than the `|α|` the unrestricted class
forces (`card_le_card_of_identifies`). Supervision cost tracks program capacity:
the teaching dimension collapses from linear to logarithmic on the sparse
class. -/
theorem exists_logSize_identifying_functional [Fintype α]
    (hα : 2 ≤ Fintype.card α) :
    ∃ F : Finset (α → Prop),
      IdentifiesFunctional (↑F : Set (α → Prop)) ∧ F.card ≤ 2 * Nat.clog 2 (Fintype.card α) := by
  set n := Fintype.card α with hn
  set k := Nat.clog 2 n with hk
  have hk1 : 0 < k := Nat.clog_pos (by norm_num) hα
  have hcard_le : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n
  have hcardfun : Fintype.card (Fin k → Bool) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card (Fin k → Bool) by rw [hcardfun]; exact hcard_le)
  exact ⟨bitFamily (⇑code),
    functional_identifies_of_separating _ (bitFamily_separating code.injective)
      (bitFamily_covering hk1),
    bitFamily_card_le _⟩

end VectorLogic
