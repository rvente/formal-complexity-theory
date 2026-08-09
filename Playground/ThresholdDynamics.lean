import Playground.TensorLogic

/-!
# Goles–Olivos: symmetric threshold dynamics has period at most two

Track B2 of the roadmap. The synchronous threshold network
`x_{t+1} i = if θ i ≤ (W *ᵥ x_t) i then 1 else 0` with **symmetric** weight
matrix `W` is eventually periodic with period ≤ 2: every orbit ends in a
fixed point or a 2-cycle (Goles & Olivos 1981). This answers, in the
finite/discrete case, the voice memo's question of *where convergence of an
energy-based matrix-vector machine comes from*: the energy is
`E(x,y) = -yᵀWx + θᵀ(x+y)` over consecutive states, and symmetry makes it a
Lyapunov function for the two-step map.

Proof shape (all finite, no analysis):
1. `pairEnergy_diff`: symmetry turns the energy drop across one step into
   `∑ i (x_{t+2} i - x_t i)·((W x_{t+1}) i - θ i)`.
2. `coord_term_nonneg`/`coord_term_pos`: each summand is ≥ 0, and strictly
   positive on a 1→0 flip — so the energy never increases, and on an energy
   plateau states can only flip 0→1 (`le_of_plateau`).
3. Pigeonhole makes the orbit eventually periodic; the energy is constant
   around a cycle, so the plateau order gives
   `orb t ≤ orb (t+2) ≤ … ≤ orb (t+2p) = orb t`, which antisymmetry
   collapses to `orb (t+2) = orb t`.

Bridge to the tensor-logic substrate: for a Boolean matrix the Heaviside
dynamics `step ∘ (W *ᵥ ·)` of the rest of this repository *is* the θ ≡ 1
threshold network (`step_mulVec_eq_netStep_one`), so symmetric Boolean
einsum+step dynamics is eventually 2-periodic
(`step_dynamics_eventually_two_periodic`).

Prior art: arXiv 2512.07766 formalizes the *asynchronous* Hopfield
convergence theorem in Lean 4; the synchronous period-2 theorem appears to
be unformalized in any proof assistant before this file.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix
open scoped Classical

variable {α : Type*} [Fintype α]

/-! ## Boolean vectors and the synchronous threshold update -/

/-- A vector valued in `{0,1}`. -/
def IsBooleanVec (x : α → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1

omit [Fintype α] in
lemma IsBooleanVec.nonneg {x : α → ℝ} (hx : IsBooleanVec x) (i : α) :
    0 ≤ x i := by
  rcases hx i with h | h <;> simp [h]

omit [Fintype α] in
lemma IsBooleanVec.le_one {x : α → ℝ} (hx : IsBooleanVec x) (i : α) :
    x i ≤ 1 := by
  rcases hx i with h | h <;> simp [h]

omit [Fintype α] in
/-- Boolean vectors agreeing on where they are `1` are equal. -/
lemma IsBooleanVec.ext_one {x y : α → ℝ} (hx : IsBooleanVec x)
    (hy : IsBooleanVec y) (h : ∀ i, x i = 1 ↔ y i = 1) : x = y := by
  funext i
  rcases hx i with h0 | h1
  · rcases hy i with g0 | g1
    · rw [h0, g0]
    · exfalso
      have : x i = 1 := (h i).mpr g1
      rw [h0] at this
      norm_num at this
  · rw [h1, ((h i).mp h1).symm]

/-- Synchronous threshold update: coordinate `i` fires iff its net input
reaches the threshold (ties fire, matching the convention of
arXiv 2512.07766). -/
noncomputable def netStep (W : Matrix α α ℝ) (θ : α → ℝ) (x : α → ℝ) :
    α → ℝ :=
  fun i => if θ i ≤ (W *ᵥ x) i then 1 else 0

lemma isBooleanVec_netStep (W : Matrix α α ℝ) (θ : α → ℝ) (x : α → ℝ) :
    IsBooleanVec (netStep W θ x) := by
  intro i
  unfold netStep
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma netStep_eq_zero_iff {W : Matrix α α ℝ} {θ x : α → ℝ} {i : α} :
    netStep W θ x i = 0 ↔ (W *ᵥ x) i < θ i := by
  constructor
  · intro h0
    by_contra hc
    push Not at hc
    unfold netStep at h0
    rw [if_pos hc] at h0
    norm_num at h0
  · intro hlt
    unfold netStep
    rw [if_neg (not_le.mpr hlt)]

/-! ## The two-step energy and its descent -/

/-- The Goles–Olivos energy of a consecutive pair of states. -/
noncomputable def pairEnergy (W : Matrix α α ℝ) (θ : α → ℝ) (x y : α → ℝ) :
    ℝ :=
  -(y ⬝ᵥ (W *ᵥ x)) + θ ⬝ᵥ (x + y)

/-- For symmetric `W` the quadratic form is symmetric in its arguments. -/
lemma dotProduct_mulVec_symm {W : Matrix α α ℝ} (hW : W.IsSymm)
    (u v : α → ℝ) : u ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ (W *ᵥ u) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show W j i = W i j from hW.apply i j]
  ring

/-- The energy drop across one step, as a sum of per-coordinate terms.
Stated for an arbitrary successor `y`; symmetry of `W` is what makes the
telescoping work. -/
lemma pairEnergy_diff {W : Matrix α α ℝ} (hW : W.IsSymm) (θ x x' y : α → ℝ) :
    pairEnergy W θ x x' - pairEnergy W θ x' y
      = ∑ i, (y i - x i) * ((W *ᵥ x') i - θ i) := by
  have expand : ∑ i, (y i - x i) * ((W *ᵥ x') i - θ i)
      = (∑ i, y i * (W *ᵥ x') i) - (∑ i, x i * (W *ᵥ x') i)
        - ((∑ i, θ i * y i) - (∑ i, θ i * x i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold pairEnergy
  rw [expand, dotProduct_mulVec_symm hW x' x]
  simp only [dotProduct, Pi.add_apply, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Each per-coordinate term is nonnegative when the successor is produced
by `netStep` and the predecessor is Boolean: firing coordinates have net
input at or above threshold, silent ones strictly below. -/
lemma coord_term_nonneg {W : Matrix α α ℝ} {θ x x' : α → ℝ}
    (hx : IsBooleanVec x) (i : α) :
    0 ≤ (netStep W θ x' i - x i) * ((W *ᵥ x') i - θ i) := by
  unfold netStep
  split_ifs with h
  · have h1 : 0 ≤ 1 - x i := by linarith [hx.le_one i]
    have h2 : 0 ≤ (W *ᵥ x') i - θ i := by linarith
    exact mul_nonneg h1 h2
  · have h1 : 0 - x i ≤ 0 := by linarith [hx.nonneg i]
    have h2 : (W *ᵥ x') i - θ i ≤ 0 := by linarith [not_le.mp h]
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

/-- A `1 → 0` flip forces a strictly positive term: silence needs the net
input strictly below threshold. -/
lemma coord_term_pos {W : Matrix α α ℝ} {θ x x' : α → ℝ} {i : α}
    (hx1 : x i = 1) (h0 : netStep W θ x' i = 0) :
    0 < (netStep W θ x' i - x i) * ((W *ᵥ x') i - θ i) := by
  have hlt : (W *ᵥ x') i < θ i := netStep_eq_zero_iff.mp h0
  rw [h0, hx1]
  nlinarith

/-! ## Orbits -/

/-- The synchronous orbit of the network. -/
noncomputable def orbit (W : Matrix α α ℝ) (θ x₀ : α → ℝ) (t : ℕ) : α → ℝ :=
  (netStep W θ)^[t] x₀

lemma orbit_succ (W : Matrix α α ℝ) (θ x₀ : α → ℝ) (t : ℕ) :
    orbit W θ x₀ (t + 1) = netStep W θ (orbit W θ x₀ t) :=
  Function.iterate_succ_apply' (netStep W θ) t x₀

lemma orbit_isBooleanVec {W : Matrix α α ℝ} {θ x₀ : α → ℝ}
    (hx₀ : IsBooleanVec x₀) (t : ℕ) : IsBooleanVec (orbit W θ x₀ t) := by
  cases t with
  | zero => exact hx₀
  | succ s =>
    rw [orbit_succ]
    exact isBooleanVec_netStep W θ _

lemma orbit_add (W : Matrix α α ℝ) (θ x₀ : α → ℝ) (s t : ℕ) :
    orbit W θ x₀ (s + t) = (netStep W θ)^[t] (orbit W θ x₀ s) := by
  unfold orbit
  rw [Nat.add_comm s t, Function.iterate_add_apply]

/-- The energy is non-increasing along the orbit. -/
lemma energy_antitone {W : Matrix α α ℝ} {θ x₀ : α → ℝ} (hW : W.IsSymm)
    (hx₀ : IsBooleanVec x₀) (t : ℕ) :
    pairEnergy W θ (orbit W θ x₀ (t + 1)) (orbit W θ x₀ (t + 2))
      ≤ pairEnergy W θ (orbit W θ x₀ t) (orbit W θ x₀ (t + 1)) := by
  have hdiff := pairEnergy_diff hW θ (orbit W θ x₀ t) (orbit W θ x₀ (t + 1))
    (orbit W θ x₀ (t + 2))
  have hnn : 0 ≤ ∑ i, (orbit W θ x₀ (t + 2) i - orbit W θ x₀ t i)
      * ((W *ᵥ orbit W θ x₀ (t + 1)) i - θ i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [show orbit W θ x₀ (t + 2) = netStep W θ (orbit W θ x₀ (t + 1)) from
      orbit_succ W θ x₀ (t + 1)]
    exact coord_term_nonneg (orbit_isBooleanVec hx₀ t) i
  linarith

/-- **Plateau lemma.** If the energy does not drop across a step, states can
only flip `0 → 1`: the orbit moves up the coordinatewise order. -/
lemma le_of_plateau {W : Matrix α α ℝ} {θ x₀ : α → ℝ} (hW : W.IsSymm)
    (hx₀ : IsBooleanVec x₀) {t : ℕ}
    (h : pairEnergy W θ (orbit W θ x₀ (t + 1)) (orbit W θ x₀ (t + 2))
       = pairEnergy W θ (orbit W θ x₀ t) (orbit W θ x₀ (t + 1))) :
    orbit W θ x₀ t ≤ orbit W θ x₀ (t + 2) := by
  have hdiff := pairEnergy_diff hW θ (orbit W θ x₀ t) (orbit W θ x₀ (t + 1))
    (orbit W θ x₀ (t + 2))
  rw [h, sub_self] at hdiff
  have hsucc : orbit W θ x₀ (t + 2) = netStep W θ (orbit W θ x₀ (t + 1)) :=
    orbit_succ W θ x₀ (t + 1)
  have hnn : ∀ i ∈ Finset.univ,
      0 ≤ (orbit W θ x₀ (t + 2) i - orbit W θ x₀ t i)
        * ((W *ᵥ orbit W θ x₀ (t + 1)) i - θ i) := by
    intro i _
    rw [hsucc]
    exact coord_term_nonneg (orbit_isBooleanVec hx₀ t) i
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff.symm
  intro i
  rcases orbit_isBooleanVec hx₀ t i with h0 | h1
  · rw [h0]
    exact (orbit_isBooleanVec hx₀ (t + 2)).nonneg i
  · rw [h1]
    rcases orbit_isBooleanVec hx₀ (t + 2) i with g0 | g1
    · exfalso
      have g0' : netStep W θ (orbit W θ x₀ (t + 1)) i = 0 := by
        rw [← hsucc]
        exact g0
      have hpos := coord_term_pos (x := orbit W θ x₀ t) h1 g0'
      have hzero := hterms i (Finset.mem_univ i)
      rw [hsucc] at hzero
      linarith
    · rw [g1]

/-! ## The theorem: eventual period at most two -/

/-- **Goles–Olivos (1981).** A synchronous threshold network with symmetric
weights is eventually periodic with period at most 2: from some time on,
`x_{t+2} = x_t` — every orbit ends in a fixed point or a 2-cycle. -/
theorem netStep_eventually_two_periodic {W : Matrix α α ℝ} {θ x₀ : α → ℝ}
    (hW : W.IsSymm) (hx₀ : IsBooleanVec x₀) :
    ∃ T, ∀ t, T ≤ t →
      orbit W θ x₀ (t + 2) = orbit W θ x₀ t := by
  -- The ordered case: a repeated state yields the conclusion.
  have key : ∀ s₁ s₂ : ℕ, s₁ < s₂ → orbit W θ x₀ s₁ = orbit W θ x₀ s₂ →
      ∃ T, ∀ t, T ≤ t → orbit W θ x₀ (t + 2) = orbit W θ x₀ t := by
    intro s₁ s₂ hlt horb
    set p := s₂ - s₁ with hp
    have hp1 : 1 ≤ p := by omega
    -- Periodicity from the repeat onward.
    have hper : ∀ t, s₁ ≤ t → orbit W θ x₀ (t + p) = orbit W θ x₀ t := by
      intro t ht
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
      have h1 : s₁ + s + p = s₂ + s := by omega
      rw [h1, orbit_add W θ x₀ s₂ s, orbit_add W θ x₀ s₁ s, horb]
    -- Energy along the orbit, constant from the repeat onward.
    set e : ℕ → ℝ :=
      fun t => pairEnergy W θ (orbit W θ x₀ t) (orbit W θ x₀ (t + 1))
      with he
    have hanti : Antitone e :=
      antitone_nat_of_succ_le fun t => energy_antitone hW hx₀ t
    have heper : ∀ t, s₁ ≤ t → e (t + p) = e t := by
      intro t ht
      simp only [he]
      rw [show t + p + 1 = (t + 1) + p from by omega, hper t ht,
        hper (t + 1) (by omega)]
    have heconst : ∀ t, s₁ ≤ t → e (t + 1) = e t := by
      intro t ht
      have h1 : e (t + 1) ≤ e t := hanti (by omega : t ≤ t + 1)
      have h2 : e (t + p) ≤ e (t + 1) := hanti (by omega : t + 1 ≤ t + p)
      have h3 : e (t + p) = e t := heper t ht
      linarith
    -- Plateau order, iterated along the cycle.
    have hplateau : ∀ t, s₁ ≤ t →
        orbit W θ x₀ t ≤ orbit W θ x₀ (t + 2) := by
      intro t ht
      have hc := heconst t ht
      simp only [he] at hc
      exact le_of_plateau hW hx₀ hc
    have hchain : ∀ t, s₁ ≤ t → ∀ k,
        orbit W θ x₀ t ≤ orbit W θ x₀ (t + 2 * k) := by
      intro t ht k
      induction k with
      | zero => simp
      | succ m ih =>
        refine le_trans ih ?_
        rw [show t + 2 * (m + 1) = (t + 2 * m) + 2 from by omega]
        exact hplateau (t + 2 * m) (by omega)
    -- Close the loop: up the order all the way around the cycle.
    refine ⟨s₁, fun t ht => ?_⟩
    have hup : orbit W θ x₀ t ≤ orbit W θ x₀ (t + 2) := hplateau t ht
    have hdown : orbit W θ x₀ (t + 2) ≤ orbit W θ x₀ t := by
      have h2p : orbit W θ x₀ (t + 2 * p) = orbit W θ x₀ t := by
        rw [show t + 2 * p = (t + p) + p from by omega,
          hper (t + p) (by omega), hper t ht]
      calc orbit W θ x₀ (t + 2)
          ≤ orbit W θ x₀ ((t + 2) + 2 * (p - 1)) :=
            hchain (t + 2) (by omega) (p - 1)
        _ = orbit W θ x₀ (t + 2 * p) := by
            rw [show (t + 2) + 2 * (p - 1) = t + 2 * p from by omega]
        _ = orbit W θ x₀ t := h2p
    exact le_antisymm hdown hup
  -- Pigeonhole: the orbit revisits a state.
  obtain ⟨t₁, t₂, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun t : ℕ => (fun i => decide (orbit W θ x₀ t i = 1) : α → Bool))
  have hstate : orbit W θ x₀ t₁ = orbit W θ x₀ t₂ := by
    refine (orbit_isBooleanVec hx₀ t₁).ext_one (orbit_isBooleanVec hx₀ t₂)
      fun i => ?_
    exact decide_eq_decide.mp (congrFun heq i)
  rcases Nat.lt_or_ge t₁ t₂ with hlt | hge
  · exact key t₁ t₂ hlt hstate
  · exact key t₂ t₁ (by omega) hstate.symm

/-! ## Bridge: the repository's Heaviside dynamics is a threshold network -/

/-- For Boolean `W` and Boolean input, the Heaviside reading
`step ∘ (W *ᵥ ·)` used throughout this repository is exactly the threshold
network with all thresholds `1`: the net input is a count, so `0 < s` and
`1 ≤ s` agree. -/
lemma step_mulVec_eq_netStep_one {W : Matrix α α ℝ} {x : α → ℝ}
    (hW : IsBooleanMatrix W) (hx : IsBooleanVec x) :
    (fun i => step ((W *ᵥ x) i)) = netStep W (fun _ => 1) x := by
  funext i
  have hterm : ∀ j, 0 ≤ W i j * x j := fun j =>
    mul_nonneg (hW.nonneg i j) (hx.nonneg j)
  have hkey : 0 < (W *ᵥ x) i ↔ (1 : ℝ) ≤ (W *ᵥ x) i := by
    constructor
    · intro hpos
      rw [show (W *ᵥ x) i = ∑ j, W i j * x j from rfl] at hpos ⊢
      have hlt : ∑ _j : α, (0 : ℝ) < ∑ j, W i j * x j := by simpa using hpos
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt hlt
      have hj1 : W i j * x j = 1 := by
        rcases hW i j with h | h <;> rcases hx j with g | g <;> simp_all
      calc (1 : ℝ) = W i j * x j := hj1.symm
        _ ≤ ∑ k, W i k * x k :=
            Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ j)
    · intro h1
      linarith
  unfold step netStep
  by_cases h : 0 < (W *ᵥ x) i
  · rw [if_pos h, if_pos (hkey.mp h)]
  · rw [if_neg h, if_neg fun hc => h (hkey.mpr hc)]

/-- **The repository's own dynamics ends in a fixed point or 2-cycle.**
Iterating einsum + step with a symmetric Boolean matrix — the tensor-logic
inference step run autonomously — is eventually periodic with period ≤ 2. -/
theorem step_dynamics_eventually_two_periodic {W : Matrix α α ℝ}
    {x₀ : α → ℝ} (hWs : W.IsSymm) (hWb : IsBooleanMatrix W)
    (hx₀ : IsBooleanVec x₀) :
    ∃ T, ∀ t, T ≤ t →
      (fun x => fun i => step ((W *ᵥ x) i))^[t + 2] x₀
        = (fun x => fun i => step ((W *ᵥ x) i))^[t] x₀ := by
  have hagree : ∀ t : ℕ,
      (fun x => fun i => step ((W *ᵥ x) i))^[t] x₀
        = orbit W (fun _ => 1) x₀ t := by
    intro t
    induction t with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih, orbit_succ]
      exact step_mulVec_eq_netStep_one hWb (orbit_isBooleanVec hx₀ s)
  obtain ⟨T, hT⟩ := netStep_eventually_two_periodic (θ := fun _ => 1) hWs hx₀
  exact ⟨T, fun t ht => by rw [hagree (t + 2), hagree t]; exact hT t ht⟩

end VectorLogic
