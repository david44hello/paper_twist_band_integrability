-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.StepSchedule

universe u v

/-!
The iteration of Sections 4–6 after the losses in the one-step estimates
have been bounded by `C * A ^ j`.

The state and its error parameter are kept separate. In particular, the
error parameter may be an upper bound for a residual measured in norms
that depend on the stage.

The threshold `θ` specifies when the one-step construction is available.
The geometric envelope closes under the quadratic estimate whenever
`C * δ * (2 * A) ≤ 1`. The total change is then at most `2 * (C * δ)`.
-/

/-- The prescribed upper bound for the error at stage `j`. -/
def envelope (A δ : ℝ) (j : ℕ) : ℝ :=
  δ / (2 * A) ^ j

/-- The upper bound for a single change at stage `j`. -/
def budget (C δ : ℝ) (j : ℕ) : ℝ :=
  C * δ * (1 / 2 : ℝ) ^ j

/-- Explicit numerical conditions on the initial error allowance.
The usual case `1 ≤ A` satisfies the growth condition. -/
structure Smallness (C A δ θ : ℝ) : Prop where
  coeff : 0 ≤ C
  growth : 1 < 2 * A
  initial : 0 ≤ δ
  safe : C * δ < θ
  absorb : C * δ * (2 * A) ≤ 1

variable {C A δ θ : ℝ}

/-- The smallness conditions can be met with any prescribed positive
upper bound on the total change. -/
theorem exists_smallness (hC : 0 ≤ C) (hA : 1 < 2 * A)
    (hθ : 0 < θ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ Smallness C A δ θ ∧ 2 * (C * δ) < η := by
  have ha : 0 < 2 * A := zero_lt_one.trans hA
  let r : ℝ := min θ (min (1 / (2 * A)) (η / 2))
  have hr : 0 < r :=
    lt_min hθ (lt_min (div_pos zero_lt_one ha) (by positivity))
  let d : ℝ := r / (C + 1)
  have hd : 0 < d := div_pos hr (by positivity)
  have hcd : C * d < r := by
    calc
      C * d < (C + 1) * d :=
        mul_lt_mul_of_pos_right (by linarith) hd
      _ = r := by
        rw [mul_comm]
        exact div_mul_cancel₀ r (by positivity : C + 1 ≠ 0)
  have hs : C * d < θ := hcd.trans_le (min_le_left _ _)
  have hm : C * d < min (1 / (2 * A)) (η / 2) :=
    hcd.trans_le (min_le_right _ _)
  have hc : C * d < 1 / (2 * A) := hm.trans_le (min_le_left _ _)
  have he : C * d < η / 2 := hm.trans_le (min_le_right _ _)
  exact ⟨d, hd, ⟨hC, hA, hd.le, hs, (le_div_iff₀ ha).mp hc.le⟩,
    by linarith⟩

@[simp]
theorem envelope_zero (A δ : ℝ) : envelope A δ 0 = δ := by
  simp [envelope]

@[simp]
theorem budget_zero (C δ : ℝ) : budget C δ 0 = C * δ := by
  simp [budget]

theorem envelope_succ (A δ : ℝ) (j : ℕ) :
    envelope A δ (j + 1) = envelope A δ j / (2 * A) := by
  simp [envelope, pow_succ, div_div, mul_comm, mul_left_comm, mul_assoc]

theorem budget_succ (C δ : ℝ) (j : ℕ) :
    budget C δ (j + 1) = budget C δ j / 2 := by
  unfold budget
  rw [pow_succ]
  ring

theorem envelope_nonneg (hδ : 0 ≤ δ) (hA : 0 < A) (j : ℕ) :
    0 ≤ envelope A δ j := by
  unfold envelope
  positivity

theorem budget_nonneg (hC : 0 ≤ C) (hδ : 0 ≤ δ) (j : ℕ) :
    0 ≤ budget C δ j := by
  unfold budget
  positivity

theorem budget_le (hC : 0 ≤ C) (hδ : 0 ≤ δ) (j : ℕ) :
    budget C δ j ≤ C * δ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [budget_succ]
    linarith [mul_nonneg hC hδ]

/-- The growth of the losses cancels against the factor `A ^ j`
in the denominator of the envelope. -/
theorem weighted_envelope (C A δ : ℝ) (hA : 0 < A) (j : ℕ) :
    C * A ^ j * envelope A δ j = budget C δ j := by
  unfold envelope budget
  rw [mul_pow, div_pow, one_pow]
  field_simp <;> ring

/-- The scalar induction step. It simultaneously bounds the change,
verifies the hypothesis needed to take a step, and closes the next
error estimate. -/
theorem Smallness.control (s : Smallness C A δ θ)
    {j : ℕ} {e : ℝ} (he : 0 ≤ e) (hb : e ≤ envelope A δ j) :
    C * A ^ j * e ≤ budget C δ j ∧
    C * A ^ j * e < θ ∧
    C * A ^ j * e ^ 2 ≤ envelope A δ (j + 1) := by
  have hA : 0 < A := by linarith [s.growth]
  have hp : 0 < 2 * A := by positivity
  have h : C * A ^ j * e ≤ budget C δ j := by
    rw [← weighted_envelope C A δ hA j]
    exact mul_le_mul_of_nonneg_left hb
      (mul_nonneg s.coeff (pow_nonneg hA.le j))
  have hd : C * A ^ j * e ≤ C * δ :=
    h.trans (budget_le s.coeff s.initial j)
  refine ⟨h, hd.trans_lt s.safe, ?_⟩
  have hf : C * A ^ j * e * (2 * A) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hd hp.le).trans s.absorb
  rw [envelope_succ, le_div_iff₀ hp]
  calc
    C * A ^ j * e ^ 2 * (2 * A) =
        C * A ^ j * e * (2 * A) * e := by ring
    _ ≤ 1 * e := mul_le_mul_of_nonneg_right hf he
    _ ≤ envelope A δ j := by simpa only [one_mul] using hb

/-- A scalar version applicable to any already constructed error sequence. -/
theorem error_le_envelope (s : Smallness C A δ θ)
    {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) (h₀ : e 0 ≤ δ)
    (hquad : ∀ j, e (j + 1) ≤ C * A ^ j * (e j) ^ 2) :
    ∀ j, e j ≤ envelope A δ j := by
  intro j
  induction j with
  | zero => simpa using h₀
  | succ j ih =>
    exact (hquad j).trans (s.control (he j) ih).2.2

theorem envelope_tendsto_zero (hA : 1 < 2 * A) (δ : ℝ) :
    Tendsto (envelope A δ) atTop (𝓝 0) := by
  have hp : 0 < 2 * A := zero_lt_one.trans hA
  have hr : 1 / (2 * A) < 1 := by
    rw [div_lt_iff₀ hp, one_mul]
    exact hA
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg zero_le_one hp.le) hr
  have hfun : envelope A δ = fun j : ℕ => δ * (1 / (2 * A)) ^ j := by
    funext j
    unfold envelope
    rw [div_pow, one_pow]
    simp only [div_eq_mul_inv, one_mul]
  rw [hfun]
  simpa only [mul_zero] using ht.const_mul δ

theorem budget_tendsto_zero (C δ : ℝ) :
    Tendsto (budget C δ) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  change Tendsto (fun j : ℕ => C * δ * (1 / 2 : ℝ) ^ j) atTop (𝓝 0)
  simpa only [mul_zero] using ht.const_mul (C * δ)

/-- The exact sum of the allowances on the stages `m, ..., m+n-1`. -/
theorem sum_budget (C δ : ℝ) (m n : ℕ) :
    (∑ k ∈ Finset.range n, budget C δ (m + k)) =
      2 * budget C δ m - 2 * budget C δ (m + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_succ, budget_succ]
    ring

/-- Every finite tail of the changes is bounded by twice its first
allowance, independently of the number of steps taken. -/
theorem sum_le_budget (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    {d : ℕ → ℝ} (hd : ∀ j, d j ≤ budget C δ j) (m n : ℕ) :
    (∑ k ∈ Finset.range n, d (m + k)) ≤ 2 * budget C δ m := by
  calc
    (∑ k ∈ Finset.range n, d (m + k)) ≤
        ∑ k ∈ Finset.range n, budget C δ (m + k) :=
      Finset.sum_le_sum fun k _ => hd (m + k)
    _ = 2 * budget C δ m - 2 * budget C δ (m + n) :=
      sum_budget C δ m n
    _ ≤ 2 * budget C δ m :=
      sub_le_self _ (mul_nonneg (by norm_num)
        (budget_nonneg hC hδ (m + n)))

/-- For nonnegative changes the entire series converges and satisfies
the same bound as the finite partial sums. -/
theorem summable_of_budget (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    {d : ℕ → ℝ} (h₀ : ∀ j, 0 ≤ d j)
    (hd : ∀ j, d j ≤ budget C δ j) :
    Summable d ∧ (∑' j, d j) ≤ 2 * (C * δ) := by
  have hg : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb : Summable (budget C δ) := hg.mul_left (C * δ)
  have hs : Summable d := Summable.of_nonneg_of_le h₀ hd hb
  refine ⟨hs, ?_⟩
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun n => by
    simpa using sum_le_budget hC hδ hd 0 n

/-! ### Construction of the iteration -/

variable {X : Type u}

/-- The one-step hypothesis. The predicate `Good` can incorporate the
domain, margins, and auxiliary estimates available at each stage.
The function `cost` measures the change made by a single step. -/
def CanStep (Good : ℕ → X → ℝ → Prop) (cost : ℕ → X → X → ℝ)
    (C A θ : ℝ) : Prop :=
  ∀ (j : ℕ) (x : X) (e : ℝ),
    Good j x e → 0 ≤ e → C * A ^ j * e < θ →
    ∃ (y : X) (e' : ℝ),
      Good (j + 1) y e' ∧
      0 ≤ e' ∧
      e' ≤ C * A ^ j * e ^ 2 ∧
      cost j x y ≤ C * A ^ j * e

/-- The local properties of a sequence of actual steps. -/
structure Run (Good : ℕ → X → ℝ → Prop) (cost : ℕ → X → X → ℝ)
    (C A : ℝ) (x : ℕ → X) (e : ℕ → ℝ) : Prop where
  good : ∀ j, Good j (x j) (e j)
  nonneg : ∀ j, 0 ≤ e j
  quadratic : ∀ j, e (j + 1) ≤ C * A ^ j * (e j) ^ 2
  cost_le : ∀ j, cost j (x j) (x (j + 1)) ≤ C * A ^ j * e j

variable {Good : ℕ → X → ℝ → Prop} {cost : ℕ → X → X → ℝ}
variable {x₀ : X} {e₀ : ℝ}

/-- Starting from one good state, choose all successive states.
The induction carries the envelope bound so that the next application
of the one-step hypothesis is always justified. -/
theorem exists_iteration (s : Smallness C A δ θ)
    (hstep : CanStep Good cost C A θ)
    (hgood : Good 0 x₀ e₀) (he₀ : 0 ≤ e₀) (hinit : e₀ ≤ δ) :
    ∃ (x : ℕ → X) (e : ℕ → ℝ),
      x 0 = x₀ ∧
      e 0 = e₀ ∧
      Run Good cost C A x e ∧
      (∀ j, e j ≤ envelope A δ j) ∧
      (∀ j, C * A ^ j * e j < θ) ∧
      (∀ j, cost j (x j) (x (j + 1)) ≤ budget C δ j) ∧
      (∀ m n : ℕ,
        (∑ k ∈ Finset.range n,
          cost (m + k) (x (m + k)) (x (m + k + 1))) ≤
            2 * budget C δ m) ∧
      Tendsto e atTop (𝓝 0) := by
  let S : ℕ → Type u := fun j =>
    {p : X × ℝ //
      Good j p.1 p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ envelope A δ j}
  have hnext : ∀ (j : ℕ) (p : S j), ∃ q : S (j + 1),
      q.val.2 ≤ C * A ^ j * p.val.2 ^ 2 ∧
      cost j p.val.1 q.val.1 ≤ C * A ^ j * p.val.2 := by
    intro j p
    obtain ⟨hg, hp, hb⟩ := p.property
    obtain ⟨_, ht, hq⟩ := s.control hp hb
    obtain ⟨y, r, hy, hr, hrq, hc⟩ :=
      hstep j p.val.1 p.val.2 hg hp ht
    exact ⟨⟨(y, r), hy, hr, hrq.trans hq⟩, hrq, hc⟩
  let start : S 0 :=
    ⟨(x₀, e₀), hgood, he₀, by simpa using hinit⟩
  let advance : (j : ℕ) → S j → S (j + 1) :=
    fun j p => Classical.choose (hnext j p)
  let z : (j : ℕ) → S j :=
    Nat.rec (motive := S) start advance
  let x : ℕ → X := fun j => (z j).val.1
  let e : ℕ → ℝ := fun j => (z j).val.2
  have hlink (j : ℕ) :
      e (j + 1) ≤ C * A ^ j * (e j) ^ 2 ∧
      cost j (x j) (x (j + 1)) ≤ C * A ^ j * e j :=
    Classical.choose_spec (hnext j (z j))
  have hrun : Run Good cost C A x e :=
    ⟨fun j => (z j).property.1,
     fun j => (z j).property.2.1,
     fun j => (hlink j).1,
     fun j => (hlink j).2⟩
  have henv (j : ℕ) : e j ≤ envelope A δ j :=
    (z j).property.2.2
  have hcost (j : ℕ) :
      cost j (x j) (x (j + 1)) ≤ budget C δ j :=
    (hrun.cost_le j).trans (s.control (hrun.nonneg j) (henv j)).1
  refine ⟨x, e, rfl, rfl, hrun, henv, ?_, hcost, ?_, ?_⟩
  · exact fun j => (s.control (hrun.nonneg j) (henv j)).2.1
  · exact sum_le_budget s.coeff s.initial
      (d := fun j => cost j (x j) (x (j + 1))) hcost
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (envelope_tendsto_zero s.growth δ)
      hrun.nonneg henv

/-- Stop at the first stage where the error is strictly below the
requested accuracy. The bound for the accumulated change is independent
of that accuracy. The stopping index may be zero. -/
theorem first_accurate (s : Smallness C A δ θ)
    (hstep : CanStep Good cost C A θ)
    (hgood : Good 0 x₀ e₀) (he₀ : 0 ≤ e₀) (hinit : e₀ ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : ℕ → X) (e : ℕ → ℝ) (n : ℕ),
      x 0 = x₀ ∧
      e 0 = e₀ ∧
      (∀ j ≤ n,
        Good j (x j) (e j) ∧ 0 ≤ e j ∧ e j ≤ envelope A δ j) ∧
      (∀ j < n,
        ε ≤ e j ∧
        C * A ^ j * e j < θ ∧
        e (j + 1) ≤ C * A ^ j * (e j) ^ 2 ∧
        cost j (x j) (x (j + 1)) ≤ C * A ^ j * e j) ∧
      e n < ε ∧
      (∑ j ∈ Finset.range n, cost j (x j) (x (j + 1))) ≤
        2 * (C * δ) := by
  classical
  obtain ⟨x, e, hx, he, hr, hb, hs, _, hsum, ht⟩ :=
    exists_iteration s hstep hgood he₀ hinit
  have hev : ∀ᶠ n in atTop, e n < ε :=
    ht.eventually (gt_mem_nhds hε)
  have hex : ∃ n, e n < ε := hev.exists
  let n := Nat.find hex
  refine ⟨x, e, n, hx, he, ?_, ?_, Nat.find_spec hex, ?_⟩
  · intro j _
    exact ⟨hr.good j, hr.nonneg j, hb j⟩
  · intro j hj
    have hprev : ε ≤ e j := le_of_not_gt (Nat.find_min hex hj)
    exact ⟨hprev, hs j, hr.quadratic j, hr.cost_le j⟩
  · simpa using hsum 0 n

/-! ### Metric convergence -/

section Metric

variable [MetricSpace X]

/-- The triangle inequality along a finite portion of a sequence. -/
theorem dist_le_path_sum (x : ℕ → X) (m n : ℕ) :
    dist (x m) (x (m + n)) ≤
      ∑ k ∈ Finset.range n, dist (x (m + k)) (x (m + k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_succ]
    exact (dist_triangle (x m) (x (m + n)) (x (m + n + 1))).trans
      (add_le_add ih le_rfl)

/-- A bound for the distance between any two ordered stages. -/
theorem dist_le_tail (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    {x : ℕ → X}
    (hd : ∀ j, dist (x j) (x (j + 1)) ≤ budget C δ j)
    {m n : ℕ} (hmn : m ≤ n) :
    dist (x m) (x n) ≤ 2 * budget C δ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact (dist_le_path_sum x m k).trans
    (sum_le_budget hC hδ
      (d := fun j => dist (x j) (x (j + 1))) hd m k)

/-- Completeness is unnecessary for the Cauchy estimate. -/
theorem cauchy_of_budget (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    {x : ℕ → X}
    (hd : ∀ j, dist (x j) (x (j + 1)) ≤ budget C δ j) :
    CauchySeq x := by
  have ht : Tendsto (fun j => 2 * budget C δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (budget_tendsto_zero C δ).const_mul (2 : ℝ)
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  have hev : ∀ᶠ j in atTop, 2 * budget C δ j < ε :=
    ht.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, ?_⟩
  intro m hm n hn
  rcases le_total m n with hmn | hnm
  · exact (dist_le_tail hC hδ hd hmn).trans_lt (hN m hm)
  · rw [dist_comm]
    exact (dist_le_tail hC hδ hd hnm).trans_lt (hN n hn)

/-- The finite tail estimate passes to any limit of the sequence. -/
theorem dist_limit_le (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    {x : ℕ → X} {z : X}
    (hd : ∀ j, dist (x j) (x (j + 1)) ≤ budget C δ j)
    (hz : Tendsto x atTop (𝓝 z)) (m : ℕ) :
    dist (x m) z ≤ 2 * budget C δ m := by
  have ht : Tendsto (fun n => dist (x m) (x n)) atTop
      (𝓝 (dist (x m) z)) :=
    tendsto_const_nhds.dist hz
  apply le_of_tendsto ht
  exact eventually_atTop.mpr
    ⟨m, fun n hn => dist_le_tail hC hδ hd hn⟩

/-- Infinite iteration in a complete metric space. The error tends to
zero, the successive distances have a summable majorant, and the limit
lies within the stated tail allowance of every iterate. -/
theorem metric_iteration [CompleteSpace X]
    (s : Smallness C A δ θ)
    (hstep : CanStep Good (fun _ x y => dist x y) C A θ)
    (hgood : Good 0 x₀ e₀) (he₀ : 0 ≤ e₀) (hinit : e₀ ≤ δ) :
    ∃ (x : ℕ → X) (e : ℕ → ℝ) (z : X),
      x 0 = x₀ ∧
      e 0 = e₀ ∧
      Run Good (fun _ x y => dist x y) C A x e ∧
      (∀ j, e j ≤ envelope A δ j) ∧
      (∀ j, C * A ^ j * e j < θ) ∧
      (∀ j, dist (x j) (x (j + 1)) ≤ budget C δ j) ∧
      Tendsto e atTop (𝓝 0) ∧
      Summable (fun j => dist (x j) (x (j + 1))) ∧
      (∑' j, dist (x j) (x (j + 1))) ≤ 2 * (C * δ) ∧
      CauchySeq x ∧
      Tendsto x atTop (𝓝 z) ∧
      (∀ j, dist (x j) z ≤ 2 * budget C δ j) ∧
      dist x₀ z ≤ 2 * (C * δ) := by
  obtain ⟨x, e, hx, he, hr, hb, hs, hd, _, ht⟩ :=
    exists_iteration s hstep hgood he₀ hinit
  have hdist (j : ℕ) :
      dist (x j) (x (j + 1)) ≤ budget C δ j := hd j
  have hc : CauchySeq x :=
    cauchy_of_budget s.coeff s.initial hdist
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨hsum, htotal⟩ :=
    summable_of_budget s.coeff s.initial
      (d := fun j => dist (x j) (x (j + 1)))
      (fun _ => dist_nonneg) hdist
  have htail (j : ℕ) : dist (x j) z ≤ 2 * budget C δ j :=
    dist_limit_le s.coeff s.initial hdist hz j
  refine ⟨x, e, z, hx, he, hr, hb, hs, hdist, ht, hsum, htotal,
    hc, hz, htail, ?_⟩
  simpa only [hx, budget_zero] using htail 0

/-- Identification of the limit when the error parameters dominate a
continuous residual in a fixed normed space. This is the additional
hypothesis needed to pass from convergence to an exact equation. -/
theorem residual_eq_zero {Y : Type v} [NormedAddCommGroup Y]
    {R : X → Y} {x : ℕ → X} {e : ℕ → ℝ} {z : X}
    (hx : Tendsto x atTop (𝓝 z))
    (he : Tendsto e atTop (𝓝 0))
    (hR : ContinuousAt R z)
    (hb : ∀ j, ‖R (x j)‖ ≤ e j) :
    R z = 0 := by
  have hzero : Tendsto (fun j => ‖R (x j)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds he (fun j => norm_nonneg (R (x j))) hb
  have hlim : Tendsto (fun j => ‖R (x j)‖) atTop (𝓝 ‖R z‖) :=
    (hR.tendsto.comp hx).norm
  exact norm_eq_zero.mp (tendsto_nhds_unique hlim hzero)

end Metric

end TwistBand.StepSchedule