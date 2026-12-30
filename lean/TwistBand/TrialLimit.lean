-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import TwistBand.Trial
public import TwistBand.FixedWidth
public import TwistBand.HorizontalRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division
open scoped ComplexConjugate

private lemma trial_geom_zero (C : ℝ) :
    Tendsto (fun n : ℕ => 2*C*(1/2:ℝ)^n) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [mul_zero] using hp.const_mul (2*C)

private lemma trial_geom_limit {u : ℕ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hstep : ∀ n, ‖u (n+1) - u n‖ ≤ C*(1/2:ℝ)^n) :
    ∃ w : ℂ, Tendsto u atTop (𝓝 w) ∧
      ∀ n, dist (u n) w ≤ 2*C*(1/2:ℝ)^n := by
  let B : ℕ → ℝ := fun n => 2*C*(1/2:ℝ)^n
  have hB : Tendsto B atTop (𝓝 0) := trial_geom_zero C
  have htail (n m : ℕ) (hnm : n ≤ m) :
      dist (u n) (u m) ≤ B n - B m := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      calc
        dist (u n) (u (m+1)) ≤
            dist (u n) (u m) + dist (u m) (u (m+1)) :=
          dist_triangle _ _ _
        _ ≤ (B n - B m) + C*(1/2:ℝ)^m := by
          apply add_le_add ih
          rw [dist_comm, dist_eq_norm]
          exact hstep m
        _ = B n - B (m+1) := by
          dsimp [B]
          rw [pow_succ]
          ring
  have hbound (n m : ℕ) (hnm : n ≤ m) :
      dist (u n) (u m) ≤ B n := by
    have hm : 0 ≤ B m := by
      dsimp [B]
      positivity
    exact (htail n m hnm).trans (sub_le_self _ hm)
  have hcu : CauchySeq u := by
    refine Metric.cauchySeq_iff.2 ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hB).2 ε hε)
    refine ⟨N, ?_⟩
    intro m hm n hn
    rcases le_total m n with hmn | hnm
    · exact lt_of_le_of_lt (hbound m n hmn) (hN m hm)
    · rw [dist_comm]
      exact lt_of_le_of_lt (hbound n m hnm) (hN n hn)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨w, hw, ?_⟩
  intro n
  have ht : Tendsto (fun m => dist (u n) (u m)) atTop
      (𝓝 (dist (u n) w)) :=
    tendsto_const_nhds.dist hw
  exact le_of_tendsto ht (eventually_atTop.2 ⟨n, hbound n⟩)

private lemma trial_uniform_limit {r C : ℝ} {V : ℕ → Fn}
    (hc : 0 ≤ C)
    (hstep : ∀ j, ∀ z ∈ strip r, ‖V (j+1) z - V j z‖ ≤ C*(1/2:ℝ)^j) :
    ∃ W : Fn, (∀ z ∉ strip r, W z = z) ∧
      (∀ z ∈ strip r, Tendsto (fun j => V j z) atTop (𝓝 (W z))) ∧
      TendstoLocallyUniformlyOn V W atTop (openStrip r) := by
  classical
  have hlim (z : ℂ) (hz : z ∈ strip r) :
      ∃ w : ℂ, Tendsto (fun j => V j z) atTop (𝓝 w) ∧
        ∀ n, dist (V n z) w ≤ 2*C*(1/2:ℝ)^n :=
    trial_geom_limit (u := fun j => V j z) hc (fun j => hstep j z hz)
  choose F hF using hlim
  let W : Fn := fun z => if hz : z ∈ strip r then F z hz else z
  have hWin (z : ℂ) (hz : z ∈ strip r) : W z = F z hz := by
    simp only [W, dif_pos hz]
  refine ⟨W, ?_, ?_, ?_⟩
  · intro z hz
    simp only [W, dif_neg hz]
  · intro z hz
    rw [hWin z hz]
    exact (hF z hz).1
  · have hu : TendstoUniformlyOn V W atTop (openStrip r) := by
      refine Metric.tendstoUniformlyOn_iff.2 ?_
      intro ε hε
      filter_upwards [(tendsto_order.1 (trial_geom_zero C)).2 ε hε] with n hn
      intro z hz
      have hz' : z ∈ strip r := le_of_lt (show |z.im| < r from hz)
      have hlt : dist (V n z) (W z) < ε := by
        rw [hWin z hz']
        exact lt_of_le_of_lt ((hF z hz').2 n) hn
      simpa only [dist_comm (W z) (V n z)] using hlt
    exact hu.tendstoLocallyUniformlyOn

private lemma trial_limit_hasDerivAt {r : ℝ} {V : ℕ → Fn} {W D : Fn}
    (hV : ∀ j, LiftOn r (V j))
    (hW : ∀ z ∈ strip r, Tendsto (fun j => V j z) atTop (𝓝 (W z)))
    (hD : TendstoLocallyUniformlyOn (fun j => deriv (V j)) D atTop (openStrip r)) :
    ∀ z ∈ openStrip r, HasDerivAt W (D z) z := by
  have hop : IsOpen (openStrip r) := by
    unfold openStrip
    exact isOpen_lt Complex.continuous_im.abs continuous_const
  have hin : openStrip r ⊆ strip r := by
    intro z hz
    exact le_of_lt (show |z.im| < r from hz)
  have hder : ∀ j, ∀ z ∈ openStrip r, HasDerivAt (V j) (deriv (V j) z) z :=
    fun j z hz => ((hV j).an z (hin hz)).differentiableAt.hasDerivAt
  have hlim : ∀ z ∈ openStrip r, Tendsto (fun j => V j z) atTop (𝓝 (W z)) :=
    fun z hz => hW z (hin hz)
  intro z hz
  first
  | apply hasDerivAt_of_tendstoLocallyUniformlyOn hop hD
  | apply hasDerivAt_of_tendstoLocallyUniformlyOn hD
  all_goals
    first
    | exact hder
    | exact hlim
    | exact hop
    | exact hz
    | exact Eventually.of_forall hder

theorem trial_limit {r : ℝ} (hr : 0 < r) {V : ℕ → Fn}
    (hV : ∀ j, LiftOn r (V j)) (C : ℝ) (hc : 0 ≤ C)
    (hstep : ∀ j, ∀ z ∈ strip r, ‖V (j+1) z - V j z‖ ≤ C*(1/2:ℝ)^j)
    (hd : ∀ j, ∀ z ∈ strip r, ‖deriv (V (j+1)) z - deriv (V j) z‖ ≤ C*(1/2:ℝ)^j) :
    ∃ W : Fn, LiftOn (r/2) W ∧ ∀ z ∈ strip (r/2),
      Tendsto (fun j => V j z) atTop (𝓝 (W z)) ∧
      Tendsto (fun j => deriv (V j) z) atTop (𝓝 (deriv W z)) := by
  obtain ⟨W, hout, hW, _⟩ := trial_uniform_limit hc hstep
  obtain ⟨D, _, hD, hDloc⟩ :=
    trial_uniform_limit (V := fun j => deriv (V j)) hc hd
  have hder := trial_limit_hasDerivAt hV hW hDloc
  have hop : IsOpen (openStrip r) := by
    unfold openStrip
    exact isOpen_lt Complex.continuous_im.abs continuous_const
  have hin : openStrip r ⊆ strip r := by
    intro z hz
    exact le_of_lt (show |z.im| < r from hz)
  have hsub : strip (r/2) ⊆ openStrip r := by
    intro z hz
    exact lt_of_le_of_lt (show |z.im| ≤ r/2 from hz) (half_lt_self hr)
  have hdiff : DifferentiableOn ℂ W (openStrip r) := by
    intro z hz
    exact (hder z hz).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ W (strip (r/2)) := by
    intro z hz
    exact (hdiff.analyticOnNhd hop) z (hsub hz)
  have hperiod : ∀ z : ℂ, W (z+period) = W z + period := by
    intro z
    have hziff : z + period ∈ strip r ↔ z ∈ strip r := by
      simp [strip]
    by_cases hz : z ∈ strip r
    · have ht := hW (z+period) (hziff.mpr hz)
      have heq : (fun j => V j (z+period)) = (fun j => V j z + period) :=
        funext fun j => (hV j).period_eq z
      rw [heq] at ht
      exact tendsto_nhds_unique ht ((hW z hz).add tendsto_const_nhds)
    · rw [hout (z+period) (mt hziff.mp hz), hout z hz]
  have hreal : ∀ z ∈ strip (r/2), W (conj z) = conj (W z) := by
    intro z hz
    have hz' := hin (hsub hz)
    have hcz : conj z ∈ strip r := by
      simpa [strip] using hz'
    have ht := hW (conj z) hcz
    have heq : (fun j => V j (conj z)) = (fun j => conj (V j z)) :=
      funext fun j => (hV j).real z hz'
    rw [heq] at ht
    have hconj : Continuous (fun w : ℂ => conj w) := continuous_star
    exact tendsto_nhds_unique ht ((hconj.tendsto (W z)).comp (hW z hz'))
  refine ⟨W, ⟨han, hperiod, hreal⟩, ?_⟩
  intro z hz
  have hz' := hin (hsub hz)
  refine ⟨hW z hz', ?_⟩
  rw [(hder z (hsub hz)).deriv]
  exact hD z hz'

end TwistBand
