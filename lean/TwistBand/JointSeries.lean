-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.JointAnalytic
public import TwistBand.TrialLimit
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma joint_geom_zero (C : ℝ) :
    Tendsto (fun n : ℕ => 2*C*(1/2:ℝ)^n) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) < 1 by norm_num)
  simpa only [mul_zero] using h.const_mul (2*C)

private lemma joint_geom_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → E} {C : ℝ} (hc : 0 ≤ C)
    (hstep : ∀ n, ‖u (n+1) - u n‖ ≤ C*(1/2:ℝ)^n) :
    ∃ w : E, Tendsto u atTop (𝓝 w) ∧
      ∀ n, ‖u n - w‖ ≤ 2*C*(1/2:ℝ)^n := by
  have hpair (n m : ℕ) (hnm : n ≤ m) :
      dist (u n) (u m) ≤ 2*C*(1/2:ℝ)^n - 2*C*(1/2:ℝ)^m := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hs : dist (u m) (u (m+1)) ≤ C*(1/2:ℝ)^m := by
        rw [dist_comm, dist_eq_norm]
        exact hstep m
      calc
        dist (u n) (u (m+1)) ≤ dist (u n) (u m) + dist (u m) (u (m+1)) :=
          dist_triangle _ _ _
        _ ≤ (2*C*(1/2:ℝ)^n - 2*C*(1/2:ℝ)^m) + C*(1/2:ℝ)^m :=
          add_le_add ih hs
        _ = 2*C*(1/2:ℝ)^n - 2*C*(1/2:ℝ)^(m+1) := by
          rw [pow_succ]
          ring
  have hb (n m : ℕ) (hnm : n ≤ m) :
      dist (u n) (u m) ≤ 2*C*(1/2:ℝ)^n :=
    (hpair n m hnm).trans (sub_le_self _ (by positivity))
  have hcu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := ((joint_geom_zero C).eventually
      (gt_mem_nhds (half_pos hε))).exists
    refine ⟨N, ?_⟩
    intro m hm n hn
    have h₁ : dist (u m) (u N) < ε/2 := by
      rw [dist_comm]
      exact lt_of_le_of_lt (hb N m hm) hN
    have h₂ : dist (u N) (u n) < ε/2 :=
      lt_of_le_of_lt (hb N n hn) hN
    calc
      dist (u m) (u n) ≤ dist (u m) (u N) + dist (u N) (u n) :=
        dist_triangle _ _ _
      _ < ε/2 + ε/2 := add_lt_add h₁ h₂
      _ = ε := by ring
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨w, hw, ?_⟩
  intro n
  rw [← dist_eq_norm]
  have ht : Tendsto (fun m => dist (u n) (u m)) atTop (𝓝 (dist (u n) w)) :=
    tendsto_const_nhds.dist hw
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hb n m hm

private lemma joint_uniform_aux {X E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {C : ℝ} (hc : 0 ≤ C) (F : ℕ → X → E) (s : Set X)
    (hstep : ∀ n, ∀ x ∈ s, ‖F (n+1) x - F n x‖ ≤ C*(1/2:ℝ)^n) :
    ∃ f : X → E, TendstoUniformlyOn F f atTop s ∧
      ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x)) ∧
        ∀ n, ‖F n x - f x‖ ≤ 2*C*(1/2:ℝ)^n := by
  classical
  have hex : ∀ x : X, ∃ w : E, x ∈ s →
      Tendsto (fun n => F n x) atTop (𝓝 w) ∧
        ∀ n, ‖F n x - w‖ ≤ 2*C*(1/2:ℝ)^n := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨w, hw⟩ := joint_geom_limit (u := fun n => F n x) hc
        (fun n => hstep n x hx)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose f hf using hex
  refine ⟨f, ?_, hf⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(joint_geom_zero C).eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  have hb : dist (F n x) (f x) < ε := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((hf x hx).2 n) hn
  first
  | exact hb
  | exact (dist_comm _ _).trans_lt hb

private lemma joint_box_open (α r d : ℝ) : IsOpen (box α r d) := by
  have h₁ : IsOpen {z : ComplexPlane | |z.1.im| < r} :=
    isOpen_lt (by fun_prop) continuous_const
  have h₂ : IsOpen {z : ComplexPlane | ‖z.2 - (α : ℂ)‖ < d} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h₁.inter h₂


private lemma joint_slice_analytic {α r d a : ℝ} {V : Trial} {t : ℂ}
    (hV : AnalyticOnNhd ℂ (Function.uncurry V) (box α r d))
    (ha : a < r) (ht : ‖t - (α : ℂ)‖ < d) :
    AnalyticOnNhd ℂ (sectionAt V t) (strip a) := by
  intro y hy
  have hy' : |y.im| ≤ a := hy
  have hp : AnalyticAt ℂ (fun x : ℂ => (x,t)) y := by
    first
    | exact analyticAt_id.prodMk analyticAt_const
    | exact analyticAt_id.prod analyticAt_const
    | fun_prop
  have hq : AnalyticAt ℂ (Function.uncurry V) (y,t) :=
    hV (y,t) ⟨hy'.trans_lt ha, ht⟩
  exact AnalyticAt.comp (f:=fun x : ℂ => (x,t)) hq hp

private lemma joint_slope_bound {α r d B : ℝ} {V W : Trial}
    (hr : 0 < r)
    (hV : AnalyticOnNhd ℂ (Function.uncurry V) (box α r d))
    (hW : AnalyticOnNhd ℂ (Function.uncurry W) (box α r d))
    (hb : ∀ z ∈ box α r d, ‖V z.1 z.2 - W z.1 z.2‖ ≤ B)
    {y t : ℂ} (hy : |y.im| ≤ r/2) (ht : ‖t - (α : ℂ)‖ < d) :
    ‖slope V y t - slope W y t‖ ≤ B/(r/4) := by
  have ha : r/2 + r/4 < r := by linarith
  have h₁ := joint_slice_analytic hV ha ht
  have h₂ := joint_slice_analytic hW ha ht
  have had : AnalyticOnNhd ℂ
      (fun x => sectionAt V t x - sectionAt W t x) (strip (r/2 + r/4)) := by
    intro x hx
    exact (h₁ x hx).sub (h₂ x hx)
  have hsup : supBound (fun x => sectionAt V t x - sectionAt W t x)
      (r/2 + r/4) B := by
    intro x hx
    have hx' : |x.im| ≤ r/2 + r/4 := hx
    exact hb (x,t) ⟨hx'.trans_lt ha, ht⟩
  have hys : y ∈ strip (r/2 + r/4) := by
    change |y.im| ≤ r/2 + r/4
    linarith
  have he : deriv (fun x => sectionAt V t x - sectionAt W t x) y =
      slope V y t - slope W y t :=
    ((h₁ y hys).differentiableAt.hasDerivAt.sub
      (h₂ y hys).differentiableAt.hasDerivAt).deriv
  have hest := phase_cauchy (r := r/2) (d := r/4) (by positivity)
    had hsup y hy
  rw [he] at hest
  exact hest

private lemma joint_degree_limit {α r d : ℝ} {V : ℕ → Trial} {W : Trial}
    (hv : ∀ n, Shape α r d (V n))
    (hw : ∀ z ∈ closedBox α r d,
      Tendsto (fun n => V n z.1 z.2) atTop (𝓝 (W z.1 z.2)))
    (z : ComplexPlane) (hz : z ∈ closedBox α r d) :
    W (z.1+period) z.2 = W z.1 z.2 + period := by
  have hs : (z.1 + (period : ℂ), z.2) ∈ closedBox α r d := by
    refine ⟨?_, hz.2⟩
    change |(z.1 + (period : ℂ)).im| ≤ r
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz.1
  have ht : Tendsto (fun n => V n z.1 z.2 + (period : ℂ)) atTop
      (𝓝 (W z.1 z.2 + (period : ℂ))) :=
    (hw z hz).add tendsto_const_nhds
  refine tendsto_nhds_unique (hw _ hs) ?_
  exact ht.congr' (Eventually.of_forall fun n => ((hv n).degree z hz).symm)

private lemma joint_real_limit {α r d : ℝ} {V : ℕ → Trial} {W : Trial}
    (hv : ∀ n, Shape α r d (V n))
    (hw : ∀ z ∈ closedBox α r d,
      Tendsto (fun n => V n z.1 z.2) atTop (𝓝 (W z.1 z.2)))
    (z : ComplexPlane) (hz : z ∈ closedBox α r d) :
    W (conj z.1) (conj z.2) = conj (W z.1 z.2) := by
  have hs : (conj z.1, conj z.2) ∈ closedBox α r d := by
    constructor
    · change |(conj z.1).im| ≤ r
      rw [Complex.conj_im, abs_neg]
      exact hz.1
    · change ‖conj z.2 - (α : ℂ)‖ ≤ d
      rw [show conj z.2 - (α : ℂ) = conj (z.2 - (α : ℂ)) by simp,
        Complex.norm_conj]
      exact hz.2
  have hcj : Continuous (fun w : ℂ => conj w) := by fun_prop
  have ht : Tendsto (fun n => conj (V n z.1 z.2)) atTop
      (𝓝 (conj (W z.1 z.2))) :=
    (hcj.tendsto _).comp (hw z hz)
  refine tendsto_nhds_unique (hw _ hs) ?_
  exact ht.congr' (Eventually.of_forall fun n => ((hv n).real z hz).symm)

theorem joint_uniform {α r d C : ℝ} (hr : 0 < r) (hd : 0 < d) (hc : 0 ≤ C)
    (V : ℕ → Trial) (hv : ∀ n, Shape α r d (V n))
    (hdiff : ∀ n, change α r d (C*(1/2:ℝ)^n) (V n) (V (n+1))) :
    ∃ W : Trial, Shape α (r/2) (d/2) W ∧
      ∀ z ∈ closedBox α (r/2) (d/2),
        Tendsto (fun n => V n z.1 z.2) atTop (𝓝 (W z.1 z.2)) ∧
        Tendsto (fun n => slope (V n) z.1 z.2) atTop (𝓝 (slope W z.1 z.2)) := by
  obtain ⟨f, hu, hf⟩ := joint_uniform_aux hc
    (fun n => Function.uncurry (V n)) (closedBox α r d)
    (fun n z hz => (hdiff n z hz).1)
  let W : Trial := fun y t => f (y,t)
  have hw : ∀ z ∈ closedBox α r d,
      Tendsto (fun n => V n z.1 z.2) atTop (𝓝 (W z.1 z.2)) :=
    fun z hz => (hf z hz).1
  have hsub : box α r d ⊆ closedBox α r d := by
    intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  have hsmall : closedBox α (r/2) (d/2) ⊆ box α r d := by
    intro z hz
    exact ⟨hz.1.trans_lt (half_lt_self hr), hz.2.trans_lt (half_lt_self hd)⟩
  have han : ∀ n, AnalyticOnNhd ℂ (Function.uncurry (V n)) (box α r d) := by
    intro n z hz
    exact (hv n).analytic z (hsub hz)
  have hwa : AnalyticOnNhd ℂ (Function.uncurry W) (box α r d) := by
    exact Contour.joint_uniform_analytic (joint_box_open α r d) han (hu.mono hsub)
  refine ⟨W, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    exact hwa z (hsmall hz)
  · intro z hz
    exact joint_degree_limit hv hw z (hsub (hsmall hz))
  · intro z hz
    exact joint_real_limit hv hw z (hsub (hsmall hz))
  · intro z hz
    refine ⟨hw z (hsub (hsmall hz)), ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < r/4 := by positivity
    filter_upwards [(joint_geom_zero C).eventually
      (gt_mem_nhds (mul_pos hε hδ))] with n hn
    rw [dist_eq_norm]
    have hb : ∀ w ∈ box α r d,
        ‖V n w.1 w.2 - W w.1 w.2‖ ≤ 2*C*(1/2:ℝ)^n := by
      intro w hw'
      exact (hf w (hsub hw')).2 n
    exact lt_of_le_of_lt
      (joint_slope_bound hr (han n) hwa hb hz.1 (hsmall hz).2)
      ((div_lt_iff₀ hδ).2 hn)

end Joint

end TwistBand
