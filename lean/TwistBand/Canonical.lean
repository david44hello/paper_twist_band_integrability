-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem primitive_radius {J : ℝ → ℝ} {x : ℝ}
    {p q : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt J p x)
    (hq : ∀ n : ℕ, ‖q (n + 1)‖ ≤ ‖p n‖) :
    0 < q.radius := by
  obtain ⟨_, hball⟩ := hp
  have hs : ∀ᶠ y in 𝓝 x,
      HasSum (fun n : ℕ => p n (fun _ => y - x)) (J y) :=
    hball.eventually_hasSum_sub
  have hright : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  obtain ⟨y, hy, hpy⟩ :=
    (hright.and (hs.filter_mono nhdsWithin_le_nhds)).exists
  let r : NNReal := ⟨y - x, (sub_pos.mpr hy).le⟩
  have hr : 0 < r := sub_pos.mpr hy
  have hnr : ‖(r : ℝ)‖ = (r : ℝ) :=
    Real.norm_of_nonneg (show 0 ≤ (r : ℝ) from r.2)
  have ht : Tendsto (fun n : ℕ => p n (fun _ => (r : ℝ))) atTop (𝓝 0) :=
    hpy.summable.tendsto_atTop_zero
  have hb : ∀ᶠ n : ℕ in atTop, ‖p n‖ * (r : ℝ) ^ n ≤ 1 := by
    filter_upwards [ht.norm.eventually
      (Iio_mem_nhds (show ‖(0 : ℝ)‖ < 1 by simp))] with n hn
    change ‖p n (fun _ => (r : ℝ))‖ < 1 at hn
    rw [p.apply_eq_pow_smul_coeff, norm_smul, norm_pow] at hn
    rw [p.norm_apply_eq_norm_coef, mul_comm]
    calc
      (r : ℝ) ^ n * ‖p.coeff n‖ =
          ‖(r : ℝ)‖ ^ n * ‖p.coeff n‖ :=
        congrArg (fun a : ℝ => a ^ n * ‖p.coeff n‖) hnr.symm
      _ ≤ 1 := hn.le
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hr)
    (q.le_radius_of_eventually_le (r : ℝ) ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ, ← mul_assoc]
    have hle : ‖q (n + 1)‖ * (r : ℝ) ^ n ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hq n) (pow_nonneg r.2 n)).trans
        (hN n (by omega))
    exact mul_le_of_le_one_left r.2 hle

set_option maxHeartbeats 1600000 in
private theorem primitive_series (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    ∃ q : FormalMultilinearSeries ℝ ℝ ℝ,
      (∀ n : ℕ, ‖q (n + 1)‖ ≤ ‖p n‖) ∧
      ∀ n : ℕ, (q.derivSeries.coeff n) 1 = p.coeff n := by
  let c : ℕ → ℝ
    | 0 => 0
    | n + 1 => p.coeff n / ((n : ℝ) + 1)
  let q : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ c
  have hc (n : ℕ) : q.coeff (n + 1) = p.coeff n / ((n : ℝ) + 1) := by
    change (FormalMultilinearSeries.ofScalars ℝ c).coeff (n + 1) = c (n + 1)
    exact FormalMultilinearSeries.coeff_ofScalars
  refine ⟨q, ?_, ?_⟩
  · intro n
    rw [q.norm_apply_eq_norm_coef, p.norm_apply_eq_norm_coef, hc n, norm_div]
    have hden : 1 ≤ ‖(n : ℝ) + 1‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact div_le_self (norm_nonneg _) hden
  · intro n
    rw [FormalMultilinearSeries.derivSeries_coeff_one, hc n]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul]
    field_simp

private theorem eval_one_hasSum
    {a : ℕ → ℝ →L[ℝ] ℝ} {b : ℝ →L[ℝ] ℝ}
    (h : HasSum a b) :
    HasSum (fun n => a n 1) (b 1) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum h

set_option maxHeartbeats 1600000 in
private theorem primitive_deriv_sum
    {p q : FormalMultilinearSeries ℝ ℝ ℝ}
    (hdcoeff : ∀ n : ℕ, (q.derivSeries.coeff n) 1 = p.coeff n)
    {z : ℝ} {L : ℝ →L[ℝ] ℝ}
    (h : HasSum (fun n : ℕ => q.derivSeries n (fun _ => z)) L) :
    HasSum (fun n : ℕ => p n (fun _ => z)) (L 1) := by
  have hD : HasSum (fun n : ℕ => q.derivSeries n (fun _ => z) 1) (L 1) :=
    eval_one_hasSum h
  have heq : (fun n : ℕ => q.derivSeries n (fun _ => z) 1) =
      (fun n : ℕ => p n (fun _ => z)) := by
    funext n
    rw [q.derivSeries.apply_eq_pow_smul_coeff, p.apply_eq_pow_smul_coeff]
    change z ^ n • (q.derivSeries.coeff n) 1 = z ^ n • p.coeff n
    rw [hdcoeff n]
  rw [heq] at hD
  exact hD

set_option maxHeartbeats 1600000 in
private theorem power_series_primitive {J : ℝ → ℝ} {x : ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt J p x) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g x ∧
      ∀ᶠ y in 𝓝 x, HasDerivAt g (J y) y := by
  obtain ⟨q, hbound, hdcoeff⟩ := primitive_series p
  have hpos : 0 < q.radius := primitive_radius hp hbound
  let g : ℝ → ℝ := fun y => q.sum (y - x)
  have hg : HasFPowerSeriesOnBall g q x q.radius := by
    refine ⟨le_rfl, hpos, ?_⟩
    intro z hz
    change HasSum _ (q.sum (x + z - x))
    rw [add_sub_cancel_left]
    exact q.hasSum hz
  have hga : AnalyticAt ℝ g x := ⟨q, q.radius, hg⟩
  refine ⟨g, hga, ?_⟩
  obtain ⟨_, hball⟩ := hp
  obtain ⟨δ, hδ, hloc⟩ := hga.exists_ball_analyticOnNhd
  filter_upwards [hball.eventually_hasSum_sub, hg.fderiv.eventually_hasSum_sub,
    Metric.ball_mem_nhds x hδ] with y hJ hder hy
  have hD : HasSum (fun n : ℕ => p n (fun _ => y - x)) (deriv g y) :=
    primitive_deriv_sum hdcoeff hder
  have he : deriv g y = J y := hD.unique hJ
  rw [← he]
  exact (hloc y hy).differentiableAt.hasDerivAt

private theorem analyticAt_of_analytic_deriv {f : ℝ → ℝ} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (ha : AnalyticAt ℝ (deriv f) x) : AnalyticAt ℝ f x := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨g, hg, hgd⟩ := power_series_primitive hp
  have hU : {y | DifferentiableAt ℝ f y ∧ HasDerivAt g (deriv f y) y} ∈ 𝓝 x :=
    hd.and hgd
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let u : ℝ → ℝ := fun y => f y - g y
  have hu : ∀ y ∈ Metric.ball x ε, HasDerivAt u 0 y := by
    intro y hy
    obtain ⟨hfy, hgy⟩ := hsub hy
    have h := hfy.hasDerivAt.sub hgy
    rw [sub_self] at h
    exact h
  have huc : ContinuousOn u (Metric.ball x ε) := by
    intro y hy
    exact (hu y hy).continuousAt.continuousWithinAt
  have hud : DifferentiableOn ℝ u (interior (Metric.ball x ε)) := by
    intro y hy
    exact (hu y (interior_subset hy)).differentiableAt.differentiableWithinAt
  have hconv : Convex ℝ (Metric.ball x ε) := convex_ball x ε
  have hmono : MonotoneOn u (Metric.ball x ε) := by
    apply monotoneOn_of_deriv_nonneg hconv huc hud
    intro y hy
    exact (hu y (interior_subset hy)).deriv.ge
  have hanti : AntitoneOn u (Metric.ball x ε) := by
    apply antitoneOn_of_deriv_nonpos hconv huc hud
    intro y hy
    exact (hu y (interior_subset hy)).deriv.le
  have hx : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
  have han : AnalyticAt ℝ (fun y => g y + (f x - g x)) x :=
    hg.add analyticAt_const
  apply han.congr
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have heq : u y = u x := by
    rcases le_total y x with h | h
    · exact le_antisymm (hmono hy hx h) (hanti hy hx h)
    · exact le_antisymm (hanti hx hy h) (hmono hx hy h)
  change f y - g y = f x - g x at heq
  change g y + (f x - g x) = f y
  rw [← heq]
  ring

private theorem exists_analytic_local_inverse {f : ℝ → ℝ} {x : ℝ}
    (ha : AnalyticAt ℝ f x) (hne : deriv f x ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (f x) ∧ g (f x) = x ∧
      ∀ᶠ u in 𝓝 (f x), f (g u) = u := by
  have hf : HasStrictDerivAt f (deriv f x) x := ha.hasStrictDerivAt
  refine ⟨hf.localInverse f (deriv f x) x hne, ?_,
    (hf.eventually_left_inverse hne).self_of_nhds,
    hf.eventually_right_inverse hne⟩
  exact ha.analyticAt_localInverse hne

private theorem analytic_primitive_on (T : Set ℝ) (hT : Interval T)
    (J : ℝ → ℝ) (ha : AnalyticOnNhd ℝ J T) :
    ∃ I : ℝ → ℝ, AnalyticOnNhd ℝ I T ∧
      ∀ t ∈ T, HasDerivAt I (J t) t := by
  obtain ⟨t₀, ht₀⟩ := hT.nonempty
  let I : ℝ → ℝ := fun t => ∫ x in t₀..t, J x
  have hc : ContinuousOn J T := ha.continuousOn
  have hd : ∀ t ∈ T, HasDerivAt I (J t) t := by
    intro t ht
    have hsub : uIcc t₀ t ⊆ T := by
      rcases le_total t₀ t with h | h
      · rw [uIcc_of_le h]
        exact hT.connected.out ht₀ ht
      · rw [uIcc_of_ge h]
        exact hT.connected.out ht ht₀
    have hint : IntervalIntegrable J volume t₀ t :=
      (hc.mono hsub).intervalIntegrable
    have hmem : T ∈ 𝓝 t := hT.op.mem_nhds ht
    refine intervalIntegral.integral_hasDerivAt_right hint ?_ (hc.continuousAt hmem)
    apply hc.stronglyMeasurableAtFilter hT.op <;> assumption
  refine ⟨I, ?_, hd⟩
  intro t ht
  apply analyticAt_of_analytic_deriv
  · filter_upwards [hT.op.mem_nhds ht] with u hu
    exact (hd u hu).differentiableAt
  · have heq : J =ᶠ[𝓝 t] deriv I := by
      filter_upwards [hT.op.mem_nhds ht] with u hu
      exact (hd u hu).deriv.symm
    exact (ha t ht).congr heq

private theorem analytic_inverse_on {T : Set ℝ} {I ω : ℝ → ℝ}
    (hop : IsOpen T) (ha : AnalyticOnNhd ℝ I T)
    (hp : ∀ t ∈ T, 0 < deriv I t)
    (hleft : LeftInvOn ω I T) :
    AnalyticOnNhd ℝ ω (I '' T) := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨g, hg, hgt, hright⟩ :=
    exists_analytic_local_inverse (ha t ht) (hp t ht).ne'
  have hgtmem : g (I t) ∈ T := by
    rw [hgt]
    exact ht
  have hmem : ∀ᶠ u in 𝓝 (I t), g u ∈ T :=
    hg.continuousAt.eventually (hop.eventually_mem hgtmem)
  have heq : g =ᶠ[𝓝 (I t)] ω := by
    filter_upwards [hmem, hright] with u hu hru
    exact (hleft hu).symm.trans (congrArg ω hru)
  exact hg.congr heq

private theorem positive_inverse_deriv {T : Set ℝ} {I ω : ℝ → ℝ}
    (hop : IsOpen T) (ha : AnalyticOnNhd ℝ I T)
    (hω : AnalyticOnNhd ℝ ω (I '' T))
    (hleft : LeftInvOn ω I T)
    (hp : ∀ t ∈ T, 0 < deriv I t) :
    ∀ t ∈ T, 0 < deriv ω (I t) := by
  intro t ht
  have hI' : HasDerivAt I (deriv I t) t :=
    (ha t ht).differentiableAt.hasDerivAt
  have hω' : HasDerivAt ω (deriv ω (I t)) (I t) :=
    (hω (I t) ⟨t, ht, rfl⟩).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (ω ∘ I) (deriv ω (I t) * deriv I t) t :=
    hω'.comp t hI'
  have hid : HasDerivAt id (deriv ω (I t) * deriv I t) t := by
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hop.mem_nhds ht] with u hu
    exact (hleft hu).symm
  have heq : deriv ω (I t) * deriv I t = 1 :=
    hid.unique (hasDerivAt_id t)
  exact pos_of_mul_pos_left (by rw [heq]; exact zero_lt_one) (hp t ht).le

theorem action_of_jacobian (T : Set ℝ) (Φ : Plane → Plane) (hT : Interval T)
    (J : ℝ → ℝ) (ha : AnalyticOnNhd ℝ J T) (hp : ∀ t ∈ T, 0 < J t)
    (he : ∀ t ∈ T, ∀ y : ℝ, jac Φ (y,t) = J t) : Action T Φ := by
  obtain ⟨I, hI, hd⟩ := analytic_primitive_on T hT J ha
  have hpos : ∀ t ∈ T, 0 < deriv I t := by
    intro t ht
    rw [(hd t ht).deriv]
    exact hp t ht
  have hconv : Convex ℝ T := convex_iff_ordConnected.mpr hT.connected
  have hmono : StrictMonoOn I T := by
    apply strictMonoOn_of_deriv_pos hconv hI.continuousOn
    intro t ht
    exact hpos t (interior_subset ht)
  let ω : ℝ → ℝ := Function.invFunOn I T
  have hleft : LeftInvOn ω I T := hmono.injOn.leftInvOn_invFunOn
  have hω : AnalyticOnNhd ℝ ω (I '' T) :=
    analytic_inverse_on hT.op hI hpos hleft
  refine ⟨I, ω, hI, hω, hleft, ?_, ?_⟩
  · exact positive_inverse_deriv hT.op hI hω hleft hpos
  · intro t ht
    refine ⟨hpos t ht, ?_⟩
    intro y
    exact (hd t ht).deriv.trans (he t ht y).symm

end TwistBand
