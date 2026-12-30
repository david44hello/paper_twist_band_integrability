-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RowLoss

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open RowLoss Division

private theorem envelope_period_pos : 0 < period := by
  unfold period
  positivity

private theorem envelope_nonnegative (f : Fn) (d : ℝ) (z : ℂ) :
    0 ≤ envelope f d z := by
  unfold envelope
  refine div_nonneg ?_ envelope_period_pos.le
  rw [intervalIntegral.integral_of_le envelope_period_pos.le]
  exact MeasureTheory.integral_nonneg fun _ => norm_nonneg _

private theorem envelope_ball_analytic {f : Fn} {r d : ℝ} {z : ℂ}
    (ha : analytic f (r+d)) (hz : z ∈ strip r) :
    AnalyticOnNhd ℂ f (Metric.closedBall z d) := by
  intro u hu
  apply ha
  change |u.im| ≤ r + d
  change |z.im| ≤ r at hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  calc
    |u.im| = |z.im + (u - z).im| := by
      rw [Complex.sub_im]
      congr 1
      ring
    _ ≤ |z.im| + |(u - z).im| := abs_add_le _ _
    _ ≤ r + d := add_le_add hz ((Complex.abs_im_le_norm _).trans hu)

private theorem envelope_circle_radius {d : ℝ} (hd : 0 < d)
    (z : ℂ) (θ : ℝ) :
    dist (circleMap z d θ) z = d := by
  rw [dist_eq_norm]
  simp [circleMap, norm_mul, Complex.norm_exp, Real.norm_eq_abs, abs_of_pos hd]

private theorem envelope_circle_speed {d : ℝ} (hd : 0 < d)
    (z : ℂ) (θ : ℝ) :
    ‖deriv (circleMap z d) θ‖ = d := by
  rw [deriv_circleMap]
  simp [circleMap, norm_mul, Complex.norm_exp, Real.norm_eq_abs, abs_of_pos hd]

private theorem envelope_circle_separation {d : ℝ} {z w : ℂ}
    (hd : 0 < d) (hw : w ∈ Metric.closedBall z (d/2)) (θ : ℝ) :
    d/2 ≤ ‖circleMap z d θ - w‖ := by
  rw [← dist_eq_norm]
  have h := dist_triangle (circleMap z d θ) w z
  rw [envelope_circle_radius hd z θ] at h
  linarith [Metric.mem_closedBall.mp hw]

private theorem envelope_kernel_bound {d : ℝ} (hd : 0 < d)
    {x w v : ℂ} (hw : d/2 ≤ ‖x-w‖) (hv : d/2 ≤ ‖x-v‖) :
    d * ‖(x-w)⁻¹ - (x-v)⁻¹‖ ≤ 4/d * ‖w-v‖ := by
  have hwp : 0 < ‖x-w‖ := (half_pos hd).trans_le hw
  have hvp : 0 < ‖x-v‖ := (half_pos hd).trans_le hv
  have hwn : x-w ≠ 0 := norm_pos_iff.mp hwp
  have hvn : x-v ≠ 0 := norm_pos_iff.mp hvp
  have he : (x-w)⁻¹ - (x-v)⁻¹ = (w-v) / ((x-w) * (x-v)) := by
    field_simp [hwn, hvn]
    <;> ring
  rw [he, norm_div, norm_mul]
  calc
    d * (‖w-v‖ / (‖x-w‖ * ‖x-v‖)) ≤
        d * (‖w-v‖ / (d/2 * (d/2))) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul hw hv (half_pos hd).le hwp.le)
    _ = 4/d * ‖w-v‖ := by
      field_simp
      <;> ring

private def envelope_angle (f : Fn) (z : ℂ) (d : ℝ) (w : ℂ) (θ : ℝ) : ℂ :=
  deriv (circleMap z d) θ •
    ((circleMap z d θ - w)⁻¹ • f (circleMap z d θ))

private theorem envelope_trace_continuous {f : Fn} {z : ℂ} {d : ℝ}
    (hd : 0 < d) (hf : DifferentiableOn ℂ f (Metric.closedBall z d)) :
    Continuous (fun θ : ℝ => f (circleMap z d θ)) := by
  have hc : Continuous (circleMap z d) := by
    unfold circleMap
    fun_prop
  have hm : MapsTo (circleMap z d) univ (Metric.closedBall z d) := by
    intro θ _
    exact Metric.mem_closedBall.mpr (envelope_circle_radius hd z θ).le
  exact continuousOn_univ.mp (hf.continuousOn.comp hc.continuousOn hm)

private theorem envelope_angle_continuous {f : Fn} {z w : ℂ} {d : ℝ}
    (hd : 0 < d) (hf : DifferentiableOn ℂ f (Metric.closedBall z d))
    (hw : w ∈ Metric.closedBall z (d/2)) :
    Continuous (envelope_angle f z d w) := by
  have hc : Continuous (circleMap z d) := by
    unfold circleMap
    fun_prop
  have hs : Continuous (deriv (circleMap z d)) := by
    change Continuous (fun θ : ℝ => deriv (circleMap z d) θ)
    simp only [deriv_circleMap]
    unfold circleMap
    fun_prop
  have hi : Continuous (fun θ : ℝ => (circleMap z d θ - w)⁻¹) := by
    apply (hc.sub continuous_const).inv₀
    intro θ
    exact norm_pos_iff.mp ((half_pos hd).trans_le
      (envelope_circle_separation hd hw θ))
  exact hs.smul (hi.smul (envelope_trace_continuous hd hf))

private theorem envelope_angle_integral {f : Fn} {z w : ℂ} {d : ℝ}
    (hd : 0 < d) (hf : DifferentiableOn ℂ f (Metric.closedBall z d))
    (hw : w ∈ Metric.closedBall z (d/2)) :
    (∫ θ in (0 : ℝ)..period, envelope_angle f z d w θ) =
      ((period : ℂ) * Complex.I) • f w := by
  have hw' : w ∈ Metric.ball z d := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith)
  have hfc : DiffContOnCl ℂ f (Metric.ball z d) :=
    ⟨hf.mono Metric.ball_subset_closedBall,
      hf.continuousOn.mono
        (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)⟩
  first
  | simpa [circleIntegral, envelope_angle, period, smul_eq_mul] using
      hfc.circleIntegral_sub_inv_smul hw'
  | simpa [circleIntegral, envelope_angle, period, smul_eq_mul] using
      hf.circleIntegral_sub_inv_smul hw'

private theorem envelope_angle_sub_bound {f : Fn} {z w v : ℂ} {d : ℝ}
    (hd : 0 < d) (hw : w ∈ Metric.closedBall z (d/2))
    (hv : v ∈ Metric.closedBall z (d/2)) (θ : ℝ) :
    ‖envelope_angle f z d w θ - envelope_angle f z d v θ‖ ≤
      (4/d * ‖w-v‖) * ‖f (circleMap z d θ)‖ := by
  unfold envelope_angle
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul,
    envelope_circle_speed hd z θ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (envelope_kernel_bound hd (envelope_circle_separation hd hw θ)
      (envelope_circle_separation hd hv θ)) (norm_nonneg _)

private theorem envelope_integral_compare {g h : ℝ → ℂ} {K : ℝ}
    (hg : Continuous g) (hh : Continuous h)
    (hb : ∀ θ, ‖g θ‖ ≤ K * ‖h θ‖) :
    ‖∫ θ in (0 : ℝ)..period, g θ‖ ≤
      K * (∫ θ in (0 : ℝ)..period, ‖h θ‖) := by
  have hk : Continuous (fun θ => K * ‖h θ‖) :=
    continuous_const.mul hh.norm
  rw [intervalIntegral.integral_of_le envelope_period_pos.le,
    intervalIntegral.integral_of_le envelope_period_pos.le,
    ← MeasureTheory.integral_const_mul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  exact MeasureTheory.integral_mono
    (hg.norm.intervalIntegrable 0 period).1
    (hk.intervalIntegrable 0 period).1 hb

private theorem envelope_lipschitz {f : Fn} {z : ℂ} {d : ℝ}
    (hd : 0 < d) (hf : DifferentiableOn ℂ f (Metric.closedBall z d))
    (w : ℂ) (hw : w ∈ Metric.closedBall z (d/2))
    (v : ℂ) (hv : v ∈ Metric.closedBall z (d/2)) :
    ‖f w - f v‖ ≤ (4/d * envelope f d z) * ‖w-v‖ := by
  have hcw := envelope_angle_continuous hd hf hw
  have hcv := envelope_angle_continuous hd hf hv
  have hmain :
      ‖∫ θ in (0 : ℝ)..period,
        (envelope_angle f z d w θ - envelope_angle f z d v θ)‖ ≤
      (4/d * ‖w-v‖) *
        (∫ θ in (0 : ℝ)..period, ‖f (circleMap z d θ)‖) := by
    exact envelope_integral_compare (hcw.sub hcv)
      (envelope_trace_continuous hd hf)
      (fun θ => envelope_angle_sub_bound hd hw hv θ)
  have hfactor : ‖(period : ℂ) * Complex.I‖ = period := by
    simp [norm_mul, Real.norm_eq_abs, abs_of_pos envelope_period_pos]
  rw [intervalIntegral.integral_sub (hcw.intervalIntegrable _ _)
      (hcv.intervalIntegrable _ _),
    envelope_angle_integral hd hf hw, envelope_angle_integral hd hf hv,
    ← smul_sub, norm_smul, hfactor] at hmain
  calc
    ‖f w - f v‖ ≤
        ((4/d * ‖w-v‖) *
          (∫ θ in (0 : ℝ)..period, ‖f (circleMap z d θ)‖)) / period := by
      apply (le_div_iff₀ envelope_period_pos).mpr
      rw [mul_comm]
      exact hmain
    _ = (4/d * envelope f d z) * ‖w-v‖ := by
      unfold envelope circleMap
      ring

private theorem envelope_derivative_of_lipschitz {f : Fn} {z : ℂ} {d K : ℝ}
    (hd : 0 < d) (hf : DifferentiableAt ℂ f z)
    (hlip : ∀ w ∈ Metric.closedBall z (d/2),
      ∀ v ∈ Metric.closedBall z (d/2), ‖f w - f v‖ ≤ K * ‖w-v‖) :
    ‖deriv f z‖ ≤ K := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).norm
  apply le_of_tendsto ht
  have hm : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.closedBall z (d/2) :=
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds z (half_pos hd))
  filter_upwards [hm, self_mem_nhdsWithin] with w hw hne
  have hwz : w ≠ z := hne
  have hp : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
  rw [slope_def_field, norm_div]
  exact (div_le_iff₀ hp).mpr
    (hlip w hw z (Metric.mem_closedBall_self (half_pos hd).le))

theorem circle_pointwise {f : Fn} {r d : ℝ} (hd : 0 < d)
    (ha : analytic f (r+d)) : pointwise f r d := by
  intro z hz
  have hb := envelope_ball_analytic ha hz
  have hf : DifferentiableOn ℂ f (Metric.closedBall z d) :=
    fun u hu => (hb u hu).differentiableAt.differentiableWithinAt
  have hc : DifferentiableAt ℂ f z :=
    (hb z (Metric.mem_closedBall_self hd.le)).differentiableAt
  have hlip := envelope_lipschitz hd hf
  exact ⟨envelope_nonnegative f d z,
    envelope_derivative_of_lipschitz hd hc hlip, hlip⟩

end TwistBand
