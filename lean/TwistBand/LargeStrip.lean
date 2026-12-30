-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Filters

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff Row

theorem lift_displacement {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) {u : ℝ → ℝ} {V : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ V univ)
    (hreal : ∀ x : ℝ, ‖V x - Complex.ofReal (u x)‖ ≤ M*s)
    (hb : ∀ z : ℂ, ‖deriv V z‖ ≤ M * Real.exp (|z.im| / s)) :
    ∀ r : ℝ, 0 ≤ r → ∀ z ∈ strip r, ‖V z - Complex.ofReal (u z.re)‖ ≤
      M * (s + r * Real.exp (r / s)) := by
  intro r hr z hz
  have hzdist : ‖z - (z.re : ℂ)‖ ≤ r := by
    have heq : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      rw [sub_eq_iff_eq_add, add_comm, Complex.re_add_im]
    rw [heq, norm_mul, Complex.norm_I, mul_one]
    simpa [Real.norm_eq_abs] using (show |z.im| ≤ r from hz)
  have hzball : z ∈ Metric.closedBall (z.re : ℂ) r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hzdist
  have hbound : ∀ w ∈ Metric.closedBall (z.re : ℂ) r,
      ‖deriv V w‖ ≤ M * Real.exp (r / s) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have him : |w.im| ≤ r := by
      simpa using (Complex.abs_im_le_norm (w - (z.re : ℂ))).trans hw
    exact (hb w).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right him hs.le)) hM)
  have hmv : ‖V z - V (z.re : ℂ)‖ ≤
      M * Real.exp (r / s) * ‖z - (z.re : ℂ)‖ := by
    simpa only [norm_sub_rev] using
      (convex_closedBall (z.re : ℂ) r).norm_image_sub_le_of_norm_deriv_le
        (fun w _ => (ha w (mem_univ w)).differentiableAt)
        hbound (Metric.mem_closedBall_self hr) hzball
  calc
    ‖V z - Complex.ofReal (u z.re)‖
        ≤ ‖V z - V (z.re : ℂ)‖ +
          ‖V (z.re : ℂ) - Complex.ofReal (u z.re)‖ := by
            simpa only [dist_eq_norm] using
              dist_triangle (V z) (V (z.re : ℂ)) (Complex.ofReal (u z.re))
    _ ≤ M * Real.exp (r / s) * r + M * s :=
      add_le_add
        (hmv.trans (mul_le_mul_of_nonneg_left hzdist
          (mul_nonneg hM (Real.exp_pos _).le)))
        (hreal z.re)
    _ = M * (s + r * Real.exp (r / s)) := by ring

private lemma sqrt_exp_half (x : ℝ) :
    Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  have he : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add, add_halves]
  rw [he, Real.sqrt_sq (Real.exp_pos _).le]

private lemma wide_strip_estimate (s : ℝ) (hs : 0 < s) :
    Real.exp (width s / s) = (Real.sqrt s)⁻¹ ∧
    width s * Real.exp (width s / s) ≤ 2 * Real.sqrt (Real.sqrt s) := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, s = Real.exp x :=
    ⟨Real.log s, (Real.exp_log hs).symm⟩
  have hw : width (Real.exp x) = Real.exp x * (-(x / 2)) := by
    rw [width, one_div, Real.log_inv, Real.log_exp]
    ring
  have he : width (Real.exp x) / Real.exp x = -(x / 2) := by
    rw [div_eq_iff (Real.exp_pos x).ne', hw, mul_comm]
  rw [he, hw, sqrt_exp_half, sqrt_exp_half]
  constructor
  · exact Real.exp_neg _
  · calc
      Real.exp x * (-(x / 2)) * Real.exp (-(x / 2))
          = -(x / 2) * Real.exp (x / 2) := by
            rw [mul_comm (Real.exp x) (-(x / 2)), mul_assoc,
              ← Real.exp_add, show x + -(x / 2) = x / 2 by ring]
      _ ≤ 2 * Real.exp (-(x / 2 / 2)) * Real.exp (x / 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (-(x / 2 / 2))]
      _ = 2 * Real.exp (x / 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add,
          show -(x / 2 / 2) + x / 2 = x / 2 / 2 by ring]

theorem wide_strip_limits :
    (∀ᶠ s in 𝓝[>] (0:ℝ), s < width s ∧ Real.exp (width s / s) ≤ (Real.sqrt s)⁻¹) ∧
    Tendsto (fun s => s + width s * Real.exp (width s / s)) (𝓝[>] 0) (𝓝 0) := by
  have hzero : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s :=
    self_mem_nhdsWithin
  have hw : ∀ᶠ s : ℝ in 𝓝[>] 0, s < width s := by
    filter_upwards [hpos, hzero.eventually (Iio_mem_nhds (Real.exp_pos (-2)))]
      with s hs hlt
    have hl : Real.log s < -2 := by
      have hh := Real.log_lt_log hs (show s < Real.exp (-2) from hlt)
      rwa [Real.log_exp] at hh
    rw [width, one_div, Real.log_inv, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact mul_lt_mul_of_pos_left (by linarith) hs
  constructor
  · filter_upwards [hpos, hw] with s hs hws
    exact ⟨hws, (wide_strip_estimate s hs).1.le⟩
  · have hu : Tendsto (fun s : ℝ => s + 2 * Real.sqrt (Real.sqrt s))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => s + 2 * Real.sqrt (Real.sqrt s)) := by
        fun_prop
      simpa [Function.comp_def] using (hc.tendsto 0).comp hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hu ?_ ?_
    · filter_upwards [hpos, hw] with s hs hws
      exact le_add_of_nonneg_right
        (mul_nonneg (hs.trans hws).le (Real.exp_pos _).le)
    · filter_upwards [hpos] with s hs
      exact add_le_add le_rfl (wide_strip_estimate s hs).2

end TwistBand
