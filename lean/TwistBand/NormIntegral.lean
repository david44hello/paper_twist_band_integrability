-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Normalize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}
theorem coercive_integral {f q : ℝ → ℂ} {C : ℂ} (hf : Continuous f) (hq : Continuous q)
    (hm : (∫ x in (0:ℝ)..period, q x) = 0)
    (h : ∀ x, ‖q x‖^2 ≤ M^2*‖f x‖^2 + 2*M*(C*conj (q x)).re) :
    (∫ x in (0:ℝ)..period, ‖q x‖^2)/period ≤
      M^2*((∫ x in (0:ℝ)..period, ‖f x‖^2)/period) := by
  have hp : 0 < period := by
    unfold period
    positivity
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) period)
  rw [intervalIntegral.integral_of_le hp.le] at hm
  change (∫ x, q x ∂μ) = 0 at hm
  let L : ℂ →L[ℝ] ℝ :=
    C.re • Complex.reCLM + C.im • Complex.imCLM
  have hL (z : ℂ) : L z = (C * conj z).re := by
    change C.re * z.re + C.im * z.im = (C * conj z).re
    simp [Complex.mul_re]
  have iq : MeasureTheory.Integrable q μ := by
    have hi : IntervalIntegrable q volume 0 period :=
      hq.intervalIntegrable _ _
    exact hi.1
  have hzero : (∫ x, L (q x) ∂μ) = 0 := by
    rw [L.integral_comp_comm iq, hm, map_zero]
  have int_of_cont (g : ℝ → ℝ) (hg : Continuous g) :
      MeasureTheory.Integrable g μ := by
    have hi : IntervalIntegrable g volume 0 period :=
      hg.intervalIntegrable _ _
    exact hi.1
  have iq₂ : MeasureTheory.Integrable (fun x => ‖q x‖ ^ 2) μ :=
    int_of_cont _ (hq.norm.pow 2)
  have if₂ : MeasureTheory.Integrable (fun x => M ^ 2 * ‖f x‖ ^ 2) μ :=
    int_of_cont _ (continuous_const.mul (hf.norm.pow 2))
  have iL : MeasureTheory.Integrable (fun x => 2 * M * L (q x)) μ :=
    int_of_cont _ (continuous_const.mul (L.continuous.comp hq))
  have hle : (∫ x, ‖q x‖ ^ 2 ∂μ) ≤
      ∫ x, M ^ 2 * ‖f x‖ ^ 2 + 2 * M * L (q x) ∂μ := by
    refine MeasureTheory.integral_mono iq₂ (if₂.add iL) ?_
    intro x
    change ‖q x‖ ^ 2 ≤ M ^ 2 * ‖f x‖ ^ 2 + 2 * M * L (q x)
    rw [hL]
    exact h x
  rw [MeasureTheory.integral_add if₂ iL,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    hzero, mul_zero, add_zero] at hle
  rw [intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_of_le hp.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle hp.le

end Normalize

end TwistBand
