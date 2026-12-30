-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectData
public import TwistBand.ProjectFlipBound
public import TwistBand.PoissonTail

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem two_perturbation {f g : Fn} (hf : ContinuousOn f (strip r))
    (hg : ContinuousOn g (strip r)) {c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf1 : rowBound 2 f r b) (hg1 : supBound g r c) :
    rowBound 2 (-(f+g)) r (2*(b+c)) := by
  intro v hv
  have hp : 0 < period := by
    unfold period
    positivity
  let z : ℝ → ℂ := fun x => (x : ℂ) + (v : ℂ) * Complex.I
  have hz : Continuous z := by
    unfold z
    fun_prop
  have hzmem : ∀ x : ℝ, z x ∈ strip r := by
    intro x
    change |(z x).im| ≤ r
    simpa [z, Complex.mul_im] using hv
  have hF : Continuous (fun x => f (z x)) :=
    hf.comp_continuous hz hzmem
  have hG : Continuous (fun x => g (z x)) :=
    hg.comp_continuous hz hzmem
  have hsum : IntervalIntegrable
      (fun x => ‖f (z x) + g (z x)‖ ^ 2) volume 0 period :=
    ((hF.add hG).norm.pow 2).intervalIntegrable _ _
  have hfi : IntervalIntegrable
      (fun x => 2 * ‖f (z x)‖ ^ 2) volume 0 period := by
    have hcont : Continuous (fun x => 2 * ‖f (z x)‖ ^ 2) :=
      continuous_const.mul (hF.norm.pow 2)
    exact hcont.intervalIntegrable _ _
  have hci : IntervalIntegrable
      (fun _ : ℝ => 2 * c ^ 2) volume 0 period :=
    continuous_const.intervalIntegrable _ _
  have hpoint : ∀ x : ℝ,
      ‖f (z x) + g (z x)‖ ^ 2 ≤ 2 * ‖f (z x)‖ ^ 2 + 2 * c ^ 2 := by
    intro x
    have hnorm : ‖f (z x) + g (z x)‖ ≤ ‖f (z x)‖ + c :=
      (norm_add_le _ _).trans (add_le_add le_rfl (hg1 (z x) (hzmem x)))
    calc
      ‖f (z x) + g (z x)‖ ^ 2 ≤ (‖f (z x)‖ + c) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * ‖f (z x)‖ ^ 2 + 2 * c ^ 2 := by
        nlinarith only [sq_nonneg (‖f (z x)‖ - c)]
  have hf2 : (∫ x in (0 : ℝ)..period, ‖f (z x)‖ ^ 2) / period ≤ b ^ 2 :=
    hf1 v hv
  change (∫ x in (0 : ℝ)..period, ‖-(f (z x) + g (z x))‖ ^ 2) / period ≤
    (2 * (b + c)) ^ 2
  simp only [norm_neg]
  calc
    (∫ x in (0 : ℝ)..period, ‖f (z x) + g (z x)‖ ^ 2) / period
        ≤ (∫ x in (0 : ℝ)..period, 2 * ‖f (z x)‖ ^ 2 + 2 * c ^ 2) / period := by
          apply div_le_div_of_nonneg_right _ hp.le
          apply intervalIntegral.integral_mono_on hp.le hsum (hfi.add hci)
          intro x _
          exact hpoint x
    _ = 2 * ((∫ x in (0 : ℝ)..period, ‖f (z x)‖ ^ 2) / period) + 2 * c ^ 2 := by
          rw [intervalIntegral.integral_add hfi hci,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          field_simp [hp.ne'] <;> ring
    _ ≤ (2 * (b + c)) ^ 2 := by
          nlinarith only [hf2, sq_nonneg b, sq_nonneg c, mul_nonneg hb hc]

end Projected

end TwistBand
