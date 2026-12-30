-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestAssembly

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}

private lemma norm_add_sq_bound (u w : ℂ) :
    ‖u + w‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  calc
    ‖u + w‖ ^ 2 ≤ (‖u‖ + ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u w) 2
    _ ≤ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
      nlinarith only [sq_nonneg (‖u‖ - ‖w‖)]

private lemma row_power_add_le {r v : ℝ} {f g : Fn}
    (hf : ContinuousOn f (strip r)) (hg : ContinuousOn g (strip r))
    (hv : |v| ≤ r) :
    rowPower 2 (f + g) v ≤ 2 * (rowPower 2 f v + rowPower 2 g v) := by
  have hp : 0 < period := by
    unfold period
    positivity
  let z : ℝ → ℂ := fun x => (x : ℂ) + (v : ℂ) * Complex.I
  have hz : Continuous z := by
    unfold z
    fun_prop
  have hm : ∀ x : ℝ, z x ∈ strip r := by
    intro x
    simpa [z, strip, Complex.mul_im] using hv
  have cf : Continuous (fun x : ℝ => f (z x)) :=
    hf.comp_continuous hz hm
  have cg : Continuous (fun x : ℝ => g (z x)) :=
    hg.comp_continuous hz hm
  have cf2 : Continuous (fun x : ℝ => ‖f (z x)‖ ^ 2) :=
    cf.norm.pow 2
  have cg2 : Continuous (fun x : ℝ => ‖g (z x)‖ ^ 2) :=
    cg.norm.pow 2
  have hfi : IntervalIntegrable (fun x : ℝ => ‖f (z x)‖ ^ 2)
      volume 0 period :=
    cf2.intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun x : ℝ => ‖g (z x)‖ ^ 2)
      volume 0 period :=
    cg2.intervalIntegrable _ _
  have hi :
      (∫ x in (0 : ℝ)..period, ‖f (z x) + g (z x)‖ ^ 2) ≤
        ∫ x in (0 : ℝ)..period, 2 * (‖f (z x)‖ ^ 2 + ‖g (z x)‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hp.le ?_ ?_ ?_
    · exact ((cf.add cg).norm.pow 2).intervalIntegrable _ _
    · exact ((continuous_const : Continuous (fun _ : ℝ => (2 : ℝ))).mul
        (cf2.add cg2)).intervalIntegrable _ _
    · intro x _
      exact norm_add_sq_bound (f (z x)) (g (z x))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hfi hgi] at hi
  unfold rowPower
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hp.le

theorem row_sum {r a b : ℝ} {f g : Fn} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ContinuousOn f (strip r)) (hg : ContinuousOn g (strip r))
    (h1 : rowBound 2 f r a) (h2 : rowBound 2 g r b) :
    rowBound 2 (f+g) r (2*(a+b)) := by
  intro v hv
  calc
    rowPower 2 (f + g) v ≤ 2 * (rowPower 2 f v + rowPower 2 g v) :=
      row_power_add_le hf hg hv
    _ ≤ 2 * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (h1 v hv) (h2 v hv)) (by norm_num)
    _ ≤ (2 * (a + b)) ^ 2 := by
      nlinarith only [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

end Testing

end TwistBand
