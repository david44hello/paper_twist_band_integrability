-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Trial
public import TwistBand.FixedWidth
public import TwistBand.HorizontalRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division Phase

theorem row_one_of_bound {r B v : ℝ} {f : Fn} (hf : ContinuousOn f (strip r))
    (hv : |v| ≤ r) (h : rowBound 1 f r B) : LOne (horizontalRow v) f B := by
  obtain ⟨hi, hrow⟩ := horizontal_identity hf hv 1
  simp only [pow_one] at hi hrow
  refine LOne.of_integral hi ?_
  rw [hrow]
  simpa only [pow_one] using h v hv

theorem row_two_of_bound {r B v : ℝ} {f : Fn} (hf : ContinuousOn f (strip r))
    (hv : |v| ≤ r) (hb : 0 < B) (h : rowBound 2 f r B) : LTwo (horizontalRow v) f B := by
  obtain ⟨hi, hrow⟩ := horizontal_identity hf hv 2
  refine LTwo.of_sq_integral hb hi ?_
  rw [hrow]
  exact h v hv

theorem row_one_to_bound {r B : ℝ} {f g : Fn} (hf : ContinuousOn f (strip r))
    (he : EqOn f g (strip r)) (h : ∀ v : ℝ, |v| ≤ r → LOne (horizontalRow v) g B) :
    rowBound 1 f r B := by
  intro v hv
  obtain ⟨hi, hrow⟩ := horizontal_identity hf hv 1
  simp only [pow_one] at hi hrow
  have hfg : ∀ᵐ z ∂(horizontalRow v), ‖f z‖ ≤ ‖g z‖ := by
    filter_upwards [horizontal_support hv] with z hz
    exact (congrArg (fun w : ℂ => ‖w‖) (he hz)).le
  have hbound : LOne (horizontalRow v) f B := (h v hv).mono hfg
  rw [← hrow, pow_one]
  exact hbound.integral_le hi

theorem row_two_to_bound {r B : ℝ} {f g : Fn} (hf : ContinuousOn f (strip r))
    (he : EqOn f g (strip r)) (h : ∀ v : ℝ, |v| ≤ r → LTwo (horizontalRow v) g B) :
    rowBound 2 f r B := by
  intro v hv
  obtain ⟨hi, hrow⟩ := horizontal_identity hf hv 2
  have hfg : ∀ᵐ z ∂(horizontalRow v), ‖f z‖ ≤ ‖g z‖ := by
    filter_upwards [horizontal_support hv] with z hz
    exact (congrArg (fun w : ℂ => ‖w‖) (he hz)).le
  have hbound : LTwo (horizontalRow v) f B := (h v hv).mono hfg
  rw [← hrow]
  exact hbound.sq_integral_le hi

end TwistBand
