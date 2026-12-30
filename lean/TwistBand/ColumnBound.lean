-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestCompareBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Division Spectral

/-- Removing the cutoff weights can only increase the sum of squares. -/
theorem column_bound {N : ℕ} {w v x c : ℝ} (hw : 0 < w)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (a z : ℤ → ℂ)
    (hz : ∑ n ∈ support N, ‖z n‖^2 ≤ x^2)
    (h : ∑ n ∈ support N, ‖a n * weightAt v n - z n‖^2 ≤ c^2) :
    rowPower 2 (polynomial N (fun n => factor w N n * a n)) v ≤ (2*(x+c))^2 := by
  rw [parseval_poly]
  refine le_trans ?_ (test_compare (F:=fun n => a n * weightAt v n) (J:=support N) hx hc hz h)
  apply Finset.sum_le_sum
  intro n _
  rw [mul_assoc,norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg (a n * weightAt v n)) (factor_bound hw N n)) 2

theorem compare_columns {Q K : ℕ} {v w η x b : ℝ} {I : ℤ → ℂ}
    {H G X Y E : Modes} {t : ℂ} (hw : 0 < w) (hη : 0 < η) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hr : Row t Q K η x b I (atHeight v H) (atHeight v G) X Y E)
    (h : ∑ n ∈ support (K*Q), ‖atHeight v H n t - atHeight v G n t - X n t‖^2 ≤
      (penalty K Q η*b)^2) :
    rowPower 2 (polynomial (K*Q) (fun n => factor w (K*Q) n * (H n t - G n t))) v ≤
      (compareCost K Q η x b)^2 := by
  refine column_bound hw hx (by unfold penalty; positivity : 0 ≤ penalty K Q η * b)
    (fun n => H n t-G n t) (fun n => X n t) hr.hX ?_
  simpa only [atHeight,sub_mul] using h

end Testing

end TwistBand
