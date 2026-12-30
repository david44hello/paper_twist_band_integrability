-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}
theorem local_grid (hP : 2 ≤ P) (hq : 0 < q) (hqP : (q:ℝ) ≤ P) :
    radius P ≤ period/q ∧ (q:ℝ)*radius P ≤ 2 ∧
    80*period/(radius P*q) ≤ 10000*P^2 ∧ 1 ≤ 10000*P^2 ∧ (q:ℝ)*radius P ≤ 1 := by
  have hP0 : 0 < P := by linarith
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q:ℝ) := by
    exact_mod_cast (show 1 ≤ q from hq)
  have hper6 : 6 < period := by
    unfold period
    linarith [Real.pi_gt_three]
  have hper8 : period < 8 := by
    unfold period
    linarith [Real.pi_lt_four]
  have hr : 0 < radius P := by
    unfold radius
    positivity
  have hsq : P ≤ P^2 := by
    nlinarith [sq_nonneg (P-1)]
  have hcancel : P^2 * radius P = 1 := by
    rw [radius, inv_pow, mul_inv_cancel₀ (by positivity : P^2 ≠ 0)]
  have hqr : (q:ℝ) * radius P ≤ 1 := by
    calc
      (q:ℝ) * radius P ≤ P^2 * radius P :=
        mul_le_mul_of_nonneg_right (hqP.trans hsq) hr.le
      _ = 1 := hcancel
  refine ⟨?_, by linarith only [hqr], ?_, by linarith only [hP, hsq], hqr⟩
  · apply (le_div_iff₀ hq0).2
    rw [mul_comm]
    linarith only [hqr, hper6]
  · apply (div_le_iff₀ (mul_pos hr hq0)).2
    rw [← mul_assoc, mul_assoc (10000 : ℝ) (P^2) (radius P), hcancel, mul_one]
    linarith only [hper8, hq1]

end Tilt.Price

end TwistBand
