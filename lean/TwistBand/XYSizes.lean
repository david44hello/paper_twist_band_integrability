-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.PhaseNormBridge
public import TwistBand.Extension

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division Phase

theorem updated_sizes {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e : ℝ} {V A R w X Y : Fn} (h : Prepared L Ω α r s η M k e V A R w)
    (hi : ∀ v : ℝ, |v| ≤ r+η*s →
      Step.RowInputs (make L α V A R w) (horizontalRow v) s e (rowCost M k η))
    (hx : StripFunction r X) (hy : StripFunction r Y)
    (heX : EqOn X (make L α V A R w).X (strip r))
    (heY : EqOn Y (make L α V A R w).Y (strip r)) :
    rowBound 2 X r (s^2*(stepCost M k η * e^2)) ∧
    rowBound 1 Y r (s^3*(stepCost M k η * e^2)) := by
  let K := rowCost M k η
  have hK : 1 ≤ K := by
    change 1 ≤ 100 * M ^ 4 * k ^ 2 / η ^ 2
    rw [le_div_iff₀ (pow_pos h.hη 2)]
    have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ h.hM
    have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ h.hk
    have hp : (1 : ℝ) * 1 ≤ M ^ 4 * k ^ 2 :=
      mul_le_mul hM4 hk2 zero_le_one (by positivity)
    nlinarith only [hp, h.hη1, mul_le_mul_of_nonneg_left h.hη1 h.hη.le]
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hpow (n : ℕ) : K ^ n ≤ K ^ (n + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hK0 n) hK
  have h12 : K ≤ K ^ 2 := by simpa using hpow 1
  have h23 : K ^ 2 ≤ K ^ 3 := hpow 2
  have h34 : K ^ 3 ≤ K ^ 4 := hpow 3
  have hXcost : 2 * K ^ 2 + K ≤ stepCost M k η := by
    change 2 * K ^ 2 + K ≤ 10 * K ^ 4
    linarith only [hK, h12, h23, h34]
  have hYcost : 3 * K ^ 4 + K ^ 3 + 3 * K ^ 2 ≤ stepCost M k η := by
    change 3 * K ^ 4 + K ^ 3 + 3 * K ^ 2 ≤ 10 * K ^ 4
    linarith only [hK, h12, h23, h34]
  have scale (n : ℕ) {c : ℝ} (hc : c ≤ stepCost M k η) :
      c * s ^ n * e ^ 2 ≤ s ^ n * (stepCost M k η * e ^ 2) := by
    calc
      c * s ^ n * e ^ 2 ≤ stepCost M k η * s ^ n * e ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (pow_nonneg h.hs.le n))
          (sq_nonneg e)
      _ = s ^ n * (stepCost M k η * e ^ 2) := by ring
  have hr : r ≤ r + η * s :=
    le_add_of_nonneg_right (mul_nonneg h.hη.le h.hs.le)
  constructor
  · refine row_two_to_bound hx.1.continuousOn heX ?_
    intro v hv
    exact (Step.X_bound (hi v (hv.trans hr))).weaken (scale 2 hXcost)
  · refine row_one_to_bound hy.1.continuousOn heY ?_
    intro v hv
    exact (Step.Y_bound (hi v (hv.trans hr))).weaken (scale 3 hYcost)

end TwistBand
