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
theorem zero_rows {q : Fn} (hr : 0 < r) (hq : AnalyticOnNhd ℂ q (strip r))
    (hp : Function.Periodic q (period:ℂ)) (hm : MeanZero q) (hv : |v| ≤ r) :
    (∫ x in (0:ℝ)..period, row q v x) = 0 := by
  have hpos : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  have hne : (period : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hcoeff (w : ℝ) :
      coefficient (row q w) 0 =
        (∫ x in (0 : ℝ)..period, row q w x) / (period : ℂ) := by
    simp [coefficient, wave]
  have haxis : (∫ x in (0 : ℝ)..period, row q 0 x) = 0 := by
    unfold MeanZero at hm
    simpa only [row, Complex.ofReal_zero, zero_mul, add_zero] using hm
  have h := coefficient_shift_complex (f := q) hr ⟨hq, hp⟩ v hv 0
  rw [hcoeff v, hcoeff 0, haxis, zero_div, zero_mul] at h
  simpa only [zero_mul] using (div_eq_iff hne).mp h

end Normalize

end TwistBand
