-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NormFirst
public import TwistBand.NormShift
public import TwistBand.NormIntegral
public import TwistBand.NormAnalytic
public import TwistBand.NormLower
public import TwistBand.NormFields
public import TwistBand.NormSymmetry
public import TwistBand.JetFourier
public import TwistBand.ProjectInputL2
public import TwistBand.NormBalance

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}
theorem energy {f q a : Fn} {C : ℂ} (hr : 0 < r) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (strip r))
    (hq : AnalyticOnNhd ℂ q (strip r))
    (hp : Function.Periodic q (period:ℂ)) (hm : MeanZero q)
    (ha : ∀ y ∈ strip r, M⁻¹ ≤ (a y).re)
    (he : ∀ y ∈ strip r, a y*q y = f y+C)
    (hb : rowBound 2 f r b) : rowBound 2 q r (M*b) := by
  intro v hv
  have hpoint : ∀ x : ℝ, ‖row q v x‖^2 ≤
      M^2*‖row f v x‖^2 + 2*M*(C*conj (row q v x)).re := by
    intro x
    have hy : (x : ℂ) + (v : ℂ) * Complex.I ∈ strip r := by
      simpa [strip] using hv
    exact algebra hM (ha _ hy) (he _ hy)
  have hrow : rowPower 2 q v ≤ M^2 * rowPower 2 f v :=
    coercive_integral (M := M) (C := C)
      (continuous_row_parseval hf hv)
      (continuous_row_parseval hq hv)
      (zero_rows hr hq hp hm hv) hpoint
  rw [mul_pow]
  exact hrow.trans (mul_le_mul_of_nonneg_left (hb v hv) (sq_nonneg M))

end Normalize

end TwistBand
