-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts
public import TwistBand.TiltUpdate

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}
theorem two_bounds (hP : 2 ≤ P) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (he : 0 < e) (he1 : e ≤ 1) (ht : Real.exp (-δ*N) ≤ e) (p : ℕ) :
    P^p*(b*e+z*e^2) ≤ (P^p*(b+z))*e ∧
    P^p*(z*e^2+b*e*Real.exp (-δ*N)) ≤ (P^p*(b+z))*e^2 := by
  have hP0 : 0 ≤ P := by linarith
  have he2 : e^2 ≤ e := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left he1 he.le
  constructor
  · calc
      P^p*(b*e+z*e^2) ≤ P^p*(b*e+z*e) := by gcongr
      _ = (P^p*(b+z))*e := by ring
  · calc
      P^p*(z*e^2+b*e*Real.exp (-δ*N)) ≤ P^p*(z*e^2+b*e*e) := by gcongr
      _ = (P^p*(b+z))*e^2 := by ring

end Tilt.Price

end TwistBand
