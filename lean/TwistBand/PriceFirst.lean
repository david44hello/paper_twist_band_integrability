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
theorem one_bounds (hP : 2 ≤ P) (hb : 0 ≤ b) (he : 0 < e) (he1 : e ≤ 1)
    (ht : Real.exp (-δ*N) ≤ e) (p : ℕ) :
    P^p*(e+b*e^2) ≤ (P^p*(1+b))*e ∧
    P^p*(b*e^2+e*Real.exp (-δ*N)) ≤ (P^p*(1+b))*e^2 := by
  have hP0 : 0 < P := by linarith
  have he2 : e^2 ≤ e := by
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he1 he.le
  constructor
  · calc
      P^p*(e+b*e^2) ≤ P^p*(e+b*e) := by gcongr
      _ = (P^p*(1+b))*e := by ring
  · calc
      P^p*(b*e^2+e*Real.exp (-δ*N)) ≤ P^p*(b*e^2+e*e) := by gcongr
      _ = (P^p*(1+b))*e^2 := by ring

end Tilt.Price

end TwistBand
