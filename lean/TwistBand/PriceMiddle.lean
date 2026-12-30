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
theorem balance_price {M h e : ℝ} :
    (h*e+M^2*(h*e))*M = mid M h*e := by
  unfold mid
  ring

end Tilt.Price

end TwistBand
