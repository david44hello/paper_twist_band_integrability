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
variable {p q N B j C : ℕ} {P M e h u δ s a v b x y k z Y : ℝ}
theorem polynomial_index (j : ℕ) : ((j:ℝ)+4)^2 ≤ 16*4^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ (4 : ℝ) j]
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith [sq_nonneg (j : ℝ)]

end Tilt.Price

end TwistBand
