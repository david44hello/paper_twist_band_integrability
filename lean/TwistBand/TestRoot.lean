-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem root_criterion (n : ℤ) (t : ℂ) : m n t = 0 ↔ wave n t = 1 := by
  have h : wave n (-t) = (wave n t)⁻¹ := by
    unfold wave
    rw [mul_neg, Complex.exp_neg]
  rw [m, h, sub_eq_zero, eq_comm, inv_eq_one]

end Testing

end TwistBand
