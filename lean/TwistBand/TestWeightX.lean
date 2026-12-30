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
theorem estimated_X {a r d v x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hv : |v| ≤ r) {X : Trial} (hf : Joint.Field a r d X)
    (hb : rowBound 2 (Joint.sectionAt X a) r x) :
    ∑ n ∈ support (K*Q), ‖atHeight v (coeffs X) n a‖^2 ≤ x^2 := by
  have ha : ‖(a : ℂ) - (a : ℂ)‖ ≤ d := by
    simpa only [sub_self, norm_zero] using hd
  exact (Projected.coeff_bound_two hr hf ha hv hx hb).2 (support (K*Q))

end Testing

end TwistBand
