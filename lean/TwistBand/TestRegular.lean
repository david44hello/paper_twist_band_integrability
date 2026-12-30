-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem regular (h : Equations t n I H G X Y E) (hz : m n t ≠ 0) :
    H t - G t - X t = (Y t + I) / m n t := by
  have heq := h.localEq.self_of_nhds
  rw [h.zero, sub_zero] at heq
  apply (eq_div_iff hz).2
  rw [mul_comm, mul_sub, heq]
  ring

end Testing

end TwistBand
