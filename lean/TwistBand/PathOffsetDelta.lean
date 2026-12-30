-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.CenterGauge
public import TwistBand.CenterAnalytic
public import TwistBand.CenterOffsets
public import TwistBand.PathPeriodic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem correction_diff {W : ℂ → Vec}
    (h : Paths p Ω r u W) (hy : y ∈ openStrip r)
    (hw : W (y+p.t) = rotate p.q (W y)) :
    Phase.delta p.t (correction p W) y = W y 0 := by
  have hs : -gauge p.q (rotate p.q (W y)) = W y 0 - gauge p.q (W y) := by
    simpa [offset, integrate] using
      shifted_offset h.hq (h.good y hy).1 0 h.hq
  change -gauge p.q (W (y+p.t)) - (-gauge p.q (W y)) = W y 0
  rw [hw, hs, sub_neg_eq_add, sub_add_cancel]

end Node

end TwistBand
