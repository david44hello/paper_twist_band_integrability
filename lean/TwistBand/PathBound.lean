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
theorem path_bound {W : ℂ → Vec} (h : Paths p Ω r u W) (hu : 0 ≤ u) :
    AnalyticOnNhd ℂ (correction p W) (openStrip r) ∧
    ∀ y ∈ openStrip r, ‖correction p W y‖ ≤ p.q*u := by
  constructor
  · intro y hy
    exact (analytic_gauge (z := y) (W := W)
      (fun j => h.analytic j y hy) p.q).neg
  · intro y hy
    rw [correction, norm_neg]
    exact (gauge_bound h.hq hu (h.good y hy).2.1).1

end Node

end TwistBand
