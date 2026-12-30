-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Jet
public import TwistBand.UniformEdges
public import TwistBand.ShiftLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Joint Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {W : Trial} {x t : ℂ}
theorem velocity_periodic {r : ℝ} (hr : 0 < r)
    (hl : ∀ z ∈ Metric.ball t r, ∀ y : ℝ, W (y+period:ℝ) z = W y z + period) :
    Function.Periodic (fun x : ℝ => velocity W x t) period := by
  intro y
  change deriv (W ((y + period : ℝ) : ℂ)) t = deriv (W (y : ℂ)) t
  have he : W ((y + period : ℝ) : ℂ) =ᶠ[𝓝 t]
      (fun z => W (y : ℂ) z + (period : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds t hr] with z hz
    exact hl z hz y
  rw [he.deriv_eq, deriv_add_const]

end Jet

end TwistBand
