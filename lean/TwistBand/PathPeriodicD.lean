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
theorem periodic_vector {W : ℂ → Vec} (h : Paths p Ω r u W)
    (gen : Generating F U Ω p.L) (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period)
    (hy : y ∈ openStrip r) : W (y+period) = W y := by
  obtain ⟨hfix, hsize, hadm, hpath⟩ := h.good y hy
  have hy' : y + period ∈ openStrip r := by
    simpa [openStrip] using hy
  exact (h.unique (y + period) hy' (W y) hfix hsize
    (translate_path hpath gen hadm hv)).symm

end Node

end TwistBand
