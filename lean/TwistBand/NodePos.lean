-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Node

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem base_positive (h : Bounds p Ω r d M) (hy : y ∈ strip r) : positive p.q M (p.base y) := by
  intro j _
  have him : (p.phase y j).im = y.im := by
    simp [Problem.phase, Complex.mul_im]
  have hj : p.phase y j ∈ strip (r+6*d) := by
    change |(p.phase y j).im| ≤ r + 6*d
    rw [him]
    change |y.im| ≤ r at hy
    linarith [h.hd]
  exact (h.coef.2 (p.phase y j) hj).2.2

end Node

end TwistBand
