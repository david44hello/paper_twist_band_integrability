-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeSample
public import TwistBand.NodeFlux

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem fits_ball {P N ε : ℝ} (hq : 0 < p.q) (hd : 0 < d)
    (hN : p.q*d ≤ N) (hP : 1 ≤ P) (he : 0 < ε)
    (hfit : 16*N*P*ε ≤ 1) :
    p.q*(4*(d^2*(P*ε))) ≤ d/4 := by
  have hPe : 0 ≤ P * ε := mul_nonneg (zero_le_one.trans hP) he.le
  have hscale := mul_le_mul_of_nonneg_right hN hPe
  have hbound : (p.q : ℝ) * d * (P * ε) ≤ 1 / 16 := by
    linarith only [hscale, hfit]
  calc
    (p.q : ℝ) * (4 * (d^2 * (P * ε))) =
        ((p.q : ℝ) * d * (P * ε)) * (4 * d) := by ring
    _ ≤ (1 / 16) * (4 * d) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = d / 4 := by ring

end Node

end TwistBand
