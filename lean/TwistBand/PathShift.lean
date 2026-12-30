-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodePath

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem shifted_path (hp : p.path y D) (hc : p.closes y D)
    (he : ∀ j < p.q, p.nodes (y+p.t) (rotate p.q D) j = p.nodes y D (j+1))
    (heq : p.nodes (y+p.t) (rotate p.q D) p.q = p.nodes y D 1 + p.q*(p.t:ℂ)) :
    p.path (y+p.t) (rotate p.q D) := by
  intro j hj hjq
  rw [he j hjq, he (j-1) (by omega), show j - 1 + 1 = j by omega]
  by_cases h : j + 1 < p.q
  · rw [he (j+1) h]
    simpa only [Nat.add_sub_cancel] using hp (j+1) (by omega) h
  · have hq : j + 1 = p.q := by omega
    rw [hq, heq, show j = p.q - 1 by omega]
    exact hc

end Node

end TwistBand
