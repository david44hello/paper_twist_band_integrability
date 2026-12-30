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
theorem stationary_nodes (hfix : p.update y D = D)
    (hdata : fixed p.q (p.update y D) ∧
      system p.q (p.base y) (p.flux y D) (p.force y D) (p.update y D)) :
    fixed p.q D ∧ ∀ j, 0 < j → j < p.q → p.residual y D j = 0 := by
  rw [hfix] at hdata
  refine ⟨hdata.1, ?_⟩
  intro j hj hjq
  have h := hdata.2 j hj hjq
  simp only [Problem.force, if_neg (ne_of_gt hj), Problem.flux] at h
  linear_combination h

end Node

end TwistBand
