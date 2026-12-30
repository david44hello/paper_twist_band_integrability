-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Centered
public import TwistBand.NodePos
public import TwistBand.NodeSystem
public import TwistBand.NodeAnalytic
public import TwistBand.NodeArg
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem node_shift (p : Problem) (y : ℂ) (D : Vec)
    (h : ∀ j < p.q, offset p.q (rotate p.q D) j = offset p.q D (j+1)) :
    ∀ j < p.q, p.nodes (y+p.t) (rotate p.q D) j = p.nodes y D (j+1) := by
  intro j hj
  have hoff := h j hj
  unfold offset at hoff
  unfold Problem.nodes Problem.val Problem.arg Problem.phase
  apply congrArg p.V
  rw [Nat.cast_add, Nat.cast_one]
  linear_combination hoff

end Node

end TwistBand
