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
theorem stationary_update (h : Bounds p Ω r d M) (hy : y-gauge p.q D ∈ strip r) (hf : fixed p.q D)
    (hp : p.path y D) : p.centered y D = D := by
  obtain ⟨h0, ha⟩ := (denom h.hq h.hm (base_positive h hy)).2
  have hs := fixed_solve h0 ha
    (p.flux (y - gauge p.q D) D) (p.force (y - gauge p.q D) D)
  unfold Problem.centered Problem.update
  refine fixed_unique h0 ha hs.1 hf hs.2 ?_
  intro j hj hjq
  have he := hp j hj hjq
  unfold Problem.nodes at he
  unfold Problem.force Problem.flux Problem.residual
  rw [if_neg (Nat.ne_of_gt hj), he, mul_zero]
  unfold Problem.used
  ring

end Node

end TwistBand
