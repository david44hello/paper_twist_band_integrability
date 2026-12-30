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
theorem translate_path {D : Vec} {y : ℂ} (hp : p.path y D)
    (gen : Generating F U Ω p.L) (hm : p.admissible Ω y D)
    (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period) :
    p.path (y+period) D := by
  have hnodes (j : ℕ) :
      p.nodes (y+period) D j = p.nodes y D j + period := by
    have harg : p.arg (y+period - gauge p.q D) D j =
        p.arg (y - gauge p.q D) D j + period := by
      unfold Problem.arg Problem.phase
      ring
    unfold Problem.nodes Problem.val
    rw [harg, hv]
  intro j hj hq
  have hprev : (p.nodes y D (j-1), p.nodes y D j) ∈ Ω := by
    have h := hm (j-1) (by omega)
    have he : j-1+1 = j := by omega
    rw [he] at h
    exact h
  rw [hnodes j, hnodes (j+1), hnodes (j-1),
    (euler_partial_laws gen (hm j hq)).1.1,
    (euler_partial_laws gen hprev).1.2]
  exact hp j hj hq

end Node

end TwistBand
