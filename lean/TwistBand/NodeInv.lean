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
theorem update_bound (h : Bounds p Ω r d M) (hy : y ∈ strip r) (ha : positive p.q M (p.base y))
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : size p.q (p.flux y D) b) (hg : mass p.q (p.force y D) c)
    (hsmall : multiplier M * (b+p.q*c) ≤ u) :
    fixed p.q (p.update y D) ∧ size p.q (p.update y D) u := by
  have hsol := Chain.dirichlet h.hq h.hm ha hb hc hf hg
  have hM : 0 ≤ M := le_trans zero_le_one h.hm
  have hnonneg : 0 ≤ multiplier M * (b+p.q*c) := by
    unfold Chain.multiplier
    positivity
  exact ⟨hsol.1, hsol.2.2.1.mono hnonneg hsmall⟩

end Node

end TwistBand
