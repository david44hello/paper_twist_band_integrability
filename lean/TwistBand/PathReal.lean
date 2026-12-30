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
theorem conjugate_vector {q : ℕ} (hf : fixed q D) (hs : size q D u) :
    fixed q (fun j => star (D j)) ∧ size q (fun j => star (D j)) u := by
  rcases hf with ⟨ht, hz⟩
  constructor
  · constructor
    · change (∑ j ∈ Finset.range q, D j) = 0 at ht
      change (∑ j ∈ Finset.range q, starRingEnd ℂ (D j)) = 0
      rw [← map_sum, ht, map_zero]
    · intro j hj
      simp only [hz j hj, star_zero]
  · simpa only [size, norm_star] using hs

end Node

end TwistBand
