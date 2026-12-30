-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem exact_length (hq : 0 < q) (D : Vec) :
    0 ≤ length q D ∧ size q D (length q D) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs : 0 ≤ ∑ j ∈ Finset.range q, ‖D j‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold length
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold size
  apply le_of_eq
  rw [Real.sq_sqrt (div_nonneg hs hq'.le), mul_comm (q : ℝ),
    div_mul_cancel₀ _ hq'.ne']

end Chain

end TwistBand
