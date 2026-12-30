-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem primitive_bound (hc : 0 ≤ c) (hf : mass q F c) :
    size q (fun j => -integrate F (j+1)) (q*c) ∧
    ∀ j ≤ q, ‖integrate F j‖ ≤ q*c := by
  have h : ∀ j ≤ q, ‖integrate F j‖ ≤ q*c := by
    intro j hj
    unfold integrate
    calc
      ‖∑ i ∈ Finset.range j, F i‖ ≤ ∑ i ∈ Finset.range j, ‖F i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range q, ‖F i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
          (fun i _ _ => norm_nonneg (F i))
      _ ≤ q*c := hf
  refine ⟨?_, h⟩
  unfold size
  calc
    (∑ j ∈ Finset.range q, ‖-integrate F (j+1)‖^2) ≤
        ∑ _j ∈ Finset.range q, (q*c)^2 := by
      refine Finset.sum_le_sum ?_
      intro j hj
      rw [norm_neg]
      exact sq_le_sq'
        ((neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg q) hc)).trans
          (norm_nonneg _))
        (h (j+1) (Finset.mem_range.mp hj))
    _ = q*(q*c)^2 := by simp [nsmul_eq_mul]

end Chain

end TwistBand
