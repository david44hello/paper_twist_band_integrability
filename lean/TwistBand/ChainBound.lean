-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem size_bound (hb : 0 ≤ b) (hd : size q D b) :
    mass q D b ∧ ∀ j < q, ‖D j‖ ≤ (q:ℝ)*b := by
  unfold size at hd
  have hm : mass q D b := by
    unfold mass
    refine le_of_sq_le_sq ?_ (mul_nonneg (Nat.cast_nonneg q) hb)
    calc
      (∑ j ∈ Finset.range q, ‖D j‖) ^ 2
          ≤ (q : ℝ) * ∑ j ∈ Finset.range q, ‖D j‖ ^ 2 := by
            simpa [nsmul_eq_mul] using
              Finset.sum_mul_sq_le_sq_mul_sq (Finset.range q)
                (fun _ => (1 : ℝ)) (fun j => ‖D j‖)
      _ ≤ (q : ℝ) * (q * b ^ 2) :=
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q)
      _ = ((q : ℝ) * b) ^ 2 := by ring
  refine ⟨hm, ?_⟩
  intro j hj
  calc
    ‖D j‖ ≤ ∑ i ∈ Finset.range q, ‖D i‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (D i))
        (Finset.mem_range.mpr hj)
    _ ≤ (q : ℝ) * b := hm

end Chain

end TwistBand
