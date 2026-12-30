-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem balance_bound (hq : 0 < q) (hm : 1 ≤ M) (hb : 0 ≤ b)
    (ha : positive q M a) (hg : mass q G b)
    (hl : (q:ℝ)/M ≤ ‖total q (fun j => (a j)⁻¹)‖) :
    ‖balance q a G‖ ≤ M^2*b := by
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hd : 0 < ‖total q (fun j => (a j)⁻¹)‖ :=
    lt_of_lt_of_le (div_pos hq' hM) hl
  have hnum : ‖total q (fun j => G j / a j)‖ ≤ M * ((q : ℝ) * b) := by
    unfold total integrate
    unfold mass at hg
    calc
      ‖∑ j ∈ Finset.range q, G j / a j‖
          ≤ ∑ j ∈ Finset.range q, ‖G j / a j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range q, M * ‖G j‖ := by
        refine Finset.sum_le_sum ?_
        intro j hj
        rw [div_eq_mul_inv, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (ha j (Finset.mem_range.mp hj)).2 (norm_nonneg _)
      _ = M * (∑ j ∈ Finset.range q, ‖G j‖) := by
        rw [Finset.mul_sum]
      _ ≤ M * ((q : ℝ) * b) := mul_le_mul_of_nonneg_left hg hM.le
  unfold balance
  rw [norm_div, norm_neg]
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ M * ((q : ℝ) * b) := hnum
    _ = M^2 * b * ((q : ℝ) / M) := by
      rw [← mul_div_assoc, eq_div_iff hM.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg M) hb)

end Chain

end TwistBand
