-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem denom (hq : 0 < q) (hm : 1 ≤ M) (ha : positive q M a) :
    (q:ℝ)/M ≤ ‖total q (fun j => (a j)⁻¹)‖ ∧
    total q (fun j => (a j)⁻¹) ≠ 0 ∧ ∀ j < q, a j ≠ 0 := by
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hden : (q : ℝ) / M ≤ ‖total q (fun j => (a j)⁻¹)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    unfold total integrate
    rw [Complex.re_sum]
    calc
      (q : ℝ) / M = ∑ _j ∈ Finset.range q, M⁻¹ := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum fun j hj => (ha j (Finset.mem_range.mp hj)).1
  refine ⟨hden, ?_, ?_⟩
  · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    exact norm_pos_iff.mp (lt_of_lt_of_le (div_pos hq' hM) hden)
  · intro j hj h
    have hpos : 0 < ((a j)⁻¹).re :=
      lt_of_lt_of_le (inv_pos.mpr hM) (ha j hj).1
    simp [h] at hpos

end Chain

end TwistBand
