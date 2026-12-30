-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Typical

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Typical
variable {Q n : ℕ} {c : ℝ}

private lemma bound_step (hQ : 0 < Q) (hc : 0 < c) (m : ℕ) :
    bound (m+1) Q c ≤
      c * Q / ((Q : ℝ) + m) - c * Q / ((Q : ℝ) + m + 1) := by
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hx : 0 < (Q : ℝ) + m := by positivity
  have hy : 0 < (Q : ℝ) + m + 1 := by positivity
  calc
    bound (m+1) Q c = c * Q / ((Q : ℝ) + m + 1)^2 := by
      unfold bound
      rw [Nat.cast_add, Nat.cast_one]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      field_simp <;> ring
    _ ≤ c * Q / (((Q : ℝ) + m) * ((Q : ℝ) + m + 1)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) hy.le
    _ = c * Q / ((Q : ℝ) + m) - c * Q / ((Q : ℝ) + m + 1) := by
      field_simp <;> ring

private lemma bound_partial_sum (hQ : 0 < Q) (hc : 0 < c) (N : ℕ) :
    (∑ m ∈ Finset.range N, 4 * bound (m+1) Q c) ≤
      4 * (c - c * Q / ((Q : ℝ) + N)) := by
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  induction N with
  | zero =>
    have hcancel : c * (Q : ℝ) / Q = c := by field_simp
    simp [hcancel]
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    linarith [bound_step hQ hc N]

theorem bound_sum (hQ : 0 < Q) (hc : 0 < c) :
    ∑' m : ℕ, ENNReal.ofReal (4*bound (m+1) Q c) ≤ ENNReal.ofReal (4*c) := by
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hn (m : ℕ) : 0 ≤ 4 * bound (m+1) Q c := by
    unfold bound
    positivity
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => hn m)]
  apply ENNReal.ofReal_le_ofReal
  refine (bound_partial_sum hQ hc N).trans ?_
  have htail : 0 ≤ c * Q / ((Q : ℝ) + N) := by positivity
  linarith

end Typical

end TwistBand
