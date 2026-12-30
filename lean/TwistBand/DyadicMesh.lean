-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Dyadic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Dyadic
variable {f g : ℕ → ℝ} {B n : ℕ}
theorem mesh_facts (n : ℕ) :
    0 < mesh n ∧ mesh n ≤ 1/16384 ∧ 1 ≤ count n ∧
    (count n:ℝ)*(mesh n)^3 ≤ 1 ∧
    1/32 ≤ width (n+1) ∧ width n ≤ 1/16 ∧
    width (n+1) + 256*mesh n = width n := by
  have hpos : 0 < (1/2 : ℝ)^n := by positivity
  have hpow : (1/2 : ℝ)^n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mesh
    positivity
  · unfold mesh
    linarith only [hpow]
  · change 0 < (4 : ℕ)^(n+1)
    positivity
  · have hc : (count n : ℝ) = (4 : ℝ)^n * 4 := by
      simp [count, pow_succ]
    have hprod : (4 : ℝ)^n * ((1/2 : ℝ)^n)^3 ≤ 1 := by
      rw [← pow_mul, Nat.mul_comm n 3, pow_mul, ← mul_pow,
        show (4 : ℝ) * (1/2)^3 = 1/2 by norm_num]
      exact hpow
    rw [hc, mesh]
    calc
      (4 : ℝ)^n * 4 * ((1/2 : ℝ)^n / 16384)^3 =
          ((4 : ℝ)^n * ((1/2 : ℝ)^n)^3) * (4 / 16384^3) := by ring
      _ ≤ 1 * (4 / 16384^3) :=
        mul_le_mul_of_nonneg_right hprod (by norm_num)
      _ ≤ 1 := by norm_num
  · unfold width
    rw [pow_succ]
    linarith only [hpos]
  · unfold width
    linarith only [hpow]
  · unfold width mesh
    rw [pow_succ]
    ring

end Joint.Dyadic

end TwistBand
