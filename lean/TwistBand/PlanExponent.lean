-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {p q N B j C : ℕ} {P M e h u δ s a v b x y k z Y : ℝ}
theorem big_enough (hs : 0 < s) (hs1 : s ≤ 1/2) (hu : u = (s⁻¹)^(j+1))
    (hP : 2 ≤ P) (hPu : P ≤ u^8) (hB : 8*C ≤ B) :
    P^C ≤ loss s B j ∧ 0 < goal s B j ∧ goal s B j ≤ 1 ∧
      loss s B j * goal s B j ≤ 1 := by
  have hs' : s ≤ 1 := by linarith
  have hinv : 1 ≤ s⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hs).2 (by simpa using hs')
  have hg : 0 < goal s B j := by
    unfold goal
    exact pow_pos hs _
  refine ⟨?_, hg, ?_, ?_⟩
  · calc
      P^C ≤ (u^8)^C :=
        pow_le_pow_left₀ (by linarith : 0 ≤ P) hPu C
      _ = (s⁻¹)^((8*C)*(j+1)) := by
        rw [← pow_mul, hu, ← pow_mul, Nat.mul_comm (j+1) (8*C)]
      _ ≤ loss s B j := by
        unfold loss
        exact pow_le_pow_right₀ hinv (Nat.mul_le_mul_right (j+1) hB)
  · unfold goal
    simpa only [one_pow] using
      pow_le_pow_left₀ hs.le hs' (B*(j+4)^2)
  · have hexp : B*(j+1) ≤ B*(j+4)^2 := by
      apply Nat.mul_le_mul_left
      nlinarith [Nat.zero_le (j^2)]
    calc
      loss s B j * goal s B j ≤
          (s⁻¹)^(B*(j+4)^2) * goal s B j := by
        unfold loss
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv hexp) hg.le
      _ = 1 := by
        unfold goal
        rw [← mul_pow, inv_mul_cancel₀ hs.ne', one_pow]

end Tilt.Price

end TwistBand
