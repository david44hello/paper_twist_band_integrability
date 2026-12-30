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

theorem tail_limit (hs : 0 < s) (hs1 : s ≤ 1/4) (hB : 16*(B:ℝ)*s ≤ 1)
    (hi : ((j:ℝ)+4)^2 ≤ 16*4^j) (hu : u = (s⁻¹)^(j+1))
    (hd : δ = (u⁻¹)^4) (hN : u^6 ≤ N) :
    Real.exp (-δ*N) ≤ goal s B j := by
  have hinv : 4 ≤ s⁻¹ := by
    rw [← one_div, le_div_iff₀ hs]
    linarith
  have hBs : 16 * (B : ℝ) ≤ s⁻¹ := by
    rw [← one_div, le_div_iff₀ hs]
    exact hB
  have hu0 : u ≠ 0 := by
    rw [hu]
    positivity
  have hδN : u^2 ≤ δ * (N : ℝ) := by
    rw [hd]
    calc
      u^2 = (u⁻¹)^4 * (u^4 * u^2) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
      _ = (u⁻¹)^4 * u^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
  have hsq : 4 ≤ (s⁻¹)^2 := by
    nlinarith only [hinv, sq_nonneg (s⁻¹ - 2)]
  have hpow : (4 : ℝ)^j ≤ ((s⁻¹)^j)^2 := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hsq j
  have hlog : Real.log (s⁻¹) ≤ s⁻¹ :=
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)).trans
      (sub_le_self _ zero_le_one)
  have hmain :
      (B : ℝ) * ((j : ℝ) + 4)^2 * Real.log (s⁻¹) ≤ δ * (N : ℝ) := by
    calc
      _ ≤ (B : ℝ) * ((j : ℝ) + 4)^2 * s⁻¹ :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ (B : ℝ) * (16 * 4^j) * s⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)
      _ = (16 * (B : ℝ)) * 4^j * s⁻¹ := by ring
      _ ≤ s⁻¹ * ((s⁻¹)^j)^2 * s⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hBs hpow (by positivity) (by positivity)) (by positivity)
      _ = u^2 := by
        rw [hu, pow_succ (s⁻¹) j]
        ring
      _ ≤ _ := hδN
  unfold goal
  rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos hs _),
    Real.log_exp, Real.log_pow]
  push_cast
  rw [Real.log_inv] at hmain
  linarith only [hmain]

end Tilt.Price

end TwistBand
