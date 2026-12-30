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
theorem step_width (hs : 0 < s) (hs' : s ≤ 1/1024) (hu : u = (s⁻¹)^(j+1))
    (hd : δ = (u⁻¹)^4) :
    let r := Joint.inner s j
    let d := Joint.inner (s^2) j
    0 < δ ∧ 1000*δ < d ∧ 8*d < r ∧ r ≤ s ∧
      Joint.inner s (j+1) ≤ r-32*δ ∧ Joint.inner (s^2) (j+1) ≤ d-32*δ ∧ 2 ≤ u := by
  dsimp only
  have hδ : δ = (s^4)^j * s^4 := by
    rw [hd, hu, ← inv_pow, inv_inv, ← pow_mul, Nat.mul_comm (j+1) 4,
      pow_mul, pow_succ (s^4) j]
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hs2 : s^2 ≤ 1/1048576 := by
    calc
      s^2 ≤ (1/1024 : ℝ)^2 := pow_le_pow_left₀ hs.le hs' 2
      _ = 1/1048576 := by norm_num
  have hs2' : s^2 ≤ s/1024 := by
    calc
      s^2 = s*s := sq s
      _ ≤ s*(1/1024) := mul_le_mul_of_nonneg_left hs' hs.le
      _ = s/1024 := by ring
  have hcoeff : 256000 * s^4 ≤ s^2 := by
    calc
      256000 * s^4 = (256000 * s^2) * s^2 := by ring
      _ ≤ 1 * s^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hs2]) (sq_nonneg s)
      _ = s^2 := one_mul _
  have hs4 : s^4 ≤ 1/2 := by
    linarith only [hcoeff, hs2]
  have hq0 : 0 ≤ (1/2 : ℝ)^j := by positivity
  have hq1 : (1/2 : ℝ)^j ≤ 1 := by
    simpa only [one_pow] using
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) ≤ 1) j)
  have hbudget : 256000 * δ ≤ s^2 * (1/2 : ℝ)^j := by
    rw [hδ]
    calc
      256000 * ((s^4)^j * s^4) = (256000 * s^4) * (s^4)^j := by ring
      _ ≤ s^2 * (1/2 : ℝ)^j :=
        mul_le_mul hcoeff (pow_le_pow_left₀ (by positivity) hs4 j)
          (by positivity) (sq_nonneg s)
  have hdrop (t : ℝ) (ht : s^2 ≤ t) :
      Joint.inner t (j+1) ≤ Joint.inner t j - 32*δ := by
    have hb := hbudget.trans (mul_le_mul_of_nonneg_right ht hq0)
    have hgap : Joint.inner t j - Joint.inner t (j+1) =
        t * (1/2 : ℝ)^j / 256 := by
      unfold Joint.inner
      rw [pow_succ]
      ring
    linarith only [hgap, hb, hδpos]
  refine ⟨hδpos, ?_, ?_, ?_, hdrop s (by linarith only [hs2', hs]),
    hdrop (s^2) le_rfl, ?_⟩
  · unfold Joint.inner
    rw [mul_add, mul_one]
    linarith only [hbudget, hδpos, sq_nonneg s]
  · have hlt : 8*s^2 < s := by
      linarith only [hs2', hs]
    unfold Joint.inner
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right hlt (by positivity)) (by norm_num)
  · unfold Joint.inner
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 128)).2
    exact mul_le_mul_of_nonneg_left (by linarith only [hq1]) hs.le
  · have hi : 2 ≤ s⁻¹ := by
      rw [← one_div, le_div_iff₀ hs]
      linarith only [hs']
    have hp : 1 ≤ (s⁻¹)^j :=
      one_le_pow₀ (by linarith only [hi] : 1 ≤ s⁻¹)
    rw [hu, pow_succ]
    calc
      (2 : ℝ) ≤ s⁻¹ := hi
      _ = 1 * s⁻¹ := (one_mul _).symm
      _ ≤ (s⁻¹)^j * s⁻¹ :=
        mul_le_mul_of_nonneg_right hp (inv_pos.mpr hs).le

end Tilt.Price

end TwistBand
