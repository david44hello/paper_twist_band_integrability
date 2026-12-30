-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem reduced_center {n i : ℤ} (hn : n ≠ 0) :
    ∃ (q : ℕ) (j : ℤ), 0 < q ∧ q ≤ n.natAbs ∧ IsCoprime j (q:ℤ) ∧
      center n i = center q j := by
  let r : ℚ := (i : ℚ) / (n : ℚ)
  have hd : 0 < r.den := r.den_pos
  have hr : (i : ℚ) / (n : ℚ) = (r.num : ℚ) / (r.den : ℚ) :=
    (Rat.num_div_den r).symm
  have hcross : i * (r.den : ℤ) = r.num * n := by
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hdQ : (r.den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    exact_mod_cast (div_eq_div_iff hnQ hdQ).mp hr
  have hmul : r.den ∣ r.num.natAbs * n.natAbs := by
    rw [← Int.natAbs_mul, ← hcross, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_left _ _
  have hdvd : r.den ∣ n.natAbs :=
    r.reduced.symm.dvd_of_dvd_mul_left hmul
  refine ⟨r.den, r.num, hd, Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd, ?_, ?_⟩
  · rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact r.reduced
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hdR : (r.den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hR : (i : ℝ) * (r.den : ℝ) = (r.num : ℝ) * (n : ℝ) := by
      exact_mod_cast hcross
    unfold Disk.center
    rw [Int.cast_natCast, div_eq_div_iff hnR hdR]
    linear_combination period * hR

end Testing

end TwistBand
