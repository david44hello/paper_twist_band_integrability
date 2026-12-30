-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChargeGlobal
public import TwistBand.TestTail

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Charges
open Division Spectral
open scoped ComplexConjugate
variable {η l s e M k c P h B x b g i j z : ℝ} {q Q K : ℕ}
theorem global_bound (hh : 0 ≤ h) (hB : 0 ≤ B) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : k = globalK h B i j)
    (hs : 0 < s) (he : 0 < e) (he1 : e ≤ 1) :
    h*B*s*e ≤ k*s*e ∧ i*s^3*e^2 ≤ k*s^3*e^2 ∧ j*s^2*e^2 ≤ k*s^2*e^2 ∧
      2*(B*s^2*e+j*s^2*e^2) ≤ k*s^2*e := by
  obtain ⟨_, hhB, hik, hjk, hsum⟩ := global_facts hh hB hi hj hk
  have he2 : e^2 ≤ e := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left he1 he.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhB hs.le) he.le
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hik (pow_nonneg hs.le 3)) (sq_nonneg e)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hjk (sq_nonneg s)) (sq_nonneg e)
  · calc
      2*(B*s^2*e+j*s^2*e^2) ≤ 2*(B*s^2*e+j*s^2*e) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left he2 (mul_nonneg hj (sq_nonneg s))))
          (by norm_num)
      _ = 2*(B+j)*s^2*e := by ring
      _ ≤ k*s^2*e := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsum (sq_nonneg s)) he.le

end Joint.Charges

end TwistBand
