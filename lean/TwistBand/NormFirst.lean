-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Normalize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}
theorem algebra (hM : 1 ≤ M) {a q f C : ℂ} (ha : M⁻¹ ≤ a.re)
    (h : a*q = f+C) :
    ‖q‖^2 ≤ M^2*‖f‖^2 + 2*M*(C*conj q).re := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hreal : a.re * ‖q‖ ^ 2 =
      (f * conj q).re + (C * conj q).re := by
    rw [← Complex.add_re, ← add_mul, ← h, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hf : (f * conj q).re ≤ ‖f‖ * ‖q‖ := by
    simpa only [norm_mul, Complex.norm_conj] using
      Complex.re_le_norm (f * conj q)
  have hbound : ‖q‖ ^ 2 ≤ M * (‖f‖ * ‖q‖ + (C * conj q).re) := by
    calc
      ‖q‖ ^ 2 = M * (M⁻¹ * ‖q‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
      _ ≤ M * (a.re * ‖q‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) hMpos.le
      _ = M * ((f * conj q).re + (C * conj q).re) := by rw [hreal]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hf le_rfl) hMpos.le
  nlinarith only [hbound, sq_nonneg (M * ‖f‖ - ‖q‖)]

end Normalize

end TwistBand
