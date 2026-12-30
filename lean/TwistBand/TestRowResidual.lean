-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestAssembly

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem test_residue {a r v : ℝ} {R G X Y E : Trial} {n : ℤ}
    (hr : 0 < r) (hv : |v| ≤ r) (hR : AnalyticOnNhd ℂ (Joint.sectionAt R a) (strip r))
    (hp : Function.Periodic (Joint.sectionAt R a) (period:ℂ))
    (hY : Joint.Field a r 0 Y) (hYb : rowBound 1 (Joint.sectionAt Y a) r b)
    (hrz : coeffs E n a = 0)
    (h : coeffs E n a = m n a * (coeffs G n a + coeffs X n a) + coeffs R n a + coeffs Y n a)
    (hz : m n a = 0) : ‖atHeight v (coeffs R) n a‖ ≤ b := by
  rw [hrz, hz, zero_mul, zero_add] at h
  have hneg : coeffs R n a = -coeffs Y n a :=
    eq_neg_iff_add_eq_zero.mpr h.symm
  have hw : atHeight v (coeffs R) n a = -(atHeight v (coeffs Y) n a) := by
    simp only [atHeight, hneg, neg_mul]
  rw [hw, norm_neg]
  have ht : ‖(a : ℂ) - (a : ℂ)‖ ≤ (0 : ℝ) := by simp
  apply coeff_bound_one <;> assumption

end Testing

end TwistBand
