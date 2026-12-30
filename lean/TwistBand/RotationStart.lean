-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RotationPolynomial
public import TwistBand.RotationApprox
public import TwistBand.RotationAverage
public import TwistBand.RotationBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

/-- For any target error first fix a polynomial. Shrinking the parameter
disk afterwards keeps both the polynomial and its derivative bounded. -/
theorem normalize_coefficient {a : ℝ → ℝ} {α ε : ℝ} (hi : Irrational (α/period))
    (hc : Continuous a) (hp : Function.Periodic a period) (ha : ∀ x, 0 < a x)
    (he : 0 < ε) :
    ∃ C B r : ℝ, 1 ≤ B ∧ 0 < r ∧ ∃ Z : Fn,
      AnalyticOnNhd ℂ Z univ ∧ Function.Periodic Z (period:ℂ) ∧
      (∀ z, Z (conj z) = conj (Z z)) ∧
      (∀ z ∈ strip 1, ‖Z z‖ ≤ B ∧ ‖deriv Z z‖ ≤ B) ∧
      ∀ z ∈ strip r, ‖(a z.re:ℂ) * (1 + Phase.delta α Z z) - C‖ ≤ ε := by
  obtain ⟨C,D,hD,f,hf,hm,hid⟩ := normalize_trace hc hp ha
  obtain ⟨χ,r,hr,hs,he'⟩ := approximate_trace hf (div_pos he hD)
  obtain ⟨Z,hZ,hpZ,hrZ,hsol⟩ := solve_polynomial hi hr hm hs
  obtain ⟨B,hB,hb⟩ := polynomial_bound hZ hpZ
  refine ⟨C,B,r,hB,hr,Z,hZ,hpZ,hrZ,hb,?_⟩
  intro z hz
  have eq : (a z.re:ℂ) * (1 + (f z.re:ℂ)) = C := by exact_mod_cast (hid z.re).2
  change ‖(a z.re:ℂ) * (1 + (Z (z+α)-Z z)) - C‖ ≤ ε
  rw [hsol z, ← eq, ← mul_sub, add_sub_add_left_eq_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha _)]
  exact (mul_le_mul (hid z.re).1 (he' z hz) (norm_nonneg _) hD.le).trans
    (by rw [mul_div_cancel₀ _ hD.ne'])

end Joint

end TwistBand
