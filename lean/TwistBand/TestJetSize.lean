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
theorem jet_size (hQ : 0 < Q) (hη : 0 < η) (hb : 0 ≤ b)
    (hn : Q ≤ 4*n.natAbs) {y : ℂ} (hy : ‖y‖ ≤ b/(η/(Q:ℝ)^2)) :
    ‖y / (Complex.I*n)‖ ≤ 4*Q/η*b := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hnr : (Q : ℝ) ≤ 4 * (n.natAbs : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n.natAbs : ℝ) := by linarith
  have hnorm : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
    have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast]
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, hnorm]
  apply (div_le_iff₀ hnpos).2
  calc
    ‖y‖ ≤ b / (η / (Q : ℝ)^2) := hy
    _ = (Q : ℝ) / η * b * Q := by
      rw [div_div_eq_mul_div]
      ring
    _ ≤ (Q : ℝ) / η * b * (4 * (n.natAbs : ℝ)) :=
      mul_le_mul_of_nonneg_left hnr (by positivity)
    _ = 4 * Q / η * b * (n.natAbs : ℝ) := by ring

end Testing

end TwistBand
