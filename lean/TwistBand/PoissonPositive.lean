-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Poisson
public import TwistBand.FourierAction
public import TwistBand.WaveYoung

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division
open scoped ComplexConjugate
variable {d r v B : ℝ} {N : ℕ} {f g : ℝ → ℂ}
theorem formula_positive {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(1-z)⁻¹ + (1-conj z)⁻¹ - 1‖ = ((1-z)⁻¹ + (1-conj z)⁻¹ - 1).re := by
  have h₁ : 1 - z ≠ 0 := by
    intro h
    have he : (1 : ℂ) = z := sub_eq_zero.mp h
    rw [← he, norm_one] at hz
    exact (lt_irrefl _) hz
  have h₂ : 1 - conj z ≠ 0 := by
    intro h
    apply h₁
    simpa using congrArg (fun w : ℂ => conj w) h
  have hmul (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have heq : (1-z)⁻¹ + (1-conj z)⁻¹ - 1 =
      (((1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = (1 - z * conj z) / ((1 - z) * conj (1 - z)) := by
        rw [map_sub, map_one]
        field_simp [h₁, h₂] <;> ring
      _ = _ := by
        rw [hmul z, hmul (1 - z), Complex.ofReal_div,
          Complex.ofReal_sub, Complex.ofReal_one]
  have hnonneg : 0 ≤ (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    apply div_nonneg
    · nlinarith [norm_nonneg z]
    · exact sq_nonneg _
  rw [heq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hnonneg, Complex.ofReal_re]

end Poisson

end TwistBand
