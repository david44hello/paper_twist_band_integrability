-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Poisson
public import TwistBand.WaveReproduce

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division
open scoped ComplexConjugate
variable {d r v B : ℝ} {N : ℕ} {f g : ℝ → ℂ}
theorem projected_laws (d : ℝ) (N : ℕ) (F : Fn) :
    AnalyticOnNhd ℂ (project d N F) univ ∧ Function.Periodic (project d N F) (period:ℂ) := by
  constructor
  · have hd : Differentiable ℂ (project d N F) := by
      unfold project wave
      fun_prop
    exact hd.differentiableOn.analyticOnNhd isOpen_univ
  · intro z
    unfold project
    refine Finset.sum_congr rfl ?_
    intro n _
    have h : Complex.I * ((n : ℝ) : ℂ) * (period : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      unfold period
      push_cast
      ring
    have he : Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (period : ℂ)) = 1 := by
      rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    unfold wave
    rw [mul_add, Complex.exp_add, he, mul_one]

end Poisson

end TwistBand
