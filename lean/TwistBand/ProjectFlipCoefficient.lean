-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectRow
public import TwistBand.ProjectInputConj

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}

private lemma reflected_wave_period (n : ℤ) :
    wave n (period : ℂ) = 1 := by
  unfold wave
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨n, ?_⟩
  unfold period
  push_cast
  ring

private lemma reflected_wave (n : ℤ) (x : ℝ) :
    wave n ((period : ℂ) - (x : ℂ)) = wave (-(n : ℝ)) x := by
  calc
    _ = wave n (period : ℂ) * wave (-(n : ℝ)) x := by
      unfold wave
      rw [← Complex.exp_add, Complex.ofReal_neg]
      congr 1
      ring
    _ = _ := by rw [reflected_wave_period, one_mul]

private lemma reflected_integral (f : ℝ → ℂ) :
    (∫ x in (0 : ℝ)..period, f (period - x)) =
      ∫ x in (0 : ℝ)..period, f x := by
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

theorem reflected_coefficient (hr : 0 ≤ r) (ha : Joint.Field α r d A)
    (ht : ‖t-(α:ℂ)‖ ≤ d) (n : ℤ) :
    coeffs (reflection A) n t = coeffs A (-n) t := by
  let f : ℝ → ℂ := fun x => A x t * wave n x
  have hf (x : ℝ) :
      f (period - x) = A (-(x : ℂ)) t * wave (-(n : ℝ)) x := by
    have hA : A (-(x : ℂ) + (period : ℂ)) t = A (-(x : ℂ)) t :=
      ha.per t ht (-(x : ℂ))
    dsimp only [f]
    rw [Complex.ofReal_sub, reflected_wave, sub_eq_add_neg,
      add_comm (period : ℂ), hA]
  have hi := reflected_integral f
  simp_rw [hf] at hi
  simp only [coeffs, reflection, coefficient, Int.cast_neg, neg_neg]
  exact congrArg (fun z : ℂ => z / (period : ℂ)) hi

end Projected

end TwistBand
