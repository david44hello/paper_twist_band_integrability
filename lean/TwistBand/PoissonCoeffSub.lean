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
theorem difference_coeff (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    coefficient (fun x => f x - g x) n = coefficient f n - coefficient g n := by
  have hw : Continuous (fun x : ℝ => wave (-(n : ℝ)) x) := by
    unfold wave
    fun_prop
  have hF : IntervalIntegrable
      (fun x : ℝ => f x * wave (-(n : ℝ)) x) volume 0 period :=
    (hf.mul hw).intervalIntegrable 0 period
  have hG : IntervalIntegrable
      (fun x : ℝ => g x * wave (-(n : ℝ)) x) volume 0 period :=
    (hg.mul hw).intervalIntegrable 0 period
  unfold coefficient
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub hF hG, sub_div]

end Poisson

end TwistBand
