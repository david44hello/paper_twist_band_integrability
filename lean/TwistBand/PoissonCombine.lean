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
theorem three_coeff {h : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (a b : ℂ) (n : ℤ) :
    coefficient (fun x => a*f x + a*g x - b*h x) n =
      a*coefficient f n + a*coefficient g n - b*coefficient h n := by
  have hw : Continuous (fun x : ℝ => wave (-(n : ℝ)) x) := by
    unfold wave
    fun_prop
  have hi (c : ℂ) (u : ℝ → ℂ) (hu : Continuous u) :
      IntervalIntegrable (fun x : ℝ => c * (u x * wave (-(n : ℝ)) x))
        volume 0 period := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (hu.mul hw)
  unfold coefficient
  simp only [sub_mul, add_mul, mul_assoc]
  rw [intervalIntegral.integral_sub ((hi a f hf).add (hi a g hg)) (hi b h hh),
      intervalIntegral.integral_add (hi a f hf) (hi a g hg)]
  simp only [intervalIntegral.integral_const_mul]
  ring

end Poisson

end TwistBand
