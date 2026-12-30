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
theorem shifted_symbol {m n : ℤ} (hg : Continuous g) :
    coefficient (fun x : ℝ => wave m x * g x) n = coefficient g (n-m) := by
  have hw (x : ℝ) :
      wave m x * wave (-(n : ℝ)) x = wave (-((n - m : ℤ) : ℝ)) x := by
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold coefficient
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change wave m x * g x * wave (-(n : ℝ)) x =
    g x * wave (-((n - m : ℤ) : ℝ)) x
  rw [mul_comm (wave m x) (g x), mul_assoc, hw x]

end Poisson

end TwistBand
