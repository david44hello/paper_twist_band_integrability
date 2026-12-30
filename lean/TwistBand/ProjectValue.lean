-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Projection

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem wave_bound {n : ℤ} {z : ℂ} :
    ‖wave n z‖ = ‖weightAt z.im n‖ := by
  rw [wave, weightAt, Complex.norm_exp, Complex.ofReal_exp,
    Complex.norm_exp, Complex.ofReal_re]
  simp [Complex.mul_re, Complex.mul_im, neg_mul]

end Projected

end TwistBand
