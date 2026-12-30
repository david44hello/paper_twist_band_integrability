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
theorem summable_weights (hd : 0 < d) :
    Summable (fun n : ℤ => ‖(weight d n:ℂ)‖) := by
  have hgeo : Summable (fun n : ℕ => Real.exp (-d) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have hnat : Summable (fun n : ℕ => ‖(weight d (n : ℤ) : ℂ)‖) := by
    refine hgeo.congr ?_
    intro n
    rw [weight, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg n), mul_comm (-d), Real.exp_nat_mul]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact hnat
  · simpa only [weight, Int.cast_neg, abs_neg] using hnat

end Poisson

end TwistBand
