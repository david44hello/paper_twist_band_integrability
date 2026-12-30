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
theorem truncation (hd : 0 < d) (N : ℕ) (n : ℤ) :
    0 ≤ low d N n ∧ low d N n ≤ 1 ∧ low d N (-n) = low d N n ∧
    (n ∉ Finset.Icc (-(N:ℤ)) (N:ℤ) → low d N n = 0) := by
  unfold low
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply sub_nonneg.mpr
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ _)
  · exact sub_le_self _ (Real.exp_pos _).le
  · rw [Int.cast_neg, abs_neg]
  · intro hn
    have h : (N : ℝ) ≤ |(n : ℝ)| := by
      apply le_of_not_gt
      intro hlt
      obtain ⟨hl, hu⟩ := abs_lt.mp hlt
      apply hn
      apply Finset.mem_Icc.mpr
      constructor
      · exact_mod_cast hl.le
      · exact_mod_cast hu.le
    rw [max_eq_right (sub_nonpos.mpr h), mul_zero, Real.exp_zero, sub_self]

end Poisson

end TwistBand
