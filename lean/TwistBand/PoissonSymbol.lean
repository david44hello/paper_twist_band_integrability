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
theorem decomposition (d v : ℝ) (N : ℕ) (n : ℤ) :
    (1-low d N n) * Real.exp (-(n:ℝ)*v) =
      Real.exp (-d*N)*weight d (n-N)*Real.exp (-(n:ℝ)*(v-d)) +
      Real.exp (-d*N)*weight d (n+N)*Real.exp (-(n:ℝ)*(v+d)) -
      Real.exp (-2*d*N)*weight (2*d) n * Real.exp (-(n:ℝ)*v) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hsum {a b c e : ℝ} (ha : a = c) (hb : b = e) :
      Real.exp a + Real.exp b = Real.exp c + Real.exp e := by
    rw [ha, hb]
  unfold low weight
  rw [sub_sub_cancel, eq_sub_iff_add_eq]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ← Real.exp_add]
  rcases le_total (0 : ℝ) (n : ℝ) with hn | hn
  · rw [abs_of_nonneg hn, abs_of_nonneg (add_nonneg hn hN)]
    rcases le_total (n : ℝ) (N : ℝ) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      apply hsum <;> ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      apply hsum <;> ring
  · rw [abs_of_nonpos hn, abs_of_nonpos (sub_nonpos.mpr (hn.trans hN)),
        sub_neg_eq_add, add_comm (N : ℝ) (n : ℝ)]
    conv_lhs => rw [add_comm]
    rcases le_total (0 : ℝ) ((n : ℝ) + (N : ℝ)) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      apply hsum <;> ring
    · rw [abs_of_nonpos h, max_eq_right h]
      apply hsum <;> ring

end Poisson

end TwistBand
