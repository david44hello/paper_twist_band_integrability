-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Strip

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral

private lemma coefficient_row_bound {r M : ℝ} {f : ℂ → ℂ}
    (hb : ∀ z ∈ strip r, ‖f z‖ ≤ M) (w : ℝ) (hw : |w| ≤ r) (n : ℤ) :
    ‖coefficient (row f w) n‖ ≤ M := by
  have hp : 0 < period := by
    unfold period
    positivity
  unfold coefficient
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    div_le_iff₀ hp]
  calc
    _ ≤ M * |period - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x _
      have hphase : ‖wave (-(n : ℝ)) (x : ℂ)‖ = 1 := by
        simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
      rw [norm_mul, hphase, mul_one]
      exact hb ((x : ℂ) + (w : ℂ) * Complex.I) (by
        simpa [strip] using hw)
    _ = M * period := by rw [sub_zero, abs_of_pos hp]

theorem coefficient_decay {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (h : StripFunction r f) (hs : shiftLaw f r)
    (hb : ∀ z ∈ strip r, ‖f z‖ ≤ M) (v : ℝ) (hv : |v| ≤ r) (n : ℤ) :
    ‖coefficient (row f v) n‖ ≤ M * Real.exp (-(r - |v|) * |(n : ℝ)|) := by
  have hnorm (w : ℝ) (hw : |w| ≤ r) :
      ‖coefficient (row f w) n‖ =
        ‖coefficient (row f 0) n‖ * Real.exp (-(n : ℝ) * w) := by
    rw [hs w hw n, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  obtain ⟨w, hw, he⟩ :
      ∃ w : ℝ, |w| ≤ r ∧ -(n : ℝ) * w = r * |(n : ℝ)| := by
    rcases le_total 0 (n : ℝ) with hn | hn
    · refine ⟨-r, by simp [abs_of_pos hr], ?_⟩
      rw [abs_of_nonneg hn, neg_mul_neg, mul_comm]
    · refine ⟨r, by simp [abs_of_pos hr], ?_⟩
      rw [abs_of_nonpos hn, mul_comm]
  have hbound := coefficient_row_bound hb w hw n
  have hM : 0 ≤ M := (norm_nonneg _).trans hbound
  have hnv : -(n : ℝ) * v ≤ |(n : ℝ)| * |v| := by
    simpa only [abs_mul, abs_neg] using le_abs_self (-(n : ℝ) * v)
  calc
    ‖coefficient (row f v) n‖ =
        ‖coefficient (row f w) n‖ *
          Real.exp (-(n : ℝ) * v - r * |(n : ℝ)|) := by
      rw [hnorm v hv, hnorm w hw, he, mul_assoc, ← Real.exp_add,
        add_comm (r * |(n : ℝ)|), sub_add_cancel]
    _ ≤ M * Real.exp (-(r - |v|) * |(n : ℝ)|) := by
      apply mul_le_mul hbound _ (Real.exp_pos _).le hM
      apply Real.exp_le_exp.mpr
      linarith only [hnv]

end TwistBand
