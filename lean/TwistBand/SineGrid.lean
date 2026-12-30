-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Divisors
public import TwistBand.Grid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Divisors Spectral

private theorem phase_abs_le_pi (α : ℝ) (n : ℤ) :
    |phase α n| ≤ Real.pi := by
  have hp : 0 < period := by
    unfold period
    positivity
  let x : ℝ := (n : ℝ) * α / period
  have heq : phase α n = (x - (round x : ℝ)) * period := by
    unfold phase
    rw [sub_mul, show x * period = (n : ℝ) * α from
      div_mul_cancel₀ _ hp.ne']
  rw [heq, abs_mul, abs_of_pos hp]
  calc
    _ ≤ (1 / 2 : ℝ) * period := by
      exact mul_le_mul_of_nonneg_right (abs_sub_round x) hp.le
    _ = Real.pi := by
      unfold period
      ring

private theorem wave_eq_phase_exp (α : ℝ) (n : ℤ) :
    wave n α = Complex.exp ((phase α n : ℂ) * Complex.I) := by
  let k : ℤ := round ((n : ℝ) * α / period)
  have hk :
      Complex.exp ((((k : ℝ) * period : ℝ) : ℂ) * Complex.I) = 1 := by
    unfold period
    convert Complex.exp_int_mul_two_pi_mul_I k using 2 <;>
      push_cast <;> ring
  unfold wave phase
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hk, div_one,
    Complex.ofReal_mul]
  congr 1
  ring

private theorem exp_sub_one_norm_sq (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 =
      (2 * Real.sin (|x| / 2)) ^ 2 := by
  have hcos_abs : Real.cos |x| = Real.cos x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, Real.cos_neg]
  have hc := Real.cos_two_mul (|x| / 2)
  rw [show 2 * (|x| / 2) = |x| by ring, hcos_abs] at hc
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, one_mul, sub_zero, add_zero, zero_add,
    Real.exp_zero]
  nlinarith only [hc, Real.sin_sq_add_cos_sq x,
    Real.sin_sq_add_cos_sq (|x| / 2)]

private theorem sine_chord_lower_bound (t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ Real.pi / 2) :
    (2 / Real.pi) * t ≤ Real.sin t := by
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  rcases ht.eq_or_lt with h0 | h0
  · simp [← h0]
  rcases ht'.eq_or_lt with hπ | hπ
  · rw [hπ, Real.sin_pi_div_two]
    linarith
  obtain ⟨u, hu, eu⟩ := exists_deriv_eq_slope Real.sin h0
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
  obtain ⟨v, hv, ev⟩ := exists_deriv_eq_slope Real.sin hπ
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
  rw [(Real.hasDerivAt_sin u).deriv, Real.sin_zero, sub_zero, sub_zero] at eu
  rw [(Real.hasDerivAt_sin v).deriv, Real.sin_pi_div_two] at ev
  have hvπ : v ≤ Real.pi := by
    linarith [hv.2, Real.pi_pos]
  have huv : Real.cos v ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu.1.le hvπ (hu.2.trans hv.1).le
  rw [eu, ev] at huv
  have hs := (div_le_div_iff₀ (sub_pos.mpr hπ) h0).mp huv
  nlinarith only [hs]

private theorem exp_sub_one_lower_bound (x : ℝ) (hx : |x| ≤ Real.pi) :
    (2 / Real.pi) * |x| ≤
      ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ := by
  have hs : (2 / Real.pi) * (|x| / 2) ≤ Real.sin (|x| / 2) := by
    apply sine_chord_lower_bound
    · positivity
    · exact div_le_div_of_nonneg_right hx (by norm_num)
  calc
    (2 / Real.pi) * |x| = 2 * ((2 / Real.pi) * (|x| / 2)) := by ring
    _ ≤ 2 * Real.sin (|x| / 2) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ := by
      exact le_of_sq_le_sq (exp_sub_one_norm_sq x).ge (norm_nonneg _)

theorem multiplier_sine (α : ℝ) (n : ℤ) :
    (2 / Real.pi) * |phase α n| ≤ ‖multiplier α n‖ := by
  unfold multiplier
  rw [wave_eq_phase_exp]
  exact exp_sub_one_lower_bound (phase α n) (phase_abs_le_pi α n)

end TwistBand
