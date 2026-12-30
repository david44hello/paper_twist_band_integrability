-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Symbol

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral
open scoped FourierTransform

private theorem fourier_l1_bound (f : ℝ → ℂ) (x : ℝ) :
    ‖𝓕 f x‖ ≤ ∫ y, ‖f y‖ := by
  first
  | exact VectorFourier.norm_fourierIntegral_le_integral_norm ..
  | refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
    apply integral_congr_ae
    filter_upwards with y
    simp [norm_smul]
  | rw [Real.fourier_real_eq_integral_exp_smul]
    refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
    apply integral_congr_ae
    filter_upwards with y
    simp [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem fourier_deriv_norm_bound
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hi : MeasureTheory.Integrable f)
    (hi' : MeasureTheory.Integrable (deriv f)) (x : ℝ) :
    |x| * ‖𝓕 f x‖ ≤ ‖𝓕 (deriv f) x‖ := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hp : 1 ≤ 2 * Real.pi := by
    linarith [Real.pi_gt_three]
  calc
    |x| * ‖𝓕 f x‖ ≤ (2 * Real.pi) * (|x| * ‖𝓕 f x‖) :=
      le_mul_of_one_le_left (by positivity) hp
    _ = ‖𝓕 (deriv f) x‖ := by
      rw [Real.fourier_deriv] <;> try assumption
      norm_num [norm_smul, norm_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos Real.pi_pos] <;> ring

private theorem fourier_weighted_bound
    (C : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hi : MeasureTheory.Integrable f)
    (hi' : MeasureTheory.Integrable (deriv f))
    (hi'' : MeasureTheory.Integrable (deriv (deriv f)))
    (h0 : (∫ y, ‖f y‖) ≤ C)
    (h2 : (∫ y, ‖deriv (deriv f) y‖) ≤ C) (x : ℝ) :
    (1 + x ^ 2) * ‖𝓕 f x‖ ≤ 2 * C := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf' : ContDiff ℝ 1 (deriv f) := by
    apply ContDiff.deriv'
    simpa only [one_add_one_eq_two] using hf
  have hb0 : ‖𝓕 f x‖ ≤ C :=
    (fourier_l1_bound f x).trans h0
  have hb2 : x ^ 2 * ‖𝓕 f x‖ ≤ C := by
    calc
      x ^ 2 * ‖𝓕 f x‖ = |x| * (|x| * ‖𝓕 f x‖) := by
        rw [← mul_assoc, ← sq, sq_abs]
      _ ≤ |x| * ‖𝓕 (deriv f) x‖ :=
        mul_le_mul_of_nonneg_left
          (fourier_deriv_norm_bound f hf1 hi hi' x) (abs_nonneg x)
      _ ≤ ‖𝓕 (deriv (deriv f)) x‖ :=
        fourier_deriv_norm_bound (deriv f) hf' hi' hi'' x
      _ ≤ ∫ y, ‖deriv (deriv f) y‖ :=
        fourier_l1_bound (deriv (deriv f)) x
      _ ≤ C := h2
  rw [add_mul, one_mul, two_mul]
  exact add_le_add hb0 hb2

private theorem inverse_fourier_at_neg (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ f x = 𝓕 f (-x) := by
  first
  | rfl
  | exact Real.fourierInv_eq_fourier_neg ..
  | simp [Real.fourierInv_eq, Real.fourier_eq]

open Real in
private theorem integrable_decay_weight :
    MeasureTheory.Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := by
  simpa only [one_div, sq, add_comm] using integrable_inv_one_add_sq

theorem fourier_decay_dominator (C : ℝ) (hc : 0 < C) :
    ∃ G : ℝ → ℝ, MeasureTheory.Integrable G ∧
    ∀ f : ℝ → ℂ, ContDiff ℝ 2 f →
      MeasureTheory.Integrable f → MeasureTheory.Integrable (deriv f) →
      MeasureTheory.Integrable (deriv (deriv f)) →
      (∫ x, ‖f x‖) ≤ C → (∫ x, ‖deriv (deriv f) x‖) ≤ C →
      ∀ x : ℝ, ‖𝓕⁻ f x‖ ≤ G x := by
  refine ⟨fun x => 2 * C / (1 + x ^ 2), ?_, ?_⟩
  · simpa only [div_eq_mul_inv] using
      integrable_decay_weight.const_mul (2 * C)
  · intro f hf hi hi' hi'' h0 h2 x
    have hb := fourier_weighted_bound C f hf hi hi' hi'' h0 h2 (-x)
    rw [neg_sq] at hb
    rw [inverse_fourier_at_neg, le_div_iff₀ (by positivity), mul_comm]
    exact hb

end TwistBand
