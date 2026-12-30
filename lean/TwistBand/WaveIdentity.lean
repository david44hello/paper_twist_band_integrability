-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff

private lemma admissible_norm_bound {f : ℝ → ℝ} (hf : admissibleInput f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  have hp : 0 < period := by
    unfold period
    positivity
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) period)).exists_bound_of_continuousOn
      hf.1.continuousOn
  refine ⟨C, fun x => ?_⟩
  have heq := hf.2.zsmul (-⌊x / period⌋) x
  rw [neg_smul, zsmul_eq_mul, ← sub_eq_add_neg] at heq
  rw [← heq]
  apply hC
  have hlo := (le_div_iff₀ hp).mp (Int.floor_le (x / period))
  have hhi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / period))
  rw [add_mul, one_mul] at hhi
  exact ⟨sub_nonneg.mpr hlo, by linarith⟩

private lemma convolve_integrable {χ K g} (h : KernelData χ K g)
    {f : ℝ → ℝ} (hf : admissibleInput f) (s x w : ℝ) :
    MeasureTheory.Integrable
      (fun a : ℝ => K w a * Complex.ofReal (f (x + s * a))) := by
  obtain ⟨C, hC⟩ := admissible_norm_bound hf
  have ha : Continuous (fun a : ℝ => x + s * a) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hc : Continuous (fun a : ℝ => Complex.ofReal (f (x + s * a))) :=
    Complex.continuous_ofReal.comp (hf.1.comp ha)
  refine ((h.integrable w).norm.mul_const C).mono'
    ((h.integrable w).aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with a
  change ‖K w a * Complex.ofReal (f (x + s * a))‖ ≤ ‖K w a‖ * C
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hC (x + s * a)) (norm_nonneg _)

theorem convolve_linear {χ K g} (h : KernelData χ K g) (s : ℝ)
    {f g₁ : ℝ → ℝ} (hf : admissibleInput f) (hg : admissibleInput g₁) :
    (convolve K s (fun y => f y + g₁ y) = fun y => convolve K s f y + convolve K s g₁ y) ∧
    (∀ α : ℝ, convolve K s (bwd f α) = backward (convolve K s f) α) := by
  constructor
  · funext z
    simp only [convolve, Complex.ofReal_add, mul_add]
    exact integral_add (convolve_integrable h hf s z.re (z.im / s))
      (convolve_integrable h hg s z.re (z.im / s))
  · intro α
    funext z
    have hshift (a : ℝ) : z.re + s * a - α = z.re - α + s * a := by
      ring
    simp only [convolve, bwd, backward, Complex.ofReal_sub, mul_sub,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, hshift]
    exact integral_sub (convolve_integrable h hf s z.re (z.im / s))
      (convolve_integrable h hf s (z.re - α) (z.im / s))

theorem convolution_axis {χ K g} (h : KernelData χ K g) (s : ℝ)
    {f : ℝ → ℝ} (hf : admissibleInput f) (x : ℝ) :
    convolve K s f x = Complex.ofReal (Kernel.smooth g f s x) := by
  simp only [convolve, Kernel.smooth, Complex.ofReal_im, Complex.ofReal_re,
    zero_div, h.axis, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal]

end TwistBand
