-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Symbol

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral
open scoped FourierTransform

private theorem symbolAt_smooth {χ : ℝ → ℝ} (h : Symbol χ) (w : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (symbolAt χ w) := by
  have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ => -period * ξ) :=
    contDiff_const.mul contDiff_id
  have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ => w * period * ξ) :=
    contDiff_const.mul contDiff_id
  exact Complex.ofRealCLM.contDiff.comp
    ((h.smooth.comp h₁).mul (Real.contDiff_exp.comp h₂))

private theorem symbolAt_compact {χ : ℝ → ℝ} (h : Symbol χ) (w : ℝ) :
    HasCompactSupport (symbolAt χ w) := by
  have hp : 0 < period := by
    unfold period
    positivity
  have hs : Function.support (symbolAt χ w) ⊆
      Icc (-(1 / period)) (1 / period) := by
    intro x hx
    have hx' : |x| ≤ 1 / period := by
      by_contra! hlt
      have ha : 1 < |-period * x| := by
        rw [abs_mul, abs_neg, abs_of_pos hp, mul_comm]
        exact (div_lt_iff₀ hp).mp hlt
      apply hx
      unfold symbolAt
      rw [h.support _ ha, zero_mul, Complex.ofReal_zero]
    exact abs_le.mp hx'
  change IsCompact (closure (Function.support (symbolAt χ w)))
  exact isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal hs isClosed_Icc)

private theorem symbolAt_schwartz {χ : ℝ → ℝ} (h : Symbol χ) (w : ℝ) :
    ∃ f : SchwartzMap ℝ ℂ, (f : ℝ → ℂ) = symbolAt χ w := by
  have hs := symbolAt_smooth h w
  have hc := symbolAt_compact h w
  exact ⟨hc.toSchwartzMap hs, rfl⟩

private theorem wave_integral_fourier (f : ℝ → ℂ) (t : ℝ) :
    (∫ a : ℝ, f a * wave t a) = 𝓕 f (-t / period) := by
  rw [Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with a
  simp only [wave, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    Real.inner_apply, period]
  rw [mul_comm (f a)]
  apply congrArg (fun z : ℂ => z * f a)
  apply congrArg Complex.exp
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  field_simp <;> ring

private theorem symbolAt_frequency (χ : ℝ → ℝ) (w t : ℝ) :
    symbolAt χ w (-t / period) =
      Complex.ofReal (χ t * Real.exp (-w*t)) := by
  have hp : 0 < period := by
    unfold period
    positivity
  have h₁ : -period * (-t / period) = t := by
    field_simp <;> ring
  have h₂ : w * period * (-t / period) = -w * t := by
    field_simp <;> ring
  unfold symbolAt
  rw [h₁, h₂]

theorem kernel_transform {χ : ℝ → ℝ} (h : Symbol χ) (w : ℝ) :
    Continuous (rowKernel χ w) ∧ (∀ j : ℕ, MeasureTheory.Integrable
      (fun a : ℝ => ‖rowKernel χ w a‖ * |a|^j)) ∧
    ∀ t : ℝ, (∫ a : ℝ, rowKernel χ w a * wave t a) =
      Complex.ofReal (χ t * Real.exp (-w*t)) := by
  obtain ⟨f, hf⟩ := symbolAt_schwartz h w
  let g : SchwartzMap ℝ ℂ := 𝓕⁻ f
  have hg : rowKernel χ w = (g : ℝ → ℂ) := by
    unfold rowKernel
    rw [← hf]
    simp only [g, SchwartzMap.fourierInv_coe]
  have hinv : 𝓕 g = f := by
    simp [g]
  have hF : 𝓕 (g : ℝ → ℂ) = symbolAt χ w := by
    have he := congrArg (fun u : SchwartzMap ℝ ℂ => (u : ℝ → ℂ)) hinv
    exact (SchwartzMap.fourier_coe g).symm.trans (he.trans hf)
  rw [hg]
  refine ⟨g.continuous, ?_, ?_⟩
  · intro j
    have hi : MeasureTheory.Integrable
        (fun a : ℝ => ‖a‖ ^ j * ‖g a‖) := by
      apply SchwartzMap.integrable_pow_mul
    simpa only [Real.norm_eq_abs, mul_comm] using hi
  · intro t
    rw [wave_integral_fourier, hF]
    exact symbolAt_frequency χ w t

end TwistBand
