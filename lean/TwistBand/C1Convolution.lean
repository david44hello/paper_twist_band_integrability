-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import TwistBand.Symbol

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff Kernel Row

private theorem lift_deriv_admissible (u : ℝ → ℝ)
    (hu : ContDiff ℝ 1 u) (hl : Lift u) :
    admissibleInput (deriv u) := by
  have du : Differentiable ℝ u := hu.differentiable one_ne_zero
  refine ⟨hu.continuous_deriv le_rfl, ?_⟩
  intro x
  have he : (fun y : ℝ => u (y + period)) =
      (fun y : ℝ => u y + period) := funext hl
  have hx : HasDerivAt (fun y : ℝ => u (y + period))
      (deriv u (x + period)) x := by
    simpa only [Function.comp_def, mul_one] using
      (du (x + period)).hasDerivAt.comp x
        ((hasDerivAt_id' x).add_const period)
  rw [he] at hx
  exact hx.unique ((du x).hasDerivAt.add_const period)

private theorem convolution_analytic {χ K} (law : FourierLaw χ K)
    (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) (hf : admissibleInput f) :
    AnalyticOnNhd ℂ (convolve K s f) univ := by
  rw [law s hs f hf]
  have hp : Differentiable ℂ (filterPoly χ s f) := by
    unfold filterPoly wave
    fun_prop
  exact hp.differentiableOn.analyticOnNhd isOpen_univ

private theorem analytic_eq_of_real_axis {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ)
    (hG : AnalyticOnNhd ℂ G univ)
    (haxis : ∀ x : ℝ, F x = G x) :
    F = G := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt Complex.ofReal (0 : ℝ) :=
        Complex.continuous_ofReal.continuousAt
      rw [← Complex.ofReal_zero]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 0
      exact Complex.ofReal_ne_zero.mpr hx
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = G z := by
    intro hne
    obtain ⟨x, hx⟩ := (ht.eventually hne).exists
    exact hx (haxis x)
  have he := hF.eqOn_of_preconnected_of_frequently_eq hG
    isPreconnected_univ (mem_univ (0 : ℂ)) hfreq
  exact funext fun z => he (mem_univ z)

theorem complex_derivative_convolution {χ K g} (h : KernelData χ K g)
    (law : FourierLaw χ K)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hl : Lift u)
    (s : ℝ) (hs : 0 < s) (V : ℂ → ℂ) (ha : AnalyticOnNhd ℂ V univ)
    (hv : ∀ y : ℝ, V y = Complex.ofReal (smooth g u s y))
    (hd : ∀ y : ℝ, HasDerivAt (smooth g u s) (∫ a, g a * deriv u (y+s*a)) y) :
    deriv V = convolve K s (deriv u) := by
  have hdu := lift_deriv_admissible u hu hl
  have hleft : AnalyticOnNhd ℂ (deriv V) univ :=
    fun z hz => (ha z hz).deriv
  have hright := convolution_analytic law s hs (deriv u) hdu
  apply analytic_eq_of_real_axis hleft hright
  intro y
  have hV : HasDerivAt (fun t : ℝ => V (t : ℂ))
      (deriv V (y : ℂ)) y :=
    (ha (y : ℂ) (mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal
  have hreal : HasDerivAt (fun t : ℝ => Complex.ofReal (smooth g u s t))
      (Complex.ofReal (∫ a, g a * deriv u (y+s*a))) y :=
    (hd y).ofReal_comp
  have he : (fun t : ℝ => V (t : ℂ)) =
      (fun t : ℝ => Complex.ofReal (smooth g u s t)) := funext hv
  rw [he] at hV
  rw [hV.unique hreal]
  simp only [convolve, Complex.ofReal_im, zero_div, Complex.ofReal_re,
    h.axis, ← Complex.ofReal_mul]
  exact (@integral_ofReal ℝ _ volume ℂ _
    (fun a : ℝ => g a * deriv u (y + s*a))).symm

end TwistBand
