-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Energy
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace TwistBand
open Energy

private theorem quotient_tendsto_deriv {g : ℝ → ℝ} {x : ℝ}
    (hx : DifferentiableAt ℝ g x) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun n => quotient g (u n) x) atTop (𝓝 (deriv g x)) := by
  have hu' : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
    hu.mono_right (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from
      fun _ ht => ne_of_gt ht))
  simpa only [Function.comp_def, quotient, smul_eq_mul, div_eq_mul_inv,
    mul_comm] using
    (hasDerivAt_iff_tendsto_slope_zero.mp hx.hasDerivAt).comp hu'

private theorem continuous_quotient_sq {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ) : Continuous (fun x => (quotient g t x) ^ 2) := by
  simp only [quotient, div_eq_mul_inv]
  fun_prop

private theorem lintegral_quotient_sq_le {g : ℝ → ℝ} (hg : Continuous g)
    {t C : ℝ} (ht : (∫ x in (0 : ℝ)..period, (quotient g t x) ^ 2) ≤ C) :
    (∫⁻ x in Icc (0 : ℝ) period, ENNReal.ofReal ((quotient g t x) ^ 2)) ≤
      ENNReal.ofReal C := by
  have hp : (0 : ℝ) ≤ period := by
    unfold period
    positivity
  have hi : MeasureTheory.Integrable (fun x => (quotient g t x) ^ 2)
      (volume.restrict (Icc (0 : ℝ) period)) :=
    (continuous_quotient_sq hg t).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) period)]
      (fun x => (quotient g t x) ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  rw [intervalIntegral.integral_of_le hp, ← integral_Icc_eq_integral_Ioc] at ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_le_ofReal ht

theorem memLp_deriv_of_energy {g : ℝ → ℝ} (hg : Continuous g) (h : bounded g)
    (hac : AbsolutelyContinuousOnInterval g 0 period) :
    MemLp (deriv g) 2 (volume.restrict (Icc 0 period)) := by
  obtain ⟨C, _, hC⟩ := h
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) period)
  let F : ℕ → ℝ → ℝ≥0∞ :=
    fun n x => ENNReal.ofReal ((quotient g (u n) x) ^ 2)
  have hF : ∀ n, Measurable (F n) := by
    intro n
    exact (continuous_quotient_sq hg (u n)).measurable.ennreal_ofReal
  have hbound : ∀ᶠ n in atTop, (∫⁻ x, F n x ∂μ) ≤ ENNReal.ofReal C := by
    filter_upwards [hu.eventually hC] with n hn
    exact lintegral_quotient_sq_le hg hn
  have hpoint (x : ℝ) (hx : DifferentiableAt ℝ g x) :
      ENNReal.ofReal ((deriv g x) ^ 2) ≤ liminf (fun n => F n x) atTop := by
    have ht : Tendsto (fun n => F n x) atTop
        (𝓝 (ENNReal.ofReal ((deriv g x) ^ 2))) :=
      ENNReal.tendsto_ofReal ((quotient_tendsto_deriv hx hu).pow 2)
    exact ht.liminf_eq.ge
  have hae : ∀ᵐ x ∂μ,
      ENNReal.ofReal ((deriv g x) ^ 2) ≤ liminf (fun n => F n x) atTop := by
    first
    | have hp : (0 : ℝ) ≤ period := by
        unfold period
        positivity
      have hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
        simpa only [μ, uIcc_of_le hp, ae_restrict_iff' measurableSet_Icc] using
          hac.ae_differentiableAt
      exact hd.mono hpoint
    | refine Eventually.of_forall fun x => ?_
      by_cases hx : DifferentiableAt ℝ g x
      · exact hpoint x hx
      · simp [deriv_zero_of_not_differentiableAt hx]
  have hfin : (∫⁻ x, ENNReal.ofReal ((deriv g x) ^ 2) ∂μ) < ∞ := by
    calc
      (∫⁻ x, ENNReal.ofReal ((deriv g x) ^ 2) ∂μ)
          ≤ ∫⁻ x, liminf (fun n => F n x) atTop ∂μ :=
            lintegral_mono_ae hae
      _ ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) atTop := by
        apply MeasureTheory.lintegral_liminf_le
        exact hF
      _ ≤ ENNReal.ofReal C := by
        apply liminf_le_of_le
        · exact ⟨0, Eventually.of_forall fun _ => bot_le⟩
        · intro b hb
          obtain ⟨n, hn, hnc⟩ := (hb.and hbound).exists
          exact hn.trans hnc
      _ < ∞ := ENNReal.ofReal_lt_top
  have hd : Measurable (deriv g) := measurable_deriv g
  have hd2 : Measurable (fun x => (deriv g x) ^ 2) := by
    fun_prop
  have hn : 0 ≤ᵐ[μ] (fun x => (deriv g x) ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  change MemLp (deriv g) 2 μ
  rw [memLp_two_iff_integrable_sq hd.aestronglyMeasurable]
  exact ⟨hd2.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2 hfin⟩

end TwistBand
