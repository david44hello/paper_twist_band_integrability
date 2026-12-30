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

private lemma one_period_pos : 0 < period := by
  unfold period
  exact mul_pos (by norm_num) Real.pi_pos

private lemma one_shift_norm (hf : Continuous f)
    (hp : Function.Periodic f period) (y : ℝ) :
    (∫ x in (0 : ℝ)..period, ‖f (x - y)‖) =
      ∫ x in (0 : ℝ)..period, ‖f x‖ := by
  let F : ℝ → ℝ := fun x => ‖f x‖
  have hc : Continuous F := hf.norm
  have hper (x : ℝ) : F (x + period) = F x := by
    simp only [F, hp x]
  have hs : (∫ x in period..period + (-y), F x) =
      ∫ x in (0 : ℝ)..(-y), F x := by
    have h : (∫ x in (0 : ℝ)..(-y), F (x + period)) =
        ∫ x in (0 : ℝ)..(-y), F x := by
      simp only [hper]
    rw [intervalIntegral.integral_comp_add_right, zero_add,
      add_comm (-y) period] at h
    exact h
  have hi (a b : ℝ) : IntervalIntegrable F volume a b :=
    hc.intervalIntegrable a b
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (-y)) (hi (-y) (period + (-y)))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (period + (-y)))
  rw [hs, add_comm] at h₂
  change (∫ x in (0 : ℝ)..period, F (x - y)) =
    ∫ x in (0 : ℝ)..period, F x
  simp only [sub_eq_add_neg, intervalIntegral.integral_comp_add_right, zero_add]
  exact add_left_cancel (h₁.trans h₂.symm)

private lemma one_prod_integrable (hf : Continuous f) (hg : Continuous g) :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ => g p.2 * f (p.1 - p.2))
      ((volume.restrict (Ioc (0 : ℝ) period)).prod
        (volume.restrict (Ioc (0 : ℝ) period))) := by
  have hc : Continuous (fun p : ℝ × ℝ => g p.2 * f (p.1 - p.2)) := by
    exact (hg.comp continuous_snd).mul
      (hf.comp (continuous_fst.sub continuous_snd))
  have hK : IsCompact (Icc (0 : ℝ) period ×ˢ Icc (0 : ℝ) period) :=
    isCompact_Icc.prod isCompact_Icc
  rw [Measure.prod_restrict]
  apply (hc.continuousOn.integrableOn_compact hK).mono_set
  intro p hp
  exact ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩

theorem conv_one (hf : Continuous f) (hp : Function.Periodic f period)
    (hg : Continuous g) (hm : (∫ y in (0:ℝ)..period, ‖g y‖) = period) :
    power 1 (conv g f) ≤ power 1 f := by
  have hpos := one_period_pos
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) period)
  let H : ℝ → ℝ → ℂ := fun x y => g y * f (x - y)
  have hi : MeasureTheory.Integrable (Function.uncurry H) (μ.prod μ) :=
    one_prod_integrable hf hg
  have hshift (y : ℝ) :
      (∫ x, ‖f (x - y)‖ ∂μ) = ∫ x, ‖f x‖ ∂μ := by
    simpa only [μ, intervalIntegral.integral_of_le hpos.le] using
      one_shift_norm hf hp y
  rw [intervalIntegral.integral_of_le hpos.le] at hm
  change (∫ y, ‖g y‖ ∂μ) = period at hm
  have hleft :
      MeasureTheory.Integrable (fun x => ∫ y, H x y ∂μ) μ := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  have hright :
      MeasureTheory.Integrable (fun x => ∫ y, ‖H x y‖ ∂μ) μ := by
    first
    | exact hi.norm.integral_prod_left
    | exact hi.norm.integral_prod_right
  have hmain :
      (∫ x, ‖(∫ y, H x y ∂μ)‖ ∂μ) ≤
        (∫ x, ‖f x‖ ∂μ) * period := by
    calc
      (∫ x, ‖(∫ y, H x y ∂μ)‖ ∂μ) ≤
          ∫ x, ∫ y, ‖H x y‖ ∂μ ∂μ := by
        apply integral_mono hleft.norm hright
        intro x
        exact norm_integral_le_integral_norm _
      _ = ∫ y, ∫ x, ‖H x y‖ ∂μ ∂μ := by
        exact integral_integral_swap (f := fun x y => ‖H x y‖) hi.norm
      _ = ∫ y, ‖g y‖ * (∫ x, ‖f x‖ ∂μ) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [H, norm_mul, integral_const_mul, hshift y]
      _ = (∫ x, ‖f x‖ ∂μ) * period := by
        rw [integral_mul_const, hm, mul_comm]
  unfold power
  simp only [pow_one]
  apply div_le_div_of_nonneg_right _ hpos.le
  simp only [conv, intervalIntegral.integral_of_le hpos.le, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  change (∫ x, ‖(∫ y, H x y ∂μ)‖ / period ∂μ) ≤ ∫ x, ‖f x‖ ∂μ
  simp only [div_eq_mul_inv, integral_mul_const]
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ hpos).2 hmain

end Poisson

end TwistBand
