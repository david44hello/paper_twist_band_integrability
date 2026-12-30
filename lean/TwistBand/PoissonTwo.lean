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

private lemma two_period_pos : 0 < period := by
  unfold period
  positivity

private abbrev periodMeasure : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) period)

private lemma two_integrable {u : ℝ → ℝ} (hu : Continuous u) :
    MeasureTheory.Integrable u periodMeasure := by
  have hi : IntegrableOn u (Icc (0 : ℝ) period) :=
    hu.continuousOn.integrableOn_compact isCompact_Icc
  exact hi.mono_set Ioc_subset_Icc_self

private lemma two_integrable_prod {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    MeasureTheory.Integrable H (periodMeasure.prod periodMeasure) := by
  have hi : IntegrableOn H
      (Icc (0 : ℝ) period ×ˢ Icc (0 : ℝ) period)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold periodMeasure
  rw [Measure.prod_restrict]
  apply hi.mono_set
  intro p hp
  exact ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩

private lemma two_shift (u : ℝ → ℝ) (hu : Continuous u)
    (hp : Function.Periodic u period) (a : ℝ) :
    (∫ x in (0 : ℝ)..period, u (x + a)) =
      ∫ x in (0 : ℝ)..period, u x := by
  have hi (b c : ℝ) : IntervalIntegrable u volume b c :=
    hu.intervalIntegrable b c
  have ht : (∫ x in (0 : ℝ)..a, u (x + period)) =
      ∫ x in (0 : ℝ)..a, u x := by
    have hp' : ∀ x, u (x + period) = u x := hp
    simp only [hp']
  rw [intervalIntegral.integral_comp_add_right, zero_add,
    add_comm a period] at ht
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 a) (hi a (period + a))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (period + a))
  rw [ht] at h₂
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  exact add_left_cancel (h₁.trans (h₂.symm.trans (add_comm _ _)))

private lemma two_shift_sq (hf : Continuous f)
    (hp : Function.Periodic f period) (y : ℝ) :
    (∫ x, ‖f (x - y)‖ ^ 2 ∂periodMeasure) =
      ∫ x, ‖f x‖ ^ 2 ∂periodMeasure := by
  have hp' : Function.Periodic (fun x => ‖f x‖ ^ 2) period := by
    intro x
    simp only [hp x]
  simpa only [periodMeasure, sub_eq_add_neg,
    intervalIntegral.integral_of_le two_period_pos.le] using
    (two_shift (fun x => ‖f x‖ ^ 2) (by fun_prop) hp' (-y))

private lemma two_point (hf : Continuous f) (hg : Continuous g)
    (hm : (∫ y, ‖g y‖ ∂periodMeasure) = period) (x : ℝ) :
    period * ‖conv g f x‖ ^ 2 ≤
      ∫ y, ‖g y‖ * ‖f (x - y)‖ ^ 2 ∂periodMeasure := by
  let A := ‖conv g f x‖
  have hA : 0 ≤ A := norm_nonneg _
  have hn : A * period ≤
      ∫ y, ‖g y‖ * ‖f (x - y)‖ ∂periodMeasure := by
    dsimp only [A, conv]
    rw [intervalIntegral.integral_of_le two_period_pos.le,
      norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos two_period_pos, div_mul_cancel₀ _ two_period_pos.ne']
    simpa only [norm_mul] using
      (norm_integral_le_integral_norm (μ := periodMeasure)
        (fun y : ℝ => g y * f (x - y)))
  have hi₁ : MeasureTheory.Integrable
      (fun y => A ^ 2 * ‖g y‖) periodMeasure :=
    two_integrable (by fun_prop)
  have hi₂ : MeasureTheory.Integrable
      (fun y => ‖g y‖ * ‖f (x - y)‖ ^ 2) periodMeasure :=
    two_integrable (by fun_prop)
  have hu :
      (∫ y, 2 * A * (‖g y‖ * ‖f (x - y)‖) ∂periodMeasure) ≤
        ∫ y, A ^ 2 * ‖g y‖ + ‖g y‖ * ‖f (x - y)‖ ^ 2
          ∂periodMeasure := by
    apply integral_mono
    · exact two_integrable (by fun_prop)
    · exact hi₁.add hi₂
    · intro y
      change 2 * A * (‖g y‖ * ‖f (x - y)‖) ≤
        A ^ 2 * ‖g y‖ + ‖g y‖ * ‖f (x - y)‖ ^ 2
      nlinarith only [mul_nonneg (norm_nonneg (g y))
        (sq_nonneg (A - ‖f (x - y)‖))]
  rw [integral_const_mul, integral_add hi₁ hi₂,
    integral_const_mul, hm] at hu
  have hl := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ 2 * A by positivity)
  change period * A ^ 2 ≤ _
  linear_combination hl + hu

private lemma two_compare_swap (u : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry H))
    (hu : ∀ x, 0 ≤ u x)
    (hb : ∀ x, u x ≤ ∫ y, H x y ∂periodMeasure) :
    (∫ x, u x ∂periodMeasure) ≤
      ∫ y, ∫ x, H x y ∂periodMeasure ∂periodMeasure := by
  have hi := two_integrable_prod hc
  have hInt : MeasureTheory.Integrable
      (fun x => ∫ y, H x y ∂periodMeasure) periodMeasure := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  calc
    (∫ x, u x ∂periodMeasure) ≤
        ∫ x, ∫ y, H x y ∂periodMeasure ∂periodMeasure := by
      by_cases h : MeasureTheory.Integrable u periodMeasure
      · exact integral_mono h hInt hb
      · rw [integral_undef h]
        exact integral_nonneg (fun x => (hu x).trans (hb x))
    _ = ∫ y, ∫ x, H x y ∂periodMeasure ∂periodMeasure :=
      integral_integral_swap hi

theorem conv_two (hf : Continuous f) (hp : Function.Periodic f period)
    (hg : Continuous g) (hm : (∫ y in (0:ℝ)..period, ‖g y‖) = period) :
    power 2 (conv g f) ≤ power 2 f := by
  have hP := two_period_pos
  rw [intervalIntegral.integral_of_le hP.le] at hm
  have hm' : (∫ y, ‖g y‖ ∂periodMeasure) = period := hm
  unfold power
  simp only [intervalIntegral.integral_of_le hP.le]
  apply div_le_div_of_nonneg_right _ hP.le
  refine le_of_mul_le_mul_left ?_ hP
  change period * (∫ x, ‖conv g f x‖ ^ 2 ∂periodMeasure) ≤
    period * (∫ x, ‖f x‖ ^ 2 ∂periodMeasure)
  calc
    period * (∫ x, ‖conv g f x‖ ^ 2 ∂periodMeasure) =
        ∫ x, period * ‖conv g f x‖ ^ 2 ∂periodMeasure := by
      rw [integral_const_mul]
    _ ≤ ∫ y, ∫ x, ‖g y‖ * ‖f (x - y)‖ ^ 2
          ∂periodMeasure ∂periodMeasure := by
      refine two_compare_swap
        (fun x => period * ‖conv g f x‖ ^ 2)
        (fun x y => ‖g y‖ * ‖f (x - y)‖ ^ 2) ?_ ?_ ?_
      · change Continuous
          (fun p : ℝ × ℝ => ‖g p.2‖ * ‖f (p.1 - p.2)‖ ^ 2)
        fun_prop
      · intro x
        exact mul_nonneg hP.le (sq_nonneg _)
      · intro x
        exact two_point hf hg hm' x
    _ = ∫ y, ‖g y‖ * (∫ x, ‖f x‖ ^ 2 ∂periodMeasure)
          ∂periodMeasure := by
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_const_mul, two_shift_sq hf hp y]
    _ = period * (∫ x, ‖f x‖ ^ 2 ∂periodMeasure) := by
      rw [integral_mul_const, hm']

end Poisson

end TwistBand
