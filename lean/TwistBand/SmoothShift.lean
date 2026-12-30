-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Kernel

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Kernel

private theorem weighted_shift_bound (K : ℝ → ℝ) {u : ℝ → ℝ} {L : ℝ}
    (hl : boundedSpeed u L) (y s a : ℝ) :
    ‖K a * (u (y + s*a) - u y)‖ ≤ L * |s| * |K a * a| := by
  have h := hl.2 (y + s*a) y
  rw [add_sub_cancel_left, abs_mul] at h
  rw [Real.norm_eq_abs, abs_mul, abs_mul (K a) a]
  calc
    _ ≤ |K a| * (L * (|s| * |a|)) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

private theorem shift_quotient_limit {u : ℝ → ℝ} {y : ℝ}
    (hd : DifferentiableAt ℝ u y) (a : ℝ) :
    Tendsto (fun s : ℝ => (u (y + s*a) - u y) / s)
      (𝓝[>] 0) (𝓝 (deriv u y * a)) := by
  have hlin : HasDerivAt (fun s : ℝ => y + s*a) a 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add y)
  have hu : HasDerivAt u (deriv u y) (y + 0*a) := by
    simpa only [zero_mul, add_zero] using hd.hasDerivAt
  have hv : HasDerivAt (fun s : ℝ => u (y + s*a)) (deriv u y * a) 0 :=
    hu.comp 0 hlin
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := by
    apply nhdsWithin_mono
    intro s hs
    exact ne_of_gt (show 0 < s from hs)
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hv).mono_left hfilter
  have hdiv (x t : ℝ) : x / t = t⁻¹ * x := by
    rw [div_eq_mul_inv, mul_comm]
  simpa only [zero_add, zero_mul, mul_zero, add_zero, smul_eq_mul, hdiv] using ht

theorem smooth_shift {K u : ℝ → ℝ} {L : ℝ} (hK : Moments K)
    (hc : Continuous u) (hl : boundedSpeed u L) (y : ℝ) (hd : DifferentiableAt ℝ u y) :
    (∀ s : ℝ, MeasureTheory.Integrable (fun a => K a * u (y+s*a))) ∧
    (∀ s : ℝ, |smooth K u s y - u y| ≤ L * |s| * mass1 K) ∧
    Tendsto (fun s => (smooth K u s y - u y) / s) (𝓝[>] 0) (𝓝 0)
      := by
  have hb (s a : ℝ) :
      ‖K a * (u (y+s*a) - u y)‖ ≤ L * |s| * |K a * a| :=
    weighted_shift_bound K hl y s a
  have hdiff (s : ℝ) :
      MeasureTheory.Integrable (fun a => K a * (u (y+s*a) - u y)) := by
    refine (hK.int1.abs.const_mul (L * |s|)).mono' ?_ ?_
    · have hk := hK.cont
      apply Continuous.aestronglyMeasurable
      fun_prop
    · exact Eventually.of_forall (hb s)
  have hi (s : ℝ) :
      MeasureTheory.Integrable (fun a => K a * u (y+s*a)) := by
    have hsum : MeasureTheory.Integrable
        (fun a => K a * (u (y+s*a) - u y) + K a * u y) :=
      (hdiff s).add (hK.int0.mul_const (u y))
    simpa only [mul_sub, sub_add_cancel] using hsum
  have heq (s : ℝ) :
      smooth K u s y - u y = ∫ a, K a * (u (y+s*a) - u y) := by
    unfold smooth
    simp_rw [mul_sub]
    rw [integral_sub (hi s) (hK.int0.mul_const (u y)),
      integral_mul_const, hK.mass, one_mul]
  refine ⟨hi, ?_, ?_⟩
  · intro s
    rw [heq s, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ a, L * |s| * |K a * a| :=
        norm_integral_le_of_norm_le (hK.int1.abs.const_mul (L * |s|))
          (Eventually.of_forall (hb s))
      _ = _ := by rw [integral_const_mul, mass1]
  · let F : ℝ → ℝ → ℝ :=
      fun s a => K a * (u (y+s*a) - u y) / s
    have hlim :
        Tendsto (fun s => ∫ a, F s a) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ a, K a * a * deriv u y)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun a => L * |K a * a|) ?_ ?_ (hK.int1.abs.const_mul L) ?_
      · exact Eventually.of_forall fun s =>
          ((hdiff s).div_const s).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : 0 < s := hs
        refine Eventually.of_forall fun a => ?_
        dsimp only [F]
        rw [norm_div, Real.norm_eq_abs s, abs_of_pos hs', div_le_iff₀ hs']
        calc
          _ ≤ L * |s| * |K a * a| := hb s a
          _ = L * |K a * a| * s := by
            rw [abs_of_pos hs']
            ring
      · refine Eventually.of_forall fun a => ?_
        change Tendsto (fun s : ℝ => K a * (u (y+s*a) - u y) / s)
          (𝓝[>] 0) (𝓝 (K a * a * deriv u y))
        rw [mul_assoc (K a) a (deriv u y), mul_comm a (deriv u y)]
        simpa only [mul_div_assoc] using
          (shift_quotient_limit hd a).const_mul (K a)
    have hzero : (∫ a, K a * a * deriv u y) = 0 := by
      rw [integral_mul_const, hK.first, zero_mul]
    rw [hzero] at hlim
    simpa only [F, div_eq_mul_inv, integral_mul_const, ← heq] using hlim

end TwistBand
