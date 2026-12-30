-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Maximal
public import TauCeti.MeasureTheory.Integral.MaximalFunction

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Kernel
open scoped ENNReal

private theorem memLp_two_iff (f : ℝ → ℝ) :
    MemLp f 2 (volume : Measure ℝ) ↔
      AEStronglyMeasurable f (volume : Measure ℝ) ∧
      eLpNorm f 2 (volume : Measure ℝ) < ∞ := by
  constructor
  · intro hf
    exact ⟨hf.aestronglyMeasurable, hf.eLpNorm_lt_top⟩
  · rintro ⟨hmeas, hfin⟩
    have hp : (1 : ℝ≥0∞) < 2 := by norm_num
    first
    | exact hfin
    | simpa [MemLp, hp.le] using hfin
    | simpa [MemLp, inhmgELpNorm, hmeas, hp, hp.le, hp.not_ge,
        hp.not_gt] using hfin
    | norm_num [MemLp, inhmgELpNorm, eLpNorm, hmeas, hp, hp.le,
        hp.not_ge, hp.not_gt, min_def, max_def] at hfin ⊢
      exact hfin

private theorem maximalFunction_toReal_memLp
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume : Measure ℝ)) :
    MemLp (fun x => (TauCeti.maximalFunction volume g x).toReal)
      2 (volume : Measure ℝ) := by
  have hg' := (memLp_two_iff g).mp hg
  have hmeas : AEMeasurable (fun x => ‖g x‖ₑ) (volume : Measure ℝ) :=
    hg'.1.aemeasurable.enorm
  have hfin := TauCeti.eLpNorm_maximalFunction_lt_top
    (p := 2) (f := g) volume hmeas hg'.2.ne (by norm_num)
  have hm : AEStronglyMeasurable
      (fun x => (TauCeti.maximalFunction volume g x).toReal)
      (volume : Measure ℝ) :=
    (TauCeti.measurable_maximalFunction volume g).ennreal_toReal.aestronglyMeasurable
  refine (memLp_two_iff _).mpr ⟨hm, lt_of_le_of_lt ?_ hfin⟩
  have hle : ∀ x : ℝ,
      ‖(TauCeti.maximalFunction volume g x).toReal‖ₑ ≤
        ‖TauCeti.maximalFunction volume g x‖ₑ := by
    intro x
    generalize TauCeti.maximalFunction volume g x = a
    change ‖a.toReal‖ₑ ≤ a
    by_cases ha : a = ∞
    · rw [ha]
      exact le_top
    have hn : ‖a.toReal‖ₑ ≠ ∞ := by
      change (‖a.toReal‖₊ : ℝ≥0∞) ≠ ∞
      simp
    apply (ENNReal.toReal_le_toReal hn ha).mp
    change ‖a.toReal‖ ≤ a.toReal
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact eLpNorm_mono_enorm hm hle

private theorem ball_lintegral_le_maximalFunction
    (g : ℝ → ℝ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Metric.ball x r, ‖g t‖ₑ) ≤
      volume (Metric.ball x r) * TauCeti.maximalFunction volume g x := by
  have hv : volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo,
      show x + r - (x - r) = 2 * r by ring]
  have hv0 : volume (Metric.ball x r) ≠ 0 := by
    rw [hv]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hvtop : volume (Metric.ball x r) ≠ ∞ := by
    rw [hv]
    exact ENNReal.ofReal_ne_top
  have hav : (volume (Metric.ball x r))⁻¹ *
      (∫⁻ t in Metric.ball x r, ‖g t‖ₑ) ≤
        TauCeti.maximalFunction volume g x := by
    have h := TauCeti.setLAverage_le_maximalFunction volume g x hr
    first
    | simpa only [setLAverage_eq, div_eq_mul_inv, smul_eq_mul, mul_comm] using h
    | simpa only [laverage_eq, Measure.restrict_apply_univ,
        div_eq_mul_inv, smul_eq_mul, mul_comm] using h
  calc
    (∫⁻ t in Metric.ball x r, ‖g t‖ₑ) =
        volume (Metric.ball x r) *
          ((volume (Metric.ball x r))⁻¹ *
            (∫⁻ t in Metric.ball x r, ‖g t‖ₑ)) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hv0 hvtop, one_mul]
    _ ≤ volume (Metric.ball x r) * TauCeti.maximalFunction volume g x :=
      mul_le_mul_of_nonneg_left hav (by positivity)

private theorem abs_setIntegral_le_maximalFunction
    (g : ℝ → ℝ) {x r : ℝ} {s : Set ℝ}
    (hr : 0 < r)
    (hx : TauCeti.maximalFunction volume g x < ∞)
    (hs : s ⊆ Metric.ball x r) :
    |∫ t in s, g t| ≤
      (2 * r) * (TauCeti.maximalFunction volume g x).toReal := by
  have hv : volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo,
      show x + r - (x - r) = 2 * r by ring]
  have hvtop : volume (Metric.ball x r) ≠ ∞ := by
    rw [hv]
    exact ENNReal.ofReal_ne_top
  have hbound : ‖∫ t in s, g t‖ₑ ≤
      volume (Metric.ball x r) * TauCeti.maximalFunction volume g x := by
    calc
      ‖∫ t in s, g t‖ₑ ≤ ∫⁻ t in s, ‖g t‖ₑ := by
        apply enorm_integral_le_lintegral_enorm
      _ ≤ ∫⁻ t in Metric.ball x r, ‖g t‖ₑ :=
        lintegral_mono_set hs
      _ ≤ volume (Metric.ball x r) * TauCeti.maximalFunction volume g x :=
        ball_lintegral_le_maximalFunction g x hr
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hvtop hx.ne) hbound
  rw [ENNReal.toReal_mul, hv, ENNReal.toReal_ofReal (by positivity)] at h
  change ‖∫ t in s, g t‖ ≤
    (2 * r) * (TauCeti.maximalFunction volume g x).toReal at h
  rwa [Real.norm_eq_abs] at h

private theorem abs_intervalIntegral_le_maximalFunction
    (g : ℝ → ℝ) {x : ℝ}
    (hx : TauCeti.maximalFunction volume g x < ∞) (z : ℝ) :
    |∫ t in x..z, g t| ≤
      4 * (TauCeti.maximalFunction volume g x).toReal * |z - x| := by
  by_cases hzx : z = x
  · subst z
    simp
  have hd : 0 < |z - x| := abs_pos.mpr (sub_ne_zero.mpr hzx)
  have hr : 0 < 2 * |z - x| := by positivity
  calc
    |∫ t in x..z, g t| ≤
        (2 * (2 * |z - x|)) *
          (TauCeti.maximalFunction volume g x).toReal := by
      rcases le_total x z with h | h
      · rw [intervalIntegral.integral_of_le h]
        apply abs_setIntegral_le_maximalFunction g hr hx
        intro t ht
        obtain ⟨hxt, htz⟩ := ht
        rw [Metric.mem_ball, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hxt.le),
          abs_of_nonneg (sub_nonneg.mpr h)]
        linarith
      · rw [intervalIntegral.integral_of_ge h, abs_neg]
        apply abs_setIntegral_le_maximalFunction g hr hx
        intro t ht
        obtain ⟨hzt, htx⟩ := ht
        rw [Metric.mem_ball, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr htx),
          abs_of_nonpos (sub_nonpos.mpr h)]
        linarith
    _ = 4 * (TauCeti.maximalFunction volume g x).toReal * |z - x| := by
      ring

theorem maximal_average_control : AverageControl := by
  intro g hg
  refine ⟨fun x => 4 * (TauCeti.maximalFunction volume g x).toReal,
    (maximalFunction_toReal_memLp hg).const_mul (4 : ℝ), ?_⟩
  have hg' := (memLp_two_iff g).mp hg
  have hfin := TauCeti.ae_maximalFunction_lt_top_of_eLpNorm_ne_top
    (p := 2) volume g hg'.2.ne (by norm_num)
  filter_upwards [hfin] with x hx
  refine ⟨mul_nonneg (by norm_num) ENNReal.toReal_nonneg, ?_⟩
  exact fun z => abs_intervalIntegral_le_maximalFunction g hx z

end TwistBand
