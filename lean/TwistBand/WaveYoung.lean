-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff Row

private theorem young_period_pos : 0 < period := by
  unfold period
  positivity

private theorem young_shift {F : ℝ → ℝ} (hc : Continuous F)
    (hp : Function.Periodic F period) (d : ℝ) :
    (∫ x in Ioc (0 : ℝ) period, F (x + d)) =
      ∫ x in (0 : ℝ)..period, F x := by
  rw [← intervalIntegral.integral_of_le young_period_pos.le,
    intervalIntegral.integral_comp_add_right, zero_add, add_comm period d]
  have hshift : (∫ x in (0 : ℝ)..d, F x) =
      ∫ x in period..d + period, F x := by
    calc
      _ = ∫ x in (0 : ℝ)..d, F (x + period) := by
        simp only [show ∀ x, F (x + period) = F x from hp]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
  have hInt (a b : ℝ) : IntervalIntegrable F volume a b :=
    hc.intervalIntegrable a b
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 d) (hInt d (d + period))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 period) (hInt period (d + period))
  linarith only [h₁, h₂, hshift]

open MeasureTheory.Measure in
private theorem young_average {G F : ℝ → ℝ}
    (hG : MeasureTheory.Integrable G)
    (hG0 : ∀ a, 0 ≤ G a)
    (hc : Continuous F)
    (hp : Function.Periodic F period)
    (hF0 : ∀ x, 0 ≤ F x) (t : ℝ) :
    (∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) period)),
      MeasureTheory.Integrable (fun a : ℝ => G a * F (x + t * a))) ∧
    MeasureTheory.Integrable
      (fun x : ℝ => ∫ a : ℝ, G a * F (x + t * a))
      (volume.restrict (Ioc (0 : ℝ) period)) ∧
    (∫ x in Ioc (0 : ℝ) period, ∫ a : ℝ, G a * F (x + t * a)) =
      (∫ a : ℝ, G a) * ∫ x in (0 : ℝ)..period, F x := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) period)
  let U : ℝ × ℝ → ℝ := fun p => G p.1 * F (p.2 + t * p.1)
  have hnorm (a x : ℝ) : ‖U (a, x)‖ = U (a, x) := by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (hG0 a) (hF0 _)
  have hmeas : AEStronglyMeasurable U ((volume : Measure ℝ).prod μ) := by
    have hfst : AEStronglyMeasurable
        (fun p : ℝ × ℝ => G p.1) ((volume : Measure ℝ).prod μ) := by
      change AEStronglyMeasurable (G ∘ Prod.fst) _
      apply hG.aestronglyMeasurable.comp_quasiMeasurePreserving
      apply quasiMeasurePreserving_fst
    have hcont : Continuous (fun p : ℝ × ℝ => F (p.2 + t * p.1)) :=
      hc.comp (continuous_snd.add (continuous_const.mul continuous_fst))
    exact hfst.mul hcont.aestronglyMeasurable
  have hinner (a : ℝ) :
      (∫ x, U (a, x) ∂μ) = G a * ∫ x in (0 : ℝ)..period, F x := by
    change (∫ x in Ioc (0 : ℝ) period, G a * F (x + t * a)) = _
    rw [integral_const_mul, young_shift hc hp]
  have hprod : MeasureTheory.Integrable U ((volume : Measure ℝ).prod μ) := by
    refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
    · refine Eventually.of_forall fun a => ?_
      have hc' : Continuous (fun x : ℝ => G a * F (x + t * a)) :=
        continuous_const.mul (hc.comp (continuous_id.add continuous_const))
      exact (hc'.intervalIntegrable 0 period).1
    · simp only [hnorm, hinner]
      exact hG.mul_const _
  obtain ⟨hsec, hsum⟩ := (integrable_prod_iff' hmeas).1 hprod
  change MeasureTheory.Integrable (fun x => ∫ a : ℝ, ‖U (a, x)‖) μ at hsum
  simp only [hnorm] at hsum
  refine ⟨hsec, hsum, ?_⟩
  have hunc : MeasureTheory.Integrable
      (Function.uncurry (fun a x : ℝ => U (a, x)))
      ((volume : Measure ℝ).prod μ) := hprod
  calc
    _ = ∫ a : ℝ, ∫ x, U (a, x) ∂μ :=
      (integral_integral_swap hunc).symm
    _ = _ := by
      simp only [hinner, integral_mul_const]

private theorem young_square {G u : ℝ → ℝ}
    (hG : MeasureTheory.Integrable G)
    (hG0 : ∀ a, 0 ≤ G a)
    (hm : 0 < ∫ a : ℝ, G a)
    (hu : MeasureTheory.Integrable (fun a => G a * u a))
    (hu₂ : MeasureTheory.Integrable (fun a => G a * (u a) ^ 2)) :
    (∫ a : ℝ, G a * u a) ^ 2 ≤
      (∫ a : ℝ, G a) * ∫ a : ℝ, G a * (u a) ^ 2 := by
  let m := ∫ a : ℝ, G a
  let A := ∫ a : ℝ, G a * u a
  let B := ∫ a : ℝ, G a * (u a) ^ 2
  have hi :
      (∫ a : ℝ, (2 * A * m) * (G a * u a)) ≤
        ∫ a : ℝ, A ^ 2 * G a + m ^ 2 * (G a * (u a) ^ 2) := by
    refine integral_mono (hu.const_mul (2 * A * m))
      ((hG.const_mul (A ^ 2)).add (hu₂.const_mul (m ^ 2))) ?_
    intro a
    change 2 * A * m * (G a * u a) ≤
      A ^ 2 * G a + m ^ 2 * (G a * (u a) ^ 2)
    nlinarith only [mul_nonneg (hG0 a) (sq_nonneg (A - m * u a))]
  rw [integral_add (hG.const_mul (A ^ 2)) (hu₂.const_mul (m ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  change 2 * A * m * A ≤ A ^ 2 * m + m ^ 2 * B at hi
  change A ^ 2 ≤ m * B
  apply le_of_mul_le_mul_left _ hm
  change m * A ^ 2 ≤ m * (m * B)
  nlinarith only [hi]

private theorem young_point {K : ℝ → ℝ → ℂ}
    {G f u : ℝ → ℝ} {t : ℝ} {z : ℂ}
    (hk : ∀ a, ‖K (z.im / t) a‖ ≤ G a)
    (hu : ∀ a, |f (z.re + t * a)| ≤ u a)
    (hi : MeasureTheory.Integrable (fun a => G a * u a)) :
    ‖convolve K t f z‖ ≤ ∫ a : ℝ, G a * u a := by
  unfold convolve
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun a => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hk a) (hu a) (abs_nonneg _)
    ((norm_nonneg _).trans (hk a))

private theorem young_mono {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : ∀ x, 0 ≤ u x)
    (hv : MeasureTheory.Integrable v μ)
    (huv : ∀ᵐ x ∂μ, u x ≤ v x) :
    (∫ x, u x ∂μ) ≤ ∫ x, v x ∂μ := by
  by_cases hi : MeasureTheory.Integrable u μ
  · exact integral_mono_ae hi hv huv
  · rw [integral_undef hi]
    exact integral_nonneg_of_ae (huv.mono fun x hx => (hu x).trans hx)

set_option maxHeartbeats 800000 in
theorem convolve_bounds {χ K g} (h : KernelData χ K g) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → ∀ f : ℝ → ℝ, admissibleInput f →
    (∀ v, |v| ≤ s → rowPower 2 (convolve K (s/32) f) v ≤ C * Row.sq f) ∧
    (∀ v, |v| ≤ s → rowPower 1 (convolve K (s/32) f) v ≤ C * mass f) ∧
    (∀ R : ℝ, (∀ x, |f x| ≤ R) → ∀ z ∈ strip s, ‖convolve K (s/32) f z‖ ≤ C * R) := by
  obtain ⟨G, hG, hdom⟩ := h.rows
  have hk₀ := hdom 0 (by norm_num)
  have hG0 (a : ℝ) : 0 ≤ G a :=
    (norm_nonneg _).trans (hk₀ a)
  let M := ∫ a : ℝ, G a
  have hM : 0 < M := by
    have hm : (∫ a : ℝ, g a) ≤ M := by
      refine integral_mono h.moments.int0 hG fun a => ?_
      apply (le_abs_self (g a)).trans
      simpa only [h.axis, Complex.norm_real, Real.norm_eq_abs] using hk₀ a
    rw [h.moments.mass] at hm
    exact lt_of_lt_of_le zero_lt_one hm
  let C := max (max 1 M) (max (M / period) (M ^ 2 / period))
  have hC₀ : 1 ≤ C :=
    le_trans (le_max_left 1 M) (le_max_left _ _)
  have hCM : M ≤ C :=
    le_trans (le_max_right 1 M) (le_max_left _ _)
  have hC₁ : M / period ≤ C :=
    le_trans (le_max_left (M / period) (M ^ 2 / period)) (le_max_right _ _)
  have hC₂ : M ^ 2 / period ≤ C :=
    le_trans (le_max_right (M / period) (M ^ 2 / period)) (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC₀, ?_⟩
  intro s hs f hf
  have ht : 0 < s / 32 := by positivity
  have hK (z : ℂ) (hz : |z.im| ≤ s) :
      ∀ a, ‖K (z.im / (s / 32)) a‖ ≤ G a := by
    apply hdom
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    linarith only [hz]
  let F : ℝ → ℝ := fun x => |f x|
  have hFc : Continuous F := hf.1.abs
  have hFp : Function.Periodic F period := by
    intro x
    exact congrArg (fun y : ℝ => |y|) (hf.2 x)
  have hF0 (x : ℝ) : 0 ≤ F x := abs_nonneg _
  have hF₂p : Function.Periodic (fun x => (F x) ^ 2) period := by
    intro x
    exact congrArg (fun y : ℝ => y ^ 2) (hFp x)
  obtain ⟨hAsec, hAi, hAavg⟩ :=
    young_average hG hG0 hFc hFp hF0 (s / 32)
  obtain ⟨hBsec, hBi, hBavg⟩ :=
    young_average (F := fun x => (F x) ^ 2) hG hG0 (hFc.pow 2) hF₂p
      (fun x => sq_nonneg (F x)) (s / 32)
  let A : ℝ → ℝ := fun x => ∫ a : ℝ, G a * F (x + s / 32 * a)
  let B : ℝ → ℝ := fun x => ∫ a : ℝ, G a * (F (x + s / 32 * a)) ^ 2
  have hAeq : (∫ x in Ioc (0 : ℝ) period, A x) = M * mass f := by
    exact hAavg
  have hBeq : (∫ x in Ioc (0 : ℝ) period, B x) = M * Row.sq f := by
    change (∫ x in Ioc (0 : ℝ) period, B x) =
      M * (∫ x in (0 : ℝ)..period, |f x| ^ 2) at hBavg
    simpa only [Row.sq, sq_abs] using hBavg
  have hmass : 0 ≤ mass f := by
    unfold mass
    rw [intervalIntegral.integral_of_le young_period_pos.le]
    exact integral_nonneg fun x => abs_nonneg _
  have hsq : 0 ≤ Row.sq f := by
    unfold Row.sq
    rw [intervalIntegral.integral_of_le young_period_pos.le]
    exact integral_nonneg fun x => sq_nonneg _
  have hrow (v : ℝ) (hv : |v| ≤ s) (x : ℝ)
      (hi : MeasureTheory.Integrable
        (fun a : ℝ => G a * F (x + s / 32 * a))) :
      ‖convolve K (s / 32) f ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤ A x := by
    have hz : |((x : ℂ) + (v : ℂ) * Complex.I).im| ≤ s := by
      simpa using hv
    refine young_point (f := f) (u := fun a => F (x + s / 32 * a))
      (hK _ hz) ?_ hi
    intro a
    simp [F]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    unfold rowPower
    rw [intervalIntegral.integral_of_le young_period_pos.le]
    calc
      _ ≤ (∫ x in Ioc (0 : ℝ) period, M * B x) / period := by
        refine div_le_div_of_nonneg_right ?_ young_period_pos.le
        refine young_mono (fun x => sq_nonneg _) (hBi.const_mul M) ?_
        filter_upwards [hAsec, hBsec] with x hx hy
        have hsquare : (A x) ^ 2 ≤ M * B x :=
          young_square (u := fun a => F (x + s / 32 * a))
            hG hG0 hM hx hy
        exact (pow_le_pow_left₀ (norm_nonneg _) (hrow v hv x hx) 2).trans hsquare
      _ = (M ^ 2 / period) * Row.sq f := by
        rw [integral_const_mul, hBeq]
        ring
      _ ≤ C * Row.sq f := mul_le_mul_of_nonneg_right hC₂ hsq
  · intro v hv
    unfold rowPower
    rw [intervalIntegral.integral_of_le young_period_pos.le]
    calc
      _ ≤ (∫ x in Ioc (0 : ℝ) period, A x) / period := by
        refine div_le_div_of_nonneg_right ?_ young_period_pos.le
        refine young_mono (fun x => pow_nonneg (norm_nonneg _) _) hAi ?_
        filter_upwards [hAsec] with x hx
        rw [pow_one]
        exact hrow v hv x hx
      _ = (M / period) * mass f := by
        rw [hAeq]
        ring
      _ ≤ C * mass f := mul_le_mul_of_nonneg_right hC₁ hmass
  · intro R hR z hz
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
    calc
      _ ≤ ∫ a : ℝ, G a * R :=
        young_point (f := f) (u := fun _ => R) (hK z hz)
          (fun a => hR _) (hG.mul_const R)
      _ = M * R := by rw [integral_mul_const]
      _ ≤ C * R := mul_le_mul_of_nonneg_right hCM hR0

end TwistBand
