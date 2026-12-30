-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RowLoss

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open RowLoss Division

private lemma circle_period_pos : 0 < period := by
  unfold period
  positivity

private abbrev circleMeasure : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) period)

private lemma circle_integral (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..period, g x) = ∫ x, g x ∂circleMeasure :=
  intervalIntegral.integral_of_le circle_period_pos.le

private lemma circle_integral_const (c : ℝ) :
    (∫ _x, c ∂circleMeasure) = period * c := by
  rw [← circle_integral, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma circle_integrable {g : ℝ → ℝ} (hg : Continuous g) :
    MeasureTheory.Integrable g circleMeasure := by
  have hi : IntegrableOn g (Icc (0 : ℝ) period) volume :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  exact hi.mono_set Ioc_subset_Icc_self

private lemma circle_integral_mono {g k : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x)
    (hk : MeasureTheory.Integrable k circleMeasure)
    (h : ∀ x, g x ≤ k x) :
    (∫ x, g x ∂circleMeasure) ≤ ∫ x, k x ∂circleMeasure := by
  by_cases hi : MeasureTheory.Integrable g circleMeasure
  · exact MeasureTheory.integral_mono hi hk h
  · rw [MeasureTheory.integral_undef hi]
    exact MeasureTheory.integral_nonneg fun x => (hg x).trans (h x)

private lemma circle_jensen {p : ℕ} (hp : p = 1 ∨ p = 2)
    {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ t, 0 ≤ g t) :
    period * |(∫ t, g t ∂circleMeasure) / period| ^ p ≤
      ∫ t, g t ^ p ∂circleMeasure := by
  have hP := circle_period_pos
  have hn : 0 ≤ (∫ t, g t ∂circleMeasure) / period :=
    div_nonneg (MeasureTheory.integral_nonneg hg) hP.le
  rw [abs_of_nonneg hn]
  rcases hp with rfl | rfl
  · simp only [pow_one]
    exact le_of_eq ((mul_comm _ _).trans (div_mul_cancel₀ _ hP.ne'))
  · let m := (∫ t, g t ∂circleMeasure) / period
    have hm : (∫ t, g t ∂circleMeasure) = m * period :=
      (div_mul_cancel₀ _ hP.ne').symm
    have hi₁ : MeasureTheory.Integrable
        (fun t => 2 * m * g t) circleMeasure :=
      circle_integrable (continuous_const.mul hc)
    have hi₂ : MeasureTheory.Integrable
        (fun _ : ℝ => m ^ 2) circleMeasure :=
      circle_integrable continuous_const
    have hi₃ : MeasureTheory.Integrable
        (fun t => g t ^ 2) circleMeasure :=
      circle_integrable (by fun_prop)
    have h : (∫ t, 2 * m * g t - m ^ 2 ∂circleMeasure) ≤
        ∫ t, g t ^ 2 ∂circleMeasure := by
      refine MeasureTheory.integral_mono (hi₁.sub hi₂) hi₃ ?_
      intro t
      change 2 * m * g t - m ^ 2 ≤ g t ^ 2
      nlinarith only [sq_nonneg (g t - m)]
    rw [MeasureTheory.integral_sub hi₁ hi₂,
      MeasureTheory.integral_const_mul, circle_integral_const, hm] at h
    change period * m ^ 2 ≤ ∫ t, g t ^ 2 ∂circleMeasure
    linarith only [h]

private lemma circle_prod_integrable {H : ℝ × ℝ → ℝ}
    (hH : Continuous H) :
    MeasureTheory.Integrable H (circleMeasure.prod circleMeasure) := by
  have hi : IntegrableOn H
      (Icc (0 : ℝ) period ×ˢ Icc (0 : ℝ) period)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hj : IntegrableOn H
      (Ioc (0 : ℝ) period ×ˢ Ioc (0 : ℝ) period)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [IntegrableOn, circleMeasure, Measure.prod_restrict] using hj

private lemma circle_average_rows {p : ℕ} {C : ℝ}
    (hp : p = 1 ∨ p = 2)
    (F : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry F))
    (hn : ∀ x t, 0 ≤ F x t)
    (hb : ∀ t, (∫ x, F x t ^ p ∂circleMeasure) / period ≤ C) :
    (∫ x, |(∫ t, F x t ∂circleMeasure) / period| ^ p ∂circleMeasure) /
      period ≤ C := by
  let H : ℝ × ℝ → ℝ := fun z => F z.1 z.2 ^ p
  have hH : Continuous H := by
    exact (show Continuous (fun y : ℝ => y ^ p) by fun_prop).comp hc
  have hi := circle_prod_integrable hH
  have hi' : MeasureTheory.Integrable
      (fun x => ∫ t, F x t ^ p ∂circleMeasure) circleMeasure := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  have hswap :
      (∫ x, ∫ t, F x t ^ p ∂circleMeasure ∂circleMeasure) =
        ∫ t, ∫ x, F x t ^ p ∂circleMeasure ∂circleMeasure := by
    apply MeasureTheory.integral_integral_swap
    exact hi
  have h₁ :
      (∫ x, period * |(∫ t, F x t ∂circleMeasure) / period| ^ p
        ∂circleMeasure) ≤
      ∫ x, ∫ t, F x t ^ p ∂circleMeasure ∂circleMeasure := by
    refine circle_integral_mono
      (fun x => mul_nonneg circle_period_pos.le (pow_nonneg (abs_nonneg _) _))
      hi' ?_
    intro x
    have hx : Continuous (F x) :=
      hc.comp (show Continuous (fun t : ℝ => (x, t)) by fun_prop)
    exact circle_jensen hp hx (hn x)
  have h₂ :
      (∫ t, ∫ x, F x t ^ p ∂circleMeasure ∂circleMeasure) ≤
        ∫ _t, C * period ∂circleMeasure := by
    refine circle_integral_mono ?_ (circle_integrable continuous_const) ?_
    · intro t
      exact MeasureTheory.integral_nonneg fun x => pow_nonneg (hn x t) _
    · intro t
      exact (div_le_iff₀ circle_period_pos).mp (hb t)
  rw [MeasureTheory.integral_const_mul, hswap] at h₁
  rw [circle_integral_const] at h₂
  apply (div_le_iff₀ circle_period_pos).mpr
  exact le_of_mul_le_mul_left (h₁.trans h₂) circle_period_pos

private lemma circle_periodic_translate {g : ℝ → ℝ}
    (hc : Continuous g) (hp : Function.Periodic g period) (a : ℝ) :
    (∫ x in (0 : ℝ)..period, g (x + a)) =
      ∫ x in (0 : ℝ)..period, g x := by
  have hi : ∀ b c : ℝ, IntervalIntegrable g volume b c :=
    fun b c => hc.intervalIntegrable b c
  have he : (∫ x in period..period + a, g x) =
      ∫ x in (0 : ℝ)..a, g x := by
    have h : (∫ x in (0 : ℝ)..a, g (x + period)) =
        ∫ x in (0 : ℝ) + period..a + period, g x := by
      rw [intervalIntegral.integral_comp_add_right]
    rw [show (fun x : ℝ => g (x + period)) = g from funext hp,
      zero_add, add_comm a period] at h
    exact h.symm
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 a) (hi a (period + a))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (period + a))
  rw [he] at h₂
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  linarith only [h₁, h₂]

private lemma circle_norm_continuous {X : Type*} [TopologicalSpace X]
    {s : ℝ} {f : Fn} (ha : AnalyticOnNhd ℂ f (strip s) ∧ Function.Periodic f (period:ℂ))
    {z : X → ℂ} (hz : Continuous z) (hs : ∀ x, |(z x).im| ≤ s) :
    Continuous (fun x => ‖f (z x)‖) := by
  have hc : Continuous (f ∘ z) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (ha.1 (z x) (hs x)).continuousAt.comp (x := x) hz.continuousAt
  exact hc.norm

private lemma circle_shifted_row {f : Fn} {s v : ℝ}
    (ha : AnalyticOnNhd ℂ f (strip s) ∧ Function.Periodic f (period:ℂ)) (p : ℕ) (u : ℂ)
    (hv : |v + u.im| ≤ s) :
    (∫ x in (0 : ℝ)..period,
      ‖f ((x : ℂ) + (v : ℂ) * Complex.I + u)‖ ^ p) / period =
      rowPower p f (v + u.im) := by
  let w := v + u.im
  let g : ℝ → ℝ := fun x =>
    ‖f ((x : ℂ) + (w : ℂ) * Complex.I)‖ ^ p
  have hc : Continuous (fun x : ℝ =>
      ‖f ((x : ℂ) + (w : ℂ) * Complex.I)‖) := by
    refine circle_norm_continuous ha
      (z := fun x : ℝ => (x : ℂ) + (w : ℂ) * Complex.I)
      (by fun_prop) ?_
    intro x
    simpa [w, Complex.mul_im] using hv
  have hg : Continuous g :=
    (show Continuous (fun y : ℝ => y ^ p) by fun_prop).comp hc
  have hp : Function.Periodic g period := by
    intro x
    dsimp only [g]
    rw [Complex.ofReal_add, add_right_comm (x : ℂ) (period : ℂ),
      ha.2 _]
  have he :
      (fun x : ℝ => ‖f ((x : ℂ) + (v : ℂ) * Complex.I + u)‖ ^ p) =
        fun x : ℝ => g (x + u.re) := by
    funext x
    have hz : (x : ℂ) + (v : ℂ) * Complex.I + u =
        ((x + u.re : ℝ) : ℂ) + (w : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
    dsimp only [g]
    rw [hz]
  change _ = (∫ x in (0 : ℝ)..period, g x) / period
  rw [he, circle_periodic_translate hg hp]

theorem circle_rows_complex {f : Fn} {r d B : ℝ} {p : ℕ} (hp : p=1 ∨ p=2)
    (hd : 0 < d) (ha : AnalyticOnNhd ℂ f (strip (r+d)) ∧ Function.Periodic f (period:ℂ)) (hb : rowBound p f (r+d) B) :
    rowBound p (envelopeC f d) r B := by
  intro v hv
  let u : ℝ → ℂ := fun θ =>
    (d : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hu : Continuous u := by
    unfold u
    fun_prop
  have hun (θ : ℝ) : ‖u θ‖ = d := by
    simp [u, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hvu (θ : ℝ) : |v + (u θ).im| ≤ r + d := by
    refine (abs_add_le _ _).trans (add_le_add hv ?_)
    exact (Complex.abs_im_le_norm _).trans (hun θ).le
  let F : ℝ → ℝ → ℝ := fun x θ =>
    ‖f ((x : ℂ) + (v : ℂ) * Complex.I + u θ)‖
  have hc : Continuous (Function.uncurry F) := by
    refine circle_norm_continuous ha
      (z := fun z : ℝ × ℝ =>
        (z.1 : ℂ) + (v : ℂ) * Complex.I + u z.2)
      (by fun_prop) ?_
    intro z
    simpa [Complex.mul_im] using hvu z.2
  have hn : ∀ x θ, 0 ≤ F x θ :=
    fun _ _ => norm_nonneg _
  have hrow (θ : ℝ) :
      (∫ x, F x θ ^ p ∂circleMeasure) / period ≤ B ^ p := by
    rw [← circle_integral]
    exact (circle_shifted_row (v := v) ha p (u θ) (hvu θ)).le.trans
      (hb _ (hvu θ))
  have h := circle_average_rows hp F hc hn hrow
  simpa only [rowPower, envelopeC, envelope, Complex.norm_real,
    Real.norm_eq_abs, circle_integral, F, u] using h

theorem circle_rows {f : Fn} {r d B : ℝ} {p : ℕ} (hp : p=1 ∨ p=2)
    (hd : 0 < d) (ha : StripFunction (r+d) f) (hb : rowBound p f (r+d) B) :
    rowBound p (envelopeC f d) r B :=
  circle_rows_complex hp hd ⟨ha.1,ha.2.1⟩ hb

end TwistBand
