-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff

private lemma fourier_period_pos : 0 < period := by
  unfold period
  positivity

private lemma fourier_input_bound {f : ℝ → ℝ} (hf : admissibleInput f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖Complex.ofReal (f x)‖ ≤ C := by
  have hc : Continuous (fun x : ℝ => Complex.ofReal (f x)) :=
    Complex.continuous_ofReal.comp hf.1
  have hcompact : IsCompact (Icc (0 : ℝ) period) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  let m : ℤ := ⌊x / period⌋
  have hm : (m : ℝ) * period ≤ x :=
    (le_div_iff₀ fourier_period_pos).mp (Int.floor_le (x / period))
  have hm' : x < ((m : ℝ) + 1) * period :=
    (div_lt_iff₀ fourier_period_pos).mp (Int.lt_floor_add_one (x / period))
  have hx : x - (m : ℝ) * period ∈ Icc (0 : ℝ) period := by
    constructor
    · exact sub_nonneg.mpr hm
    · linarith
  have he := (hf.2.zsmul m) (x - (m : ℝ) * period)
  rw [zsmul_eq_mul, sub_add_cancel] at he
  rw [he]
  exact hC _ hx

private lemma fourier_wave_norm (t x : ℝ) :
    ‖wave t x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma fourier_wave_periodic (n : ℤ) :
    Function.Periodic (fun x : ℝ => wave (-(n : ℝ)) x) period := by
  have he : Complex.exp
      (Complex.I * Complex.ofReal (-(n : ℝ)) * (period : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨-n, ?_⟩
    unfold period
    push_cast
    ring
  intro x
  dsimp only [wave]
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, he, mul_one]

private lemma fourier_period_integral {F : ℝ → ℂ}
    (hc : Continuous F) (hp : Function.Periodic F period) (b : ℝ) :
    (∫ x in (0 : ℝ)..period, F (x + b)) =
      ∫ x in (0 : ℝ)..period, F x := by
  have hi (u w : ℝ) : IntervalIntegrable F volume u w :=
    hc.intervalIntegrable u w
  have he : (∫ x in (0 : ℝ)..b, F (x + period)) =
      ∫ x in (0 : ℝ)..b, F x := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hp x
  rw [intervalIntegral.integral_comp_add_right, zero_add] at he
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm period b]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 b) (hi b (b + period))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (b + period))
  rw [he, add_comm (∫ x in (0 : ℝ)..period, F x)] at h₂
  exact add_left_cancel (h₁.trans h₂.symm)

private lemma fourier_shift {f : ℝ → ℝ} (hf : admissibleInput f)
    (s : ℝ) (n : ℤ) (a : ℝ) :
    (∫ x in (0 : ℝ)..period,
      Complex.ofReal (f (x + s*a)) * wave (-(n : ℝ)) x) =
    wave (s*n) a *
      (∫ x in (0 : ℝ)..period,
        Complex.ofReal (f x) * wave (-(n : ℝ)) x) := by
  let F : ℝ → ℂ := fun x =>
    Complex.ofReal (f x) * wave (-(n : ℝ)) x
  have hfc : Continuous f := hf.1
  have hc : Continuous F := by
    dsimp only [F, wave]
    fun_prop
  have hp : Function.Periodic F period := by
    intro x
    dsimp only [F]
    rw [hf.2 x]
    exact congrArg (fun z : ℂ => Complex.ofReal (f x) * z)
      (fourier_wave_periodic n x)
  have hw (x : ℝ) :
      wave (-(n : ℝ)) x =
        wave (s*n) a * wave (-(n : ℝ)) (↑(x + s*a)) := by
    unfold wave
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  calc
    _ = ∫ x in (0 : ℝ)..period, wave (s*n) a * F (x + s*a) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [F]
      rw [hw x, mul_left_comm]
    _ = wave (s*n) a * (∫ x in (0 : ℝ)..period, F x) := by
      rw [intervalIntegral.integral_const_mul, fourier_period_integral hc hp]

private lemma fourier_product_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k : ℝ → ℂ} (hk : MeasureTheory.Integrable k) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => k p.2) (μ.prod volume) := by
  first
  | exact hk.comp_snd
  | simpa only [one_mul] using
      (integrable_const (μ := μ) (1 : ℂ)).mul_prod hk
  | have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => k p.2)
        (μ.prod volume) :=
      hk.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    apply (integrable_prod_iff hm).mpr
    constructor
    · exact ae_of_all _ (fun _ => hk)
    · exact integrable_const _

private lemma fourier_swap {f : ℝ → ℝ} (hf : admissibleInput f)
    {k : ℝ → ℂ} (hk : MeasureTheory.Integrable k) (s t : ℝ) :
    (∫ x in (0 : ℝ)..period,
      (∫ a : ℝ, k a * Complex.ofReal (f (x + s*a))) * wave t x) =
    ∫ a : ℝ, k a * (∫ x in (0 : ℝ)..period,
      Complex.ofReal (f (x + s*a)) * wave t x) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) period)
  haveI : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  obtain ⟨C, hC⟩ := fourier_input_bound hf
  have hK : MeasureTheory.Integrable (fun p : ℝ × ℝ => k p.2)
      (μ.prod volume) :=
    fourier_product_integrable hk
  have hfc : Continuous f := hf.1
  have hm : Continuous (fun p : ℝ × ℝ =>
      Complex.ofReal (f (p.1 + s*p.2)) * wave t p.1) := by
    unfold wave
    fun_prop
  have hi : MeasureTheory.Integrable
      (Function.uncurry (fun x a : ℝ =>
        k a * (Complex.ofReal (f (x + s*a)) * wave t x)))
      (μ.prod volume) := by
    refine (hK.norm.mul_const C).mono' ?_ ?_
    · exact hK.aestronglyMeasurable.mul hm.aestronglyMeasurable
    · refine ae_of_all _ (fun p => ?_)
      change ‖k p.2 * (Complex.ofReal (f (p.1 + s*p.2)) * wave t p.1)‖ ≤
        ‖k p.2‖ * C
      rw [norm_mul, norm_mul, fourier_wave_norm, mul_one]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  simpa only [μ, intervalIntegral.integral_of_le fourier_period_pos.le,
    ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul,
    mul_assoc] using (MeasureTheory.integral_integral_swap hi)

theorem coeff_convolve {χ K g} (h : KernelData χ K g) {s : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ} (hf : admissibleInput f) (v : ℝ) (n : ℤ) :
    coefficient (fun x => convolve K s f (x + (v : ℂ)*Complex.I)) n =
      coefficient (fun x => Complex.ofReal (f x)) n *
        χ (s*n) * Real.exp (-v*n) := by
  have hrow (x : ℝ) :
      convolve K s f (x + (v : ℂ)*Complex.I) =
        ∫ a : ℝ, K (v/s) a * Complex.ofReal (f (x + s*a)) := by
    simp [convolve, Complex.mul_re, Complex.mul_im]
  have ht := h.transform (v/s) (s*n)
  have he : -(v/s) * (s * (n : ℝ)) = -v * n := by
    rw [neg_mul, ← mul_assoc, div_mul_cancel₀ _ hs.ne', neg_mul]
  rw [he] at ht
  unfold coefficient
  simp_rw [hrow]
  rw [fourier_swap hf (h.integrable (v/s)) s (-(n : ℝ))]
  simp_rw [fourier_shift hf s n, ← mul_assoc]
  rw [MeasureTheory.integral_mul_const, ht, Complex.ofReal_mul]
  ring

end TwistBand
