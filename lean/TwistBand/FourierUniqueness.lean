-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral

private lemma period_pos_fourier : 0 < period := by
  unfold period
  exact mul_pos (by norm_num) Real.pi_pos

private lemma integral_sub_wave_eq_zero (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ n : ℤ, coefficient f n = coefficient g n) (n : ℤ) :
    (∫ x in (0 : ℝ)..period,
      (f x - g x) * wave (-(n : ℝ)) x) = 0 := by
  have hp : (period : ℂ) ≠ 0 := by
    exact_mod_cast period_pos_fourier.ne'
  have hw : Continuous (fun x : ℝ => wave (-(n : ℝ)) x) := by
    unfold wave
    fun_prop
  have hfi : IntervalIntegrable
      (fun x : ℝ => f x * wave (-(n : ℝ)) x) volume 0 period :=
    (hf.mul hw).intervalIntegrable _ _
  have hgi : IntervalIntegrable
      (fun x : ℝ => g x * wave (-(n : ℝ)) x) volume 0 period :=
    (hg.mul hw).intervalIntegrable _ _
  have h := congrArg (fun z : ℂ => z * (period : ℂ)) (he n)
  simp only [coefficient, div_mul_cancel₀ _ hp] at h
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub hfi hgi, h, sub_self]

private lemma fourierCoeffOn_eq_zero_of_wave (u : ℝ → ℂ)
    (hz : ∀ n : ℤ, (∫ x in (0 : ℝ)..period,
      u x * wave (-(n : ℝ)) x) = 0) (n : ℤ) :
    AddCircle.fourierCoeffOn period_pos_fourier u n = 0 := by
  letI : Fact (0 < period - 0) := ⟨sub_pos.mpr period_pos_fourier⟩
  have hw (x : ℝ) :
      AddCircle.fourier (-n) (x : AddCircle (period - 0)) • u x =
        u x * wave (-(n : ℝ)) x := by
    rw [smul_eq_mul, mul_comm, AddCircle.fourier_coe_apply]
    apply congrArg (fun z : ℂ => u x * z)
    unfold wave
    apply congrArg Complex.exp
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.pi_ne_zero
    simp only [period, sub_zero]
    push_cast
    field_simp
    <;> ring
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [hw, hz n, smul_zero]

private lemma integral_sq_norm_eq_zero_of_wave (u : ℝ → ℂ)
    (hu : Continuous u)
    (hz : ∀ n : ℤ, (∫ x in (0 : ℝ)..period,
      u x * wave (-(n : ℝ)) x) = 0) :
    (∫ x in (0 : ℝ)..period, ‖u x‖ ^ 2) = 0 := by
  have hmem : MemLp u 2 (volume.restrict (Ioc 0 period)) := by
    apply (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
    exact ((hu.norm.pow 2).intervalIntegrable 0 period).1
  have hc := fourierCoeffOn_eq_zero_of_wave u hz
  have hs := (AddCircle.hasSum_sq_fourierCoeffOn (f := u)
    period_pos_fourier hmem).tsum_eq.symm
  simpa [hc, period_pos_fourier.ne', mul_eq_zero, smul_eq_mul] using hs

private lemma zero_on_period_of_integral_sq_norm_eq_zero (u : ℝ → ℂ)
    (hu : Continuous u)
    (hi : (∫ x in (0 : ℝ)..period, ‖u x‖ ^ 2) = 0) :
    ∀ x ∈ Icc (0 : ℝ) period, u x = 0 := by
  rw [intervalIntegral.integral_of_le period_pos_fourier.le] at hi
  have hint : IntegrableOn (fun x => ‖u x‖ ^ 2) (Ioc 0 period) :=
    ((hu.norm.pow 2).intervalIntegrable 0 period).1
  have hz : ∀ᵐ x : ℝ ∂volume, x ∈ Ioc (0 : ℝ) period → ‖u x‖ ^ 2 = 0 := by
    apply (ae_restrict_iff' measurableSet_Ioc).mp
    exact (integral_eq_zero_iff_of_nonneg
      (fun x => sq_nonneg ‖u x‖) hint).mp hi
  have hclosed : IsClosed {x | u x = 0} :=
    isClosed_eq hu continuous_const
  have hsub : Ioo (0 : ℝ) period ⊆ {x | u x = 0} := by
    intro x hx
    change u x = 0
    by_contra hne
    have hop : IsOpen (Ioo (0 : ℝ) period ∩ {y | u y = 0}ᶜ) :=
      isOpen_Ioo.inter hclosed.isOpen_compl
    have hnull : volume (Ioo (0 : ℝ) period ∩ {y | u y = 0}ᶜ) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hz)
      intro y hy
      change ¬ (y ∈ Ioc (0 : ℝ) period → ‖u y‖ ^ 2 = 0)
      intro h
      have hyne : u y ≠ 0 := hy.2
      exact (pow_pos (norm_pos_iff.mpr hyne) 2).ne'
        (h ⟨hy.1.1, hy.1.2.le⟩)
    exact (hop.measure_pos volume ⟨x, hx, hne⟩).ne' hnull
  have hcc : Icc (0 : ℝ) period ⊆ {x | u x = 0} := by
    rw [← closure_Ioo period_pos_fourier.ne]
    exact closure_minimal hsub hclosed
  exact fun _ hx => hcc hx

private lemma zero_of_periodic_zero_on_period (u : ℝ → ℂ)
    (hp : Function.Periodic u period)
    (hz : ∀ x ∈ Icc (0 : ℝ) period, u x = 0) :
    ∀ x, u x = 0 := by
  intro x
  let n : ℤ := ⌊x / period⌋
  have h₁ : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ period_pos_fourier).mp (Int.floor_le _)
  have h₂ : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ period_pos_fourier).mp (Int.lt_floor_add_one _)
  have hx : x - n • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    constructor <;> linarith
  have hs := (hp.zsmul n) (x - n • period)
  rw [sub_add_cancel] at hs
  exact hs.trans (hz _ hx)

theorem eq_of_coefficients (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (hp : Function.Periodic f period) (hq : Function.Periodic g period)
    (he : ∀ n : ℤ, coefficient f n = coefficient g n) :
    f = g := by
  have hu : Continuous (fun x => f x - g x) := hf.sub hg
  have hpq : Function.Periodic (fun x => f x - g x) period := by
    intro x
    simp only [hp x, hq x]
  have hi := integral_sq_norm_eq_zero_of_wave (fun x => f x - g x) hu
    (integral_sub_wave_eq_zero f g hf hg he)
  have hcc := zero_on_period_of_integral_sq_norm_eq_zero
    (fun x => f x - g x) hu hi
  have hz := zero_of_periodic_zero_on_period
    (fun x => f x - g x) hpq hcc
  funext x
  exact sub_eq_zero.mp (hz x)

end TwistBand
