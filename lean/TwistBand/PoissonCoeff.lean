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

private lemma conv_period_integral {F : ℝ → ℂ}
    (hc : Continuous F) (hp : Function.Periodic F period) (b : ℝ) :
    (∫ x in (0 : ℝ)..period, F (x + b)) =
      ∫ x in (0 : ℝ)..period, F x := by
  have hi (a c : ℝ) : IntervalIntegrable F volume a c :=
    hc.intervalIntegrable a c
  have he : (∫ x in period..(b + period), F x) =
      ∫ x in (0 : ℝ)..b, F x := by
    calc
      _ = ∫ x in (0 : ℝ)..b, F (x + period) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro x _
        exact hp x
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm period b]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 b) (hi b (b + period))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (b + period))
  rw [he] at h₂
  exact add_left_cancel (h₁.trans (h₂.symm.trans (add_comm _ _)))

private lemma conv_swap (F : ℝ → ℝ → ℂ)
    (hc : Continuous (Function.uncurry F)) :
    (∫ x in (0 : ℝ)..period, ∫ y in (0 : ℝ)..period, F x y) =
      ∫ y in (0 : ℝ)..period, ∫ x in (0 : ℝ)..period, F x y := by
  have h0 : 0 ≤ period := by
    unfold period
    positivity
  have hrect : IntegrableOn (Function.uncurry F)
      (Icc (0 : ℝ) period ×ˢ Icc (0 : ℝ) period)
      ((volume : Measure ℝ).prod volume) :=
    hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hsub : (Ioc (0 : ℝ) period ×ˢ Ioc (0 : ℝ) period) ⊆
      (Icc (0 : ℝ) period ×ˢ Icc (0 : ℝ) period) := by
    intro p hp
    exact ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
  simp only [intervalIntegral.integral_of_le h0]
  apply MeasureTheory.integral_integral_swap
  simpa only [IntegrableOn, Measure.prod_restrict] using hrect.mono_set hsub

private lemma conv_wave_periodic (n : ℤ) :
    Function.Periodic (fun x : ℝ => wave (-(n : ℝ)) x) period := by
  intro x
  simpa [ite_mul] using
    (series_periodic (fun m : ℤ => if m = -n then (1 : ℂ) else 0) x)

private lemma conv_wave_split (n : ℤ) (x y : ℝ) :
    wave (-(n : ℝ)) x =
      wave (-(n : ℝ)) y * wave (-(n : ℝ)) (x - y : ℝ) := by
  unfold wave
  rw [Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

theorem conv_coeff (hf : Continuous f) (hp : Function.Periodic f period)
    (hg : Continuous g) (n : ℤ) : coefficient (conv g f) n = coefficient g n * coefficient f n := by
  let w : ℝ → ℂ := fun x => wave (-(n : ℝ)) x
  let H : ℝ → ℂ := fun x => f x * w x
  let G : ℝ → ℂ := fun y => g y * w y
  let K : ℝ → ℝ → ℂ := fun x y => G y * H (x - y)
  have hw : Continuous w := by
    unfold w wave
    fun_prop
  have hwp : Function.Periodic w period := conv_wave_periodic n
  have hH : Continuous H := hf.mul hw
  have hG : Continuous G := hg.mul hw
  have hHp : Function.Periodic H period := by
    intro x
    dsimp only [H]
    rw [hp x, hwp x]
  have hK : Continuous (Function.uncurry K) := by
    change Continuous (fun p : ℝ × ℝ => G p.2 * H (p.1 - p.2))
    exact (hG.comp continuous_snd).mul
      (hH.comp (continuous_fst.sub continuous_snd))
  have hrow : (fun x : ℝ => conv g f x * w x) =
      (fun x : ℝ => (∫ y in (0 : ℝ)..period, K x y) * (period : ℂ)⁻¹) := by
    funext x
    have hKx : K x = fun y => g y * f (x - y) * w x := by
      funext y
      dsimp only [K, G, H, w]
      rw [conv_wave_split n x y]
      ring
    rw [hKx, intervalIntegral.integral_mul_const, conv, div_eq_mul_inv]
    ring
  have hcol : (fun y : ℝ => ∫ x in (0 : ℝ)..period, K x y) =
      (fun y : ℝ => G y * (∫ x in (0 : ℝ)..period, H x)) := by
    funext y
    change (∫ x in (0 : ℝ)..period, G y * H (x - y)) =
      G y * (∫ x in (0 : ℝ)..period, H x)
    rw [intervalIntegral.integral_const_mul]
    simp only [sub_eq_add_neg]
    rw [conv_period_integral hH hHp (-y)]
  change (∫ x in (0 : ℝ)..period, conv g f x * w x) / (period : ℂ) =
    ((∫ y in (0 : ℝ)..period, G y) / (period : ℂ)) *
      ((∫ x in (0 : ℝ)..period, H x) / (period : ℂ))
  rw [hrow, intervalIntegral.integral_mul_const, conv_swap K hK,
    hcol, intervalIntegral.integral_mul_const]
  simp only [div_eq_mul_inv]
  ring

end Poisson

end TwistBand
