-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Poisson
public import TwistBand.WaveReproduce

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division
open scoped ComplexConjugate
variable {d r v B : ℝ} {N : ℕ} {f g : ℝ → ℂ}

theorem mass_one (h : ∀ x, ‖kernel d x‖ = (kernel d x).re)
    (h0 : coefficient (kernel d) 0 = 1) (m : ℤ) :
    (∫ y in (0:ℝ)..period, ‖modulated d m y‖) = period ∧
    (∫ y in (0:ℝ)..period, ‖kernel d y‖) = period := by
  have hp : 0 < period := by
    unfold period
    positivity
  have hp' : (period : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hk : (∫ y in (0 : ℝ)..period, kernel d y) = (period : ℂ) := by
    unfold coefficient at h0
    simpa [wave] using (div_eq_iff hp').mp h0
  rw [intervalIntegral.integral_of_le hp.le] at hk
  have hint : MeasureTheory.Integrable (kernel d)
      (volume.restrict (Ioc (0 : ℝ) period)) := by
    by_contra hn
    exact hp' (hk.symm.trans (MeasureTheory.integral_undef hn))
  have hmass : (∫ y in (0 : ℝ)..period, ‖kernel d y‖) = period := by
    have hre : (fun y => ‖kernel d y‖) =
        (fun y => Complex.reCLM (kernel d y)) := by
      funext y
      exact h y
    rw [intervalIntegral.integral_of_le hp.le, hre]
    exact (Complex.reCLM.integral_comp_comm hint).trans
      (congrArg Complex.reCLM hk)
  have hw (y : ℝ) : ‖wave m y‖ = 1 := by
    simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hm : (fun y => ‖modulated d m y‖) =
      (fun y => ‖kernel d y‖) := by
    funext y
    rw [modulated, norm_mul, hw, one_mul]
  exact ⟨by rw [hm, hmass], hmass⟩

end Poisson

end TwistBand
