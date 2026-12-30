-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral

private lemma wave_at_center {n i : ℤ} (hn : n ≠ 0) :
    wave n (center n i : ℂ) = 1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold wave
  refine Eq.trans (congrArg Complex.exp ?_) (Complex.exp_int_mul_two_pi_mul_I i)
  unfold center period
  push_cast
  field_simp <;> ring

private lemma delta_deriv_at_center {n i : ℤ} (hn : n ≠ 0) :
    deriv (delta n) (center n i : ℂ) = Complex.I * n := by
  let a := (center n i : ℂ)
  have hw : wave n a = 1 := wave_at_center hn
  have hlin : HasDerivAt
      (fun z : ℂ => Complex.I * ((n : ℝ) : ℂ) * z)
      (Complex.I * ((n : ℝ) : ℂ)) a := by
    simpa using (hasDerivAt_id' a).const_mul (Complex.I * ((n : ℝ) : ℂ))
  have he : HasDerivAt (delta n)
      (wave n a * (Complex.I * ((n : ℝ) : ℂ))) a :=
    hlin.cexp.sub_const 1
  change deriv (delta n) a = Complex.I * n
  rw [he.deriv, hw, one_mul]
  push_cast <;> rfl

private lemma delta_analytic (n : ℤ) (a : ℂ) :
    AnalyticAt ℂ (delta n) a := by
  have h : Differentiable ℂ (delta n) := by
    unfold delta wave
    fun_prop
  exact h.analyticAt a

private lemma dslope_quotient_eq (B D : ℂ → ℂ) (a t : ℂ)
    (ht : t ≠ a) (hD : D a = 0) :
    dslope B a t / dslope D a t = (B t - B a) / D t := by
  have hs (f : ℂ → ℂ) :
      dslope f a t = (f t - f a) / (t - a) := by
    simp [dslope, ht, slope_def_field]
  rw [hs B, hs D, hD, sub_zero]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  rw [mul_assoc, ← mul_assoc (t - a)⁻¹ (t - a),
    inv_mul_cancel₀ (sub_ne_zero.mpr ht), one_mul]

theorem remove_pole (B : ℂ → ℂ) {n i : ℤ} (hn : n ≠ 0)
    (hb : AnalyticAt ℂ B (center n i : ℂ)) :
    let a := (center n i : ℂ)
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧ H a = deriv B a / (Complex.I*n) ∧
      ∀ t : ℂ, t ≠ a → H t = (B t-B a) / delta n t := by
  intro a
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hzero : delta n a = 0 := by
    change wave n (center n i : ℂ) - 1 = 0
    rw [wave_at_center hn, sub_self]
  have hd : deriv (delta n) a = Complex.I * n :=
    delta_deriv_at_center hn
  have hBs : AnalyticAt ℂ (dslope B a) a := by
    apply hb.dslope
  have hDs : AnalyticAt ℂ (dslope (delta n) a) a := by
    apply (delta_analytic n a).dslope
  have hne : dslope (delta n) a a ≠ 0 := by
    rw [dslope_same, hd]
    exact mul_ne_zero Complex.I_ne_zero hn'
  refine ⟨fun t => dslope B a t / dslope (delta n) a t, ?_, ?_, ?_⟩
  · exact hBs.div hDs hne
  · change dslope B a a / dslope (delta n) a a =
      deriv B a / (Complex.I * n)
    rw [dslope_same, dslope_same, hd]
  · intro t ht
    exact dslope_quotient_eq B (delta n) a t ht hzero

end Disk

end TwistBand
