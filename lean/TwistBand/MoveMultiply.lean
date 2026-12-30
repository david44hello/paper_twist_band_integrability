-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestL2Add
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}

private lemma row_mul_sup_bound {g h : Fn}
    (hg : ContinuousOn g (strip r))
    (hh : ContinuousOn h (strip r))
    (h2 : supBound g r M) (h3 : rowBound 2 h r u) :
    rowBound 2 (g*h) r (M*u) := by
  intro y hy
  have hp : 0 < period := by
    unfold period
    positivity
  let z : ℝ → ℂ := fun x => (x : ℂ) + (y : ℂ) * Complex.I
  have hz : Continuous z := by
    unfold z
    fun_prop
  have hm : ∀ x : ℝ, z x ∈ strip r := by
    intro x
    simpa [strip, z] using hy
  have hc (p : Fn) (hcp : ContinuousOn p (strip r)) :
      Continuous (fun x : ℝ => ‖p (z x)‖ ^ 2) := by
    have hcomp : Continuous (p ∘ z) :=
      continuousOn_univ.mp
        (hcp.comp hz.continuousOn (fun x _ => hm x))
    simp only [pow_two]
    exact hcomp.norm.mul hcomp.norm
  have hleft : Continuous (fun x : ℝ => ‖(g*h) (z x)‖ ^ 2) :=
    hc (g*h) (hg.mul hh)
  have hright : Continuous (fun x : ℝ => M^2 * ‖h (z x)‖ ^ 2) :=
    continuous_const.mul (hc h hh)
  have hint :
      (∫ x in (0 : ℝ)..period, ‖(g*h) (z x)‖ ^ 2) ≤
        ∫ x in (0 : ℝ)..period, M^2 * ‖h (z x)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hp.le
      (hleft.intervalIntegrable _ _) (hright.intervalIntegrable _ _) ?_
    intro x _
    rw [Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (h2 (z x) (hm x)) 2)
      (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hint
  calc
    rowPower 2 (g*h) y ≤ M^2 * rowPower 2 h y := by
      unfold rowPower
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hint hp.le
    _ ≤ M^2 * u^2 :=
      mul_le_mul_of_nonneg_left (h3 y hy) (sq_nonneg M)
    _ = (M*u)^2 := (mul_pow M u 2).symm

theorem row_flux {f g h : Fn} (hr : 0 < r) (hM : 1 ≤ M) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hf : AnalyticOnNhd ℂ f (strip r))
    (hg : AnalyticOnNhd ℂ g (strip r))
    (hh : AnalyticOnNhd ℂ h (strip r))
    (h1 : rowBound 2 f r b) (h2 : supBound g r M) (h3 : rowBound 2 h r u) :
    rowBound 2 (f+g*h) r (2*(b+M*u)) := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hfc : ContinuousOn f (strip r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (strip r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hhc : ContinuousOn h (strip r) :=
    fun z hz => (hh z hz).continuousAt.continuousWithinAt
  exact Testing.row_sum hb (mul_nonneg hM0 hu) hfc (hgc.mul hhc)
    h1 (row_mul_sup_bound hgc hhc h2 h3)

end Joint

end TwistBand
