-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.TestSecond
public import TwistBand.TestDeltaSubtract
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}

private lemma center_translate_integral (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f period) (s : ℝ) :
    (∫ x in (0 : ℝ)..period, f (x + s)) =
      ∫ x in (0 : ℝ)..period, f x := by
  have hi : ∀ u v : ℝ, IntervalIntegrable f volume u v :=
    fun u v => hf.intervalIntegrable u v
  have ht : (∫ x in (0 : ℝ)..s, f (x + period)) =
      ∫ x in (0 : ℝ)..s, f x := by
    rw [show (fun x : ℝ => f (x + period)) = f from funext (fun x => hp x)]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm s period] at ht
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 s) (hi s (period + s))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (period + s))
  rw [ht, add_comm] at h₂
  exact add_left_cancel (h₁.trans h₂.symm)

theorem pull_center {a : ℝ}
    (hr : 0 < r) (hh : AnalyticOnNhd ℂ (sectionAt H a) (strip r))
    (hp : Function.Periodic (sectionAt H a) (period:ℂ))
    (hm : MeanZero (sectionAt H a)) :
    MeanZero (sectionAt (forward H) a) ∧
    AnalyticOnNhd ℂ (sectionAt (forward H) a) (strip r) ∧
    Function.Periodic (sectionAt (forward H) a) (period:ℂ) := by
  let s : ℝ := a / 2
  have hsec : sectionAt (forward H) a =
      fun z : ℂ => sectionAt H a (z + (s : ℂ)) := by
    funext z
    simp [sectionAt, forward, s]
  rw [hsec]
  refine ⟨?_, ?_, ?_⟩
  · let f : ℝ → ℂ := fun x => sectionAt H a (x : ℂ)
    have hc : Continuous f := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hx : (x : ℂ) ∈ strip r := by
        simp [strip, hr.le]
      exact (hh (x : ℂ) hx).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    have hp' : Function.Periodic f period := by
      intro x
      simpa only [f, Complex.ofReal_add] using hp (x : ℂ)
    have hm' : (∫ x in (0 : ℝ)..period, f x) = 0 := hm
    simpa only [MeanZero, f, Complex.ofReal_add] using
      (center_translate_integral f hc hp' s).trans hm'
  · intro z hz
    let g : ℂ → ℂ := fun w => w + (s : ℂ)
    have hz' : g z ∈ strip r := by
      simpa only [g, strip, mem_setOf_eq, Complex.add_im, Complex.ofReal_im,
        add_zero] using hz
    have hs : AnalyticAt ℂ g z := by
      exact analyticAt_id.add analyticAt_const
    have ho : AnalyticAt ℂ (sectionAt H a) (g z) := hh (g z) hz'
    exact ho.comp hs
  · intro z
    change sectionAt H a (z + (period : ℂ) + (s : ℂ)) =
      sectionAt H a (z + (s : ℂ))
    rw [add_right_comm]
    exact hp (z + (s : ℂ))

end Tilt

end TwistBand
