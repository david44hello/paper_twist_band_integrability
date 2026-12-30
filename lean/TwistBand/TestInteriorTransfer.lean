-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltSample
public import TwistBand.TiltShiftCoeff
public import TwistBand.TiltLocal
public import TwistBand.Stage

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
open Testing Disk
variable {τ g h j : ℝ} {G X Y E : Trial} {f : Fn}

private lemma interior_phase (hw : StripFunction r' f)
    (hs : strip r ⊆ strip r') : StripFunction r f := by
  exact ⟨hw.1.mono hs, hw.2.1, fun y hy => hw.2.2 y (hs hy)⟩

private lemma interior_flux (hG : Joint.Field a r' τ G)
    (hs : strip r ⊆ strip r') (ht : 0 ≤ τ) :
    AnalyticOnNhd ℂ (sectionAt G a) (strip r) := by
  exact (slice_analytic hG (show ‖(a:ℂ)-(a:ℂ)‖ ≤ τ by simpa using ht)).mono hs

theorem apply_energy {c : Trial}
    (hr : 0 < r) (hM : 1 ≤ M)
    (pt : Point L V R c G X Y E f a r' τ x b g) (hr' : r ≤ r')
    (ht : 0 ≤ τ)
    (hb : AnalyticOnNhd ℂ (sectionAt (forward B) a) (strip r))
    (hp : Function.Periodic (sectionAt (forward B) a) (period:ℂ))
    (hz : MeanZero (sectionAt (forward B) a))
    (hh : AnalyticOnNhd ℂ (sectionAt (forward H) a) (strip r))
    (hc : ∀ y ∈ strip r, M⁻¹ ≤ (Joint.coeffAt L V y a).re)
    (heq : ∃ k : ℂ, ∀ y ∈ strip r, skew L V y a * B y a = H y a + k)
    (hu : rowBound 2 (zeroMeanPart (sectionAt (forward H - G) a)) r j)
    (hj : 0 ≤ j) (hn : wave n a = 1) (hv : |v| ≤ r) :
    ‖atHeight v (coeffs (forward B)) n a‖ ≤ M*j := by
  have hs : strip r ⊆ strip r' := by
    intro y hy
    change |y.im| ≤ r at hy
    exact hy.trans hr'
  have hw : StripFunction r f := interior_phase pt.sample.phase hs
  have hG := interior_flux pt.sample.flux hs ht
  obtain ⟨k, hk⟩ := heq
  let μ := coefficient (row (sectionAt (forward H - G) a) 0) 0
  have han : AnalyticOnNhd ℂ
      (zeroMeanPart (sectionAt (forward H - G) a)) (strip r) := by
    intro y hy
    have hdiff : AnalyticAt ℂ (sectionAt (forward H - G) a) y :=
      (hh y hy).sub (hG y hy)
    have hconst : AnalyticAt ℂ (fun _ : ℂ => μ) y := analyticAt_const
    exact hdiff.sub hconst
  obtain ⟨hm, hq, hper⟩ :=
    Normalize.difference_zero (a := a) hr hw hb hp hz
  have hbalance : ∀ y ∈ strip r,
      sectionAt (Joint.coeffAt L V) a y *
        (sectionAt (forward B) a - Phase.delta a f) y =
      zeroMeanPart (sectionAt (forward H - G) a) y + (k + μ) := by
    intro y hy
    have hyshift : y + (a : ℂ) / 2 ∈ strip r := by
      change |(y + (a : ℂ) / 2).im| ≤ r
      rw [show (a : ℂ) / 2 = ((a / 2 : ℝ) : ℂ) by simp,
        Complex.add_im, Complex.ofReal_im, add_zero]
      exact hy
    have hshift := hk (y + (a : ℂ) / 2) hyshift
    change Joint.coeffAt L V (y + (a : ℂ) / 2 - (a : ℂ) / 2) a *
      forward B y a = forward H y a + k at hshift
    rw [add_sub_cancel_right] at hshift
    have hsample := pt.sample.identity y (hs hy)
    change G y a = 0 + c y a * Phase.delta a f y at hsample
    rw [zero_add, pt.coeff y (hs hy)] at hsample
    change Joint.coeffAt L V y a * (forward B y a - Phase.delta a f y) =
      (forward H y a - G y a - μ) + (k + μ)
    rw [mul_sub, hshift, ← hsample]
    ring
  have hbound := Normalize.energy
    (a := sectionAt (Joint.coeffAt L V) a) (C := k + μ)
    hr hM han hq hper hm hc hbalance hu
  exact Normalize.pole_coefficient hr hw hn hb hp
    (mul_nonneg (le_trans zero_le_one hM) hj) hbound hv

end Tilt

end TwistBand
