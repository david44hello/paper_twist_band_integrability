-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltBalance
public import TwistBand.TakeControl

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

private lemma balance_zero_field (α d : ℝ) :
    Joint.Field α 0 d (0 : Trial) := by
  constructor
  all_goals
    first
    | intro z _
      change AnalyticAt ℂ (fun _ : ComplexPlane => (0 : ℂ)) z
      exact analyticAt_const
    | intros
      simp [Function.Periodic, sectionAt]

private lemma balance_ne_of_re_lower {z : ℂ} {b : ℝ}
    (hl : b ≤ z.re) (hb : 0 < b) : z ≠ 0 := by
  intro hz
  rw [hz, Complex.zero_re] at hl
  exact hb.not_ge hl

private lemma adjust_zero_mean {C : Trial} (hM : 1 ≤ M)
    (hc : Joint.Field α 0 d C) (hh : Joint.Field α 0 d H)
    (hg : Normalize.good α 0 d M C) :
    vanishes (Normalize.adjust C 0 H) α d := by
  intro t ht
  have hr : (0 : ℝ) ≤ 0 := le_rfl
  have hi : 0 < M⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hM)
  exact Normalize.mean_zero hr hc (balance_zero_field α d) hh hM hg ht
    (hi.trans_le (Normalize.reciprocal_lower hr hM hc hg ht))

private lemma balanced_real_eq (hr : 0 ≤ r) (A H : Trial) (x : ℝ) (t : ℂ) :
    balanced r A H (x : ℂ) t =
      Normalize.adjust (cut r A) 0 H (x : ℂ) t := by
  have hx : (x : ℂ) ∈ strip r := by
    change |(x : ℂ).im| ≤ r
    simpa using hr
  have hc : cut r A (x : ℂ) t = A (x : ℂ) t := by
    simp [cut, localize_eq, hx, hr, sectionAt]
  simp [balanced, originRatio, Normalize.adjust, Normalize.constant,
    Phase.divisionTarget, Phase.divisionQuotient, sectionAt, hc,
    div_eq_mul_inv] <;> ring

theorem balanced_zero (hM : 1 ≤ M) (hr : 0 ≤ r)
    (ha : Joint.Field α 0 d (cut r A)) (hh : Joint.Field α 0 d H)
    (hg : Normalize.good α 0 d M (cut r A)) :
    vanishes (balanced r A H) α d := by
  have hz := adjust_zero_mean hM ha hh hg
  simpa only [vanishes, MeanZero, sectionAt, balanced_real_eq hr A H] using hz

end Tilt

end TwistBand
