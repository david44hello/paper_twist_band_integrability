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

private lemma ratio_zero_field (α d : ℝ) :
    Joint.Field α 0 d (0 : Trial) := by
  constructor <;> repeat' intro
  all_goals
    first
    | rfl
    | exact analyticAt_const
    | simp [sectionAt, Function.uncurry]

set_option maxHeartbeats 800000 in
private lemma ratio_adjust_field {C : Trial}
    (hd : d' < d) (hM : 1 ≤ M)
    (hc : Joint.Field α 0 d C)
    (h0 : Joint.Field α 0 d (0 : Trial))
    (hh : Joint.Field α 0 d H)
    (hg : Normalize.good α 0 d M C) :
    Joint.Field α 0 d' (Normalize.adjust C 0 H) := by
  have hr : (0 : ℝ) ≤ 0 := le_rfl
  first
  | exact Normalize.regular hr hd hM hc h0 hh hg
  | exact Normalize.adjust_regular hr hd hM hc h0 hh hg
  | exact Normalize.adjust_field hr hd hM hc h0 hh hg
  | exact?

private lemma ratio_adjust_zero {C : Trial}
    (hd : d' < d) (hM : 1 ≤ M)
    (hc : Joint.Field α 0 d C)
    (h0 : Joint.Field α 0 d (0 : Trial))
    (hh : Joint.Field α 0 d H)
    (hg : Normalize.good α 0 d M C) :
    Joint.Field α 0 d' (Normalize.adjust C 0 H) ∧
    ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d' →
      C 0 t * Normalize.adjust C 0 H 0 t - H 0 t =
        Normalize.constant C 0 H t := by
  refine ⟨ratio_adjust_field hd hM hc h0 hh hg, ?_⟩
  intro t ht
  have ht' : ‖t-(α:ℂ)‖ ≤ d := ht.trans hd.le
  have hz : ((0 : ℂ), t) ∈ closedBox α 0 d := by
    simp [closedBox, strip, Metric.mem_closedBall, dist_eq_norm, ht']
  have he := Normalize.equilibrium (A := (0 : Trial)) (H := H)
    hM hg (0, t) hz
  change (0 : ℂ) + C 0 t * Normalize.adjust C 0 H 0 t =
    H 0 t + Normalize.constant C 0 H t at he
  rw [zero_add] at he
  rw [he, add_sub_cancel_left]

private lemma ratio_raw_axis (hw : Raw α 0 d W) :
    AnalyticOnNhd ℂ (W 0) (Metric.closedBall (α:ℂ) d) ∧
    ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → W 0 (conj t) = conj (W 0 t) := by
  have hz : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d →
      ((0 : ℂ), t) ∈ closedBox α 0 d := by
    intro t ht
    simp [closedBox, strip, Metric.mem_closedBall, dist_eq_norm, ht]
  have han : AnalyticOnNhd ℂ (Function.uncurry W) (closedBox α 0 d) := by
    rcases hw with ⟨h₁, h₂, h₃⟩
    assumption
  have hre : ∀ z ∈ closedBox α 0 d,
      W (conj z.1) (conj z.2) = conj (W z.1 z.2) := by
    rcases hw with ⟨h₁, h₂, h₃⟩
    assumption
  constructor
  · intro t ht
    have ht' : ‖t-(α:ℂ)‖ ≤ d := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using ht
    let j : ℂ →L[ℂ] ComplexPlane := ContinuousLinearMap.inr ℂ ℂ ℂ
    have hj : AnalyticAt ℂ j t := j.analyticAt t
    have hf : AnalyticAt ℂ (Function.uncurry W) (j t) :=
      han (0, t) (hz t ht')
    exact hf.comp hj
  · intro t ht
    simpa using hre (0, t) (hz t ht)

private lemma ratio_axis_transfer {f : ℂ → ℂ}
    (hd : d' < d) (hw : Raw α 0 d W)
    (he : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → W 0 t = f t) :
    AnalyticOnNhd ℂ f (Metric.closedBall (α:ℂ) d') ∧
    ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d' → f (conj t) = conj (f t) := by
  obtain ⟨han, hre⟩ := ratio_raw_axis hw
  constructor
  · intro t ht
    have ht' : dist t (α:ℂ) < d :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp ht) hd
    have ha : AnalyticAt ℂ (W 0) t :=
      han t (Metric.mem_closedBall.mpr ht'.le)
    apply ha.congr
    have hb : Metric.ball (α:ℂ) d ∈ 𝓝 t :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr ht')
    filter_upwards [hb] with u hu
    apply he u
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hu).le
  · intro t ht
    have ht' : ‖t-(α:ℂ)‖ ≤ d := ht.trans hd.le
    have hct : ‖conj t-(α:ℂ)‖ ≤ d := by
      have heq : conj t - (α:ℂ) = conj (t-(α:ℂ)) := by simp
      rw [heq, Complex.norm_conj]
      exact ht'
    rw [← he (conj t) hct, ← he t ht']
    exact hre t ht'

theorem ratio_properties (hr : 0 ≤ r) (hd : d' < d) (hM : 1 ≤ M)
    (ha : Joint.Field α 0 d (cut r A)) (hh : Joint.Field α 0 d H)
    (hg : Normalize.good α 0 d M (cut r A)) :
    AnalyticOnNhd ℂ (originRatio r A H) (Metric.closedBall (α:ℂ) d') ∧
    ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d' → originRatio r A H (conj t) = conj (originRatio r A H t) := by
  obtain ⟨D, hd₁, hd₂⟩ := exists_between hd
  obtain ⟨hadj, heq⟩ :=
    ratio_adjust_zero hd₂ hM ha (ratio_zero_field α d) hh hg
  have hc : Raw α 0 D (cut r A) :=
    (ha.shrink le_rfl hd₂.le).raw
  have hH : Raw α 0 D H :=
    (hh.shrink le_rfl hd₂.le).raw
  have hw : Raw α 0 D
      (fun y t => cut r A y t * Normalize.adjust (cut r A) 0 H y t - H y t) :=
    (hc.times hadj.raw).minus hH
  exact ratio_axis_transfer hd₁ hw heq

end Tilt

end TwistBand
