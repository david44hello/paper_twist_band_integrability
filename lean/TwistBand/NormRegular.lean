-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NormFirst
public import TwistBand.NormShift
public import TwistBand.NormIntegral
public import TwistBand.NormAnalytic
public import TwistBand.NormLower
public import TwistBand.NormFields
public import TwistBand.NormSymmetry
public import TwistBand.JetFourier
public import TwistBand.ProjectInputL2
public import TwistBand.NormBalance

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}

private lemma inverse_section (a : Trial) (t : ℂ) :
    (1 : Fn) / sectionAt a t = sectionAt (inverse a) t := by
  funext y
  change (1 : ℂ) / a y t = (a y t)⁻¹
  exact one_div _

private lemma constant_ratio (a A H : Trial) (t : ℂ) :
    constant a A H t =
      -Phase.phaseMean (sectionAt (weighted a A H) t) /
        Phase.phaseMean (sectionAt (inverse a) t) := by
  rw [← inverse_section]
  simp only [constant, Phase.divisionConstant, neg_div]
  rfl

private lemma inverse_mean_ne_zero (hr : 0 ≤ r) (hM : 1 ≤ M)
    (ha : Joint.Field α r D a) (hh : good α r D M a)
    (ht : ‖t - (α : ℂ)‖ ≤ D) :
    Phase.phaseMean (sectionAt (inverse a) t) ≠ 0 := by
  rw [← inverse_section]
  have h := reciprocal_lower hr hM ha hh ht
  have hpos : 0 < M⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hM)
  intro he
  rw [he, Complex.zero_re] at h
  exact (not_lt_of_ge h) hpos

private lemma constant_analytic (hr : 0 ≤ r) (hd : d < D) (hM : 1 ≤ M)
    (ha : Joint.Field α r D a) (hh : good α r D M a)
    (hw : Joint.Field α r D (weighted a A H))
    (hi : Joint.Field α r D (inverse a)) :
    AnalyticOnNhd ℂ (constant a A H) (Metric.closedBall (α : ℂ) d) := by
  have heq : constant a A H = fun u =>
      -Phase.phaseMean (sectionAt (weighted a A H) u) /
        Phase.phaseMean (sectionAt (inverse a) u) :=
    funext (constant_ratio a A H)
  rw [heq]
  intro u hu
  have hu' : ‖u - (α : ℂ)‖ ≤ d := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hu
  have hn := inverse_mean_ne_zero hr hM ha hh (hu'.trans hd.le)
  exact (mean_analytic hr hd hw u hu).neg.div (mean_analytic hr hd hi u hu) hn

private lemma constant_conj (hr : 0 ≤ r)
    (hw : Joint.Field α r D (weighted a A H))
    (hi : Joint.Field α r D (inverse a))
    (ht : ‖t - (α : ℂ)‖ ≤ D) :
    constant a A H (conj t) = conj (constant a A H t) := by
  rw [constant_ratio, constant_ratio, mean_conj hr hw ht, mean_conj hr hi ht,
    map_div₀, map_neg]

private lemma adjust_split (a A H : Trial) :
    adjust a A H = fun y t =>
      weighted a A H y t + constant a A H t * inverse a y t := by
  funext y t
  unfold adjust Phase.divisionTarget
  rw [Phase.quotient_split]
  simp [weighted, constant, inverse, sectionAt, div_eq_mul_inv]

private lemma constant_analytic_snd
    (hc : AnalyticOnNhd ℂ (constant a A H) (Metric.closedBall (α : ℂ) d))
    (z : ComplexPlane) (hz : z ∈ closedBox α r d) :
    AnalyticAt ℂ (fun w : ComplexPlane => constant a A H w.2) z := by
  have ht : z.2 ∈ Metric.closedBall (α : ℂ) d := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz.2
  have hs : AnalyticAt ℂ (fun w : ComplexPlane => w.2) z := by
    change AnalyticAt ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ) z
    apply ContinuousLinearMap.analyticAt
  exact (hc z.2 ht).comp hs

theorem adjust_field (hr : 0 ≤ r) (hd : d < D) (hM : 1 ≤ M)
    (ha : Joint.Field α r D a) (hA : Joint.Field α r D A) (hH : Joint.Field α r D H)
    (hh : good α r D M a) :
    Joint.Field α r d (adjust a A H) := by
  obtain ⟨hw, hi⟩ := weighted_fields hM hh ha hA hH
  have hc := constant_analytic hr hd hM ha hh hw hi
  rw [adjust_split]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hzD : z ∈ closedBox α r D := ⟨hz.1, hz.2.trans hd.le⟩
    have hcz := constant_analytic_snd hc z hz
    exact (hw.analytic z hzD).add (hcz.mul (hi.analytic z hzD))
  · intro u hu y
    have huD := hu.trans hd.le
    have hp := hw.per u huD y
    have hq := hi.per u huD y
    simp only [sectionAt] at hp hq ⊢
    rw [hp, hq]
  · intro z hz
    have hzD : z ∈ closedBox α r D := ⟨hz.1, hz.2.trans hd.le⟩
    simp only [hw.real z hzD, hi.real z hzD, constant_conj hr hw hi hzD.2,
      map_add, map_mul]

end Normalize

end TwistBand
