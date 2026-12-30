-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskCauchy
public import TwistBand.DiskRegularity
public import TwistBand.DiskRecover
public import TwistBand.DiskQuotient
public import TwistBand.ScaledParseval

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Metric

/-- One projected coefficient before multiplication by the cutoff symbol. -/
structure Mode (α d η : ℝ) (Q : ℕ) (n : ℤ) (B H : ℂ → ℂ) (I : ℂ) : Prop where
  an : AnalyticOnNhd ℂ H (closedBall (α:ℂ) d)
  eqn : ∀ t ∈ closedBall (α:ℂ) d, delta n t * H t = B t-I
  free : ¬pole α d n → I = 0 ∧ ∀ t ∈ closedBall (α:ℂ) d,
      delta n t ≠ 0 ∧ H t = B t/delta n t
  test : ∀ i : ℤ, |center n i-α| ≤ d → I = B (center n i) ∧
      H (center n i) = deriv B (center n i)/(Complex.I*n)
  estimate : pole α d n → ∀ b : ℝ, 0 ≤ b →
      (∀ z ∈ closedBall (α:ℂ) (d+η/(Q:ℝ)^2), ‖B z‖ ≤ b) →
      ∀ t ∈ closedBall (α:ℂ) d, ‖H t‖ ≤ 64*Q/η*b

theorem regularize {α d η : ℝ} {K Q : ℕ} {n : ℤ}
    (h : Scale α Q) (hk : K ≤ Q) (hd : d ≤ width Q) (hη : 0 < η)
    (hr : retained K Q n) {B : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ B (closedBall (α:ℂ) (d+η/(Q:ℝ)^2))) :
    ∃ H I, Mode α d η Q n B H I := by
  have hQ := h.pos
  have hm : 0 < η/(Q:ℝ)^2 := by positivity
  have hB := ha.mono (closedBall_subset_closedBall (le_add_of_nonneg_right hm.le))
  have mem (i : ℤ) : (center n i:ℂ) ∈ closedBall (α:ℂ) d ↔ |center n i-α| ≤ d := by
    rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  by_cases hp : pole α d n
  · obtain ⟨i,hi⟩ := hp
    obtain ⟨H,han,hval,heq,hid⟩ := analytic_quotient hQ hk hd hr hi hB
    refine ⟨H,B (center n i),han,hid,fun hno => (hno ⟨i,hi⟩).elim,?_,?_⟩
    · intro j hj
      rw [(pole_control hQ hk hd hr hi).2 j hj]
      exact ⟨rfl,hval⟩
    · intro _ b hb hb' t ht
      obtain ⟨hder,hdiff⟩ := derivative_disk hm ((abs_nonneg _).trans hi) ha hb'
      exact quotient_bound hQ hk hd hη hb hr (pole_large h hd hr.1 hi) hi hval heq
        (hder _ ((mem i).mpr hi))
        (fun z hz => hdiff z (by simpa [mem_closedBall,dist_eq_norm] using hz) _ ((mem i).mpr hi))
        t (by simpa [mem_closedBall,dist_eq_norm] using ht)
  · have hn (t : ℂ) (ht : t ∈ closedBall (α:ℂ) d) : delta n t ≠ 0 := by
      intro hz
      obtain ⟨i,rfl⟩ := (delta_zero_iff hr.1 t).mp hz
      exact hp ⟨i,(mem i).mp ht⟩
    refine ⟨fun t => B t / delta n t,0,?_,?_,fun _ => ⟨rfl,fun t ht => ⟨hn t ht,rfl⟩⟩,
      fun i hi => (hp ⟨i,hi⟩).elim,fun hh => (hp hh).elim⟩
    · intro t ht
      have han : AnalyticAt ℂ (delta n) t := by
        unfold delta Spectral.wave
        fun_prop
      exact (hB t ht).div han (hn t ht)
    · intro t ht
      rw [mul_div_cancel₀ _ (hn t ht), sub_zero]

end Disk

end TwistBand
