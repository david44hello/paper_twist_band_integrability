-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem weighted_values {A : Trial} {H : Modes} {I : ℤ → ℂ} {d r v : ℝ}
    (h : DivisionData (reflection A) H I α d η K Q)
    (hb : 0 ≤ b) (hc : resonantBound (reflection A) α d r (K*Q) b)
    (hv : |v| ≤ r) (n : ℤ) (hn : n ∈ support (K*Q)) :
    ‖reversed I v n‖ ≤ b := by
  have hn' : -n ∈ support (K*Q) := by
    have hne : n ≠ 0 := by
      first
      | have hr : retained K Q n := by
          apply retained_mode <;> assumption
        exact hr.1
      | exact (Finset.mem_erase.mp hn).1
    simp only [support, Finset.mem_erase, Finset.mem_Icc] at hn ⊢
    omega
  have hw : weightAt v n = weightAt (-v) (-n) := by
    simp only [weightAt, Int.cast_neg, neg_neg, mul_neg, neg_mul]
  have hm := h.modes (-n) hn'
  unfold reversed
  by_cases hp : pole α d (-n)
  · obtain ⟨i, hi⟩ := hp
    rw [(hm.test i hi).1, hw]
    exact hc (-n) hn' i hi (-v) (by simpa only [abs_neg] using hv)
  · rw [(hm.free hp).1, zero_mul, norm_zero]
    exact hb

end Testing

end TwistBand
