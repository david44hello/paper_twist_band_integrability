-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Typical

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Typical
variable {Q n : ℕ} {c : ℝ}

private lemma eq_zero_of_small_bounds {r : ENNReal}
    (h : ∀ c : ℝ, 0 < c → c ≤ 1 → r ≤ ENNReal.ofReal (4*c)) :
    r = 0 := by
  have hr : r ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h 1 zero_lt_one le_rfl)
  by_contra hne
  have hpos : 0 < r.toReal := ENNReal.toReal_pos hne hr
  let c : ℝ := min 1 (r.toReal / 8)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ r.toReal / 8 := min_le_right _ _
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h c hc hc1)
  rw [ENNReal.toReal_ofReal (by positivity)] at hle
  linarith

theorem almost_all
    (hh : ∀ Q : ℕ, 0 < Q → ∀ c : ℝ, 0 < c → c ≤ 1 → volume (fail Q c) ≤ ENNReal.ofReal (4*c)) :
    ∀ᵐ α ∂volume.restrict (Ico 0 period), ∃ c : ℝ, 0 < c ∧
       ∀ N : ℕ, ∃ Q : ℕ, N < Q ∧ good Q c α := by
  rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
  apply eq_zero_of_small_bounds
  intro c hc hc1
  let s : ℕ → Set ℝ := fun m =>
    {α : ℝ | ∀ Q : ℕ, m < Q → α ∈ fail Q c}
  have hs : Monotone s := by
    intro m k hmk α hα Q hQ
    exact hα Q (lt_of_le_of_lt hmk hQ)
  calc
    _ ≤ volume (⋃ m : ℕ, s m) := by
      apply measure_mono
      intro α hα
      by_contra hout
      apply hα
      intro ha
      refine ⟨c, hc, ?_⟩
      intro N
      by_contra hN
      apply hout
      refine mem_iUnion.mpr ⟨N, ?_⟩
      intro Q hQ
      exact ⟨ha, fun hg => hN ⟨Q, hQ, hg⟩⟩
    _ ≤ ENNReal.ofReal (4*c) := by
      refine le_of_tendsto (tendsto_measure_iUnion_atTop (μ := volume) hs) ?_
      filter_upwards with m
      have hsub : s m ⊆ fail (m + 1) c := by
        intro α hα
        exact hα (m + 1) (Nat.lt_succ_self m)
      exact (measure_mono hsub).trans (hh (m + 1) (Nat.succ_pos m) c hc hc1)

end Typical

end TwistBand
