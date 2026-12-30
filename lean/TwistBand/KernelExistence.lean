-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral

theorem compact_symbol :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ Function.Even χ ∧
      (∀ t, |t| ≤ 1/2 → χ t = 1) ∧ (∀ t, 1 < |t| → χ t = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => b t) := by
    first
    | exact b.contDiff
    | fun_prop
  have h₁ : ∀ t : ℝ, |t| ≤ 1/2 → b t = 1 := by
    intro t ht
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact ht
  have h₀ : ∀ t : ℝ, 1 < |t| → b t = 0 := by
    intro t ht
    have hd : b.rOut ≤ dist t (0 : ℝ) := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact ht.le
    first
    | exact b.zero_of_le_dist hd
    | by_contra hne
      have hm : t ∈ Function.support b := hne
      rw [b.support_eq, Metric.mem_ball] at hm
      exact (not_lt_of_ge hd) hm
  refine ⟨fun t => (b t + b (-t)) * (1/2 : ℝ), ?_, ?_, ?_, ?_⟩
  · have hn : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => -t) :=
      contDiff_id.neg
    exact (hb.add (hb.comp hn)).mul contDiff_const
  · intro t
    simp only [neg_neg, add_comm]
  · intro t ht
    have ht' : abs (-t) ≤ 1/2 := by rwa [abs_neg]
    norm_num [h₁ t ht, h₁ (-t) ht']
  · intro t ht
    have ht' : 1 < abs (-t) := by rwa [abs_neg]
    simp [h₀ t ht, h₀ (-t) ht']

end TwistBand
