-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Projection

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem scaled_mode {n : ℤ} {B G : ℂ → ℂ} {c : ℂ}
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall (α:ℂ) d)) (h : Mode α d η Q n B G c) (C : ℂ) :
    Mode α d η Q n (fun t => B t*C) (fun t => G t*C) (c*C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (h.an t ht).mul analyticAt_const
  · intro t ht
    change delta n t * (G t * C) = B t * C - c * C
    rw [← mul_assoc, h.eqn t ht, sub_mul]
  · intro hp
    obtain ⟨hc, hG⟩ := h.free hp
    refine ⟨by rw [hc, zero_mul], ?_⟩
    intro t ht
    obtain ⟨hne, hg⟩ := hG t ht
    refine ⟨hne, ?_⟩
    change G t * C = B t * C / delta n t
    rw [hg, div_mul_eq_mul_div]
  · intro i hi
    obtain ⟨hc, hg⟩ := h.test i hi
    refine ⟨congrArg (fun x : ℂ => x * C) hc, ?_⟩
    have hmem : (center n i : ℂ) ∈ Metric.closedBall (α : ℂ) d := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] using hi
    have hder := ((hB _ hmem).differentiableAt.hasDerivAt.mul_const C).deriv
    change G (center n i) * C =
      deriv (fun t => B t * C) (center n i) / (Complex.I * n)
    rw [hg, hder, div_mul_eq_mul_div]
  · intro hp b hb hbound t ht
    change ‖G t * C‖ ≤ 64 * Q / η * b
    rw [norm_mul]
    by_cases hC : C = 0
    · rw [hC, norm_zero, mul_zero]
      by_cases hη : 0 ≤ η
      · positivity
      have hη' : η ≤ 0 := (lt_of_not_ge hη).le
      have hsub : Metric.closedBall (α : ℂ) (d + η / (Q : ℝ)^2) ⊆
          Metric.closedBall (α : ℂ) d :=
        Metric.closedBall_subset_closedBall
          (add_le_of_nonpos_right
            (div_nonpos_of_nonpos_of_nonneg hη' (sq_nonneg _)))
      have hcont : ContinuousOn B (Metric.closedBall (α : ℂ) d) :=
        fun z hz => (hB z hz).continuousAt.continuousWithinAt
      obtain ⟨u, _, hu⟩ :=
        (isCompact_closedBall (α : ℂ) d).exists_isMaxOn ⟨t, ht⟩ hcont.norm
      have hbound' : ∀ z ∈ Metric.closedBall (α : ℂ) (d + η / (Q : ℝ)^2),
          ‖B z‖ ≤ max b ‖B u‖ := by
        intro z hz
        exact le_trans (hu (hsub hz)) (le_max_right _ _)
      have hest := h.estimate hp (max b ‖B u‖)
        (hb.trans (le_max_left _ _)) hbound' t ht
      have hfac : 64 * (Q : ℝ) / η ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by positivity) hη'
      exact (norm_nonneg _).trans
        (hest.trans (mul_le_mul_of_nonpos_left (le_max_left _ _) hfac))
    · have hCp : 0 < ‖C‖ := norm_pos_iff.mpr hC
      have hbound' : ∀ z ∈ Metric.closedBall (α : ℂ) (d + η / (Q : ℝ)^2),
          ‖B z‖ ≤ b / ‖C‖ := by
        intro z hz
        apply (le_div_iff₀ hCp).mpr
        rw [← norm_mul]
        exact hbound z hz
      have hest := h.estimate hp (b / ‖C‖)
        (div_nonneg hb hCp.le) hbound' t ht
      rw [← le_div_iff₀ hCp, mul_div_assoc _ b ‖C‖]
      exact hest

end Projected

end TwistBand
