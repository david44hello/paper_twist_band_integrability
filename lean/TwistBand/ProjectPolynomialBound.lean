-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectRow
public import TwistBand.ProjectInputConj

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}

private lemma polynomial_analytic (a : ℤ → ℂ) (N : ℕ) (r : ℝ) :
    AnalyticOnNhd ℂ (polynomial N a) (strip r) := by
  intro z _
  change AnalyticAt ℂ
    (fun y : ℂ => ∑ n ∈ support N, a n * wave n y) z
  apply Finset.analyticAt_fun_sum
  intro n _
  have hd : DifferentiableOn ℂ (fun y : ℂ => a n * wave n y) Set.univ := by
    unfold wave
    fun_prop
  exact hd.analyticOnNhd isOpen_univ z (Set.mem_univ z)

private lemma polynomial_row_coefficient (a : ℤ → ℂ) (N : ℕ) (v : ℝ) (n : ℤ) :
    coefficient (row (polynomial N a) v) n =
      (if n ∈ support N then a n else 0) * weightAt v n := by
  let c : ℤ → ℂ := fun m => if m ∈ support N then a m else 0
  have he : row (polynomial N a) v =
      (fun x : ℝ => ∑ m ∈ support N,
        c m * wave m (x + (v : ℂ) * Complex.I)) := by
    funext x
    unfold row polynomial
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [c, if_pos hm]
  have hc : n ∉ support N → c n = 0 := by
    intro hn
    simp only [c, if_neg hn]
  have hexp : -v * (n : ℝ) = -(n : ℝ) * v := by ring
  rw [he]
  simpa only [c, weightAt, hexp] using
    (coefficient_wave_sum (support N) c v n hc)

theorem parseval_poly (a : ℤ → ℂ) (N : ℕ) (v : ℝ) :
    rowPower 2 (polynomial N a) v =
      ∑ n ∈ support N, ‖a n * weightAt v n‖^2 := by
  have hp := complex_parseval (v := v)
    (polynomial_analytic a N |v|) le_rfl
  rw [← hp.tsum_eq]
  calc
    _ = ∑ n ∈ support N, ‖coefficient (row (polynomial N a) v) n‖ ^ 2 := by
      apply tsum_eq_sum
      intro n hn
      simp [polynomial_row_coefficient, hn]
    _ = ∑ n ∈ support N, ‖a n * weightAt v n‖ ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [polynomial_row_coefficient, if_pos hn]

end Projected

end TwistBand
