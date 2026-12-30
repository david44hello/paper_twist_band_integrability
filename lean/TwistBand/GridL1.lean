-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskDivision

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem projected_one {α d η b : ℝ} {K Q : ℕ} {t : ℂ} (h : Scale α Q) (hk : K ≤ Q)
    (hd : d ≤ width Q) (hη : 0 < η) (he : η ≤ 1) (ht : ‖t-(α:ℂ)‖ ≤ d-η/(Q:ℝ)^2)
    (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n)
    {B H : ℤ → ℂ → ℂ} {I χ : ℤ → ℂ}
    (hm : ∀ n ∈ J, Mode α d η Q n (B n) (H n) (I n))
    (hχ : ∀ n ∈ J, ‖χ n‖ ≤ 1) (hb : 0 ≤ b)
    (ha : ∀ n ∈ J, ∀ z ∈ Metric.closedBall (α:ℂ) (d+η/(Q:ℝ)^2), ‖B n z‖ ≤ b) :
    ∑ n ∈ J, ‖χ n * H n t‖^2 ≤ ((16*(K:ℝ)+1)*(2*K+2))*(64*Q/η*b)^2 := by
  classical
  have hmargin : 0 ≤ η/(Q:ℝ)^2 :=
    div_nonneg hη.le (sq_nonneg _)
  have htd : ‖t-(α:ℂ)‖ ≤ d :=
    ht.trans (sub_le_self _ hmargin)
  have hmem : t ∈ Metric.closedBall (α:ℂ) d := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact htd
  have hbig : t ∈ Metric.closedBall (α:ℂ) (d+η/(Q:ℝ)^2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact htd.trans (le_add_of_nonneg_right hmargin)
  have hcut : ∀ n ∈ J, ‖χ n * H n t‖ ≤ ‖H n t‖ := by
    intro n hn
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ n hn)
  let P := J.filter (pole α d)
  let F := J.filter (fun n => ¬pole α d n)
  have hp (n : ℤ) (hn : n ∈ P) : n ∈ J ∧ pole α d n :=
    Finset.mem_filter.mp hn
  have hf (n : ℤ) (hn : n ∈ F) : n ∈ J ∧ ¬pole α d n :=
    Finset.mem_filter.mp hn
  have hcount := subtractions h hk hd P
    (fun n hn => hr n (hp n hn).1)
    (fun n hn => (hp n hn).2)
  have hP : (∑ n ∈ P, ‖χ n * H n t‖^2) ≤
      ((16*(K:ℝ)+1)*(2*K+1))*(64*Q/η*b)^2 := by
    calc
      _ ≤ ∑ _n ∈ P, (64*Q/η*b)^2 := by
        refine Finset.sum_le_sum ?_
        intro n hn
        obtain ⟨hnJ, hpn⟩ := hp n hn
        have hest := (hm n hnJ).estimate hpn b hb (ha n hnJ) t hmem
        exact pow_le_pow_left₀ (norm_nonneg _) ((hcut n hnJ).trans hest) 2
      _ = (P.card:ℝ)*(64*Q/η*b)^2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((16*(K:ℝ)+1)*(2*K+1))*(64*Q/η*b)^2 :=
        mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
  have hsum := excluded_sum h hk hd hη he ht F
    (fun n hn => hr n (hf n hn).1)
    (fun n hn => (hf n hn).2)
  have hF : (∑ n ∈ F, ‖χ n * H n t‖^2) ≤
      b^2*((16*(K:ℝ)+1)*(64*Q/η)^2) := by
    calc
      _ ≤ ∑ n ∈ F, b^2*(‖delta n t‖^2)⁻¹ := by
        refine Finset.sum_le_sum ?_
        intro n hn
        obtain ⟨hnJ, hnp⟩ := hf n hn
        have heq := ((hm n hnJ).free hnp).2 t hmem
        refine (pow_le_pow_left₀ (norm_nonneg _) (hcut n hnJ) 2).trans ?_
        rw [heq.2, norm_div, div_pow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (ha n hnJ t hbig) 2)
          (inv_nonneg.mpr (sq_nonneg _))
      _ = b^2*(∑ n ∈ F, (‖delta n t‖^2)⁻¹) := by
        rw [Finset.mul_sum]
      _ ≤ b^2*((16*(K:ℝ)+1)*(64*Q/η)^2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  calc
    _ = (∑ n ∈ P, ‖χ n * H n t‖^2) +
        (∑ n ∈ F, ‖χ n * H n t‖^2) := by
      unfold P F
      exact (Finset.sum_filter_add_sum_filter_not J (pole α d)
        (fun n => ‖χ n * H n t‖^2)).symm
    _ ≤ ((16*(K:ℝ)+1)*(2*K+1))*(64*Q/η*b)^2 +
        b^2*((16*(K:ℝ)+1)*(64*Q/η)^2) :=
      add_le_add hP hF
    _ = ((16*(K:ℝ)+1)*(2*K+2))*(64*Q/η*b)^2 := by
      ring

end Disk

end TwistBand
