-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskDivision

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem projected_two {α d η b : ℝ} {K Q : ℕ} {t : ℂ} (h : Scale α Q) (hk : K ≤ Q)
    (hd : d ≤ width Q) (hη : 0 < η) (he : η ≤ 1) (ht : ‖t-(α:ℂ)‖ ≤ d-η/(Q:ℝ)^2)
    (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n)
    {B H : ℤ → ℂ → ℂ} {I χ : ℤ → ℂ}
    (hm : ∀ n ∈ J, Mode α d η Q n (B n) (H n) (I n))
    (hχ : ∀ n ∈ J, ‖χ n‖ ≤ 1) (hb : 0 ≤ b)
    (ha : ∀ n ∈ J, ∀ z ∈ Metric.closedBall (α:ℂ) (d+η/(Q:ℝ)^2), ‖B n z‖ ≤ b)
    (h2 : ∑ n ∈ J, ‖B n t‖^2 ≤ b^2) :
    ‖∑ n ∈ J, χ n * H n t‖ ≤ (16*(K:ℝ)+1)*(2*K+2)*(64*Q/η*b) := by
  classical
  have ht' : t ∈ Metric.closedBall (α : ℂ) d := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ht.trans (sub_le_self _ (by positivity))
  let P := J.filter (pole α d)
  let F := J.filter (fun n => ¬pole α d n)
  have hP : ∀ n ∈ P, n ∈ J ∧ pole α d n := by
    intro n hn
    exact Finset.mem_filter.mp hn
  have hF : ∀ n ∈ F, n ∈ J ∧ ¬pole α d n := by
    intro n hn
    exact Finset.mem_filter.mp hn
  have hcard := subtractions h hk hd P
    (fun n hn => hr n (hP n hn).1)
    (fun n hn => (hP n hn).2)
  have hpoles : ‖∑ n ∈ P, χ n * H n t‖ ≤
      (16*K+1:ℝ)*(2*K+1)*(64*Q/η*b) := by
    calc
      _ ≤ ∑ n ∈ P, ‖χ n * H n t‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ P, (64*Q/η*b) := by
        refine Finset.sum_le_sum ?_
        intro n hn
        obtain ⟨hnJ, hpn⟩ := hP n hn
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ n hnJ)).trans
          ((hm n hnJ).estimate hpn b hb (ha n hnJ) t ht')
      _ = (P.card : ℝ) * (64*Q/η*b) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hgrid := excluded_sum h hk hd hη he ht F
    (fun n hn => hr n (hF n hn).1)
    (fun n hn => (hF n hn).2)
  have hinv : (∑ n ∈ F, (‖delta n t‖^2)⁻¹) ≤
      ((16*K+1:ℝ)*(64*Q/η))^2 := by
    refine hgrid.trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [pow_two]
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))
  have h2F : ∑ n ∈ F, ‖B n t‖^2 ≤ b^2 := by
    calc
      _ ≤ ∑ n ∈ J, ‖B n t‖^2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact (hF n hn).1
        · intro n _ _
          exact sq_nonneg _
      _ ≤ _ := h2
  have heq : (∑ n ∈ F, χ n * H n t) =
      ∑ n ∈ F, χ n * B n t / delta n t := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    obtain ⟨hnJ, hfn⟩ := hF n hn
    rw [(((hm n hnJ).free hfn).2 t ht').2, mul_div_assoc]
  have hfree : ‖∑ n ∈ F, χ n * H n t‖ ≤
      ((16*K+1:ℝ)*(64*Q/η))*b := by
    rw [heq]
    exact multiplier_l2_sup F (fun n => B n t) (fun n => delta n t) χ
      ((16*K+1:ℝ)*(64*Q/η)) b (by positivity) hb hinv h2F
      (fun n hn => hχ n (hF n hn).1)
  have hsplit : (∑ n ∈ P, χ n * H n t) + (∑ n ∈ F, χ n * H n t) =
      ∑ n ∈ J, χ n * H n t := by
    exact Finset.sum_filter_add_sum_filter_not J (pole α d)
      (fun n => χ n * H n t)
  rw [← hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hpoles hfree).trans ?_)
  apply le_of_eq
  try push_cast
  ring

end Disk

end TwistBand
