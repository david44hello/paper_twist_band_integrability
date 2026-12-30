-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskDivision

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem interpolation_error {α d η b : ℝ} {K Q : ℕ} (h : Scale α Q) (hk : K ≤ Q)
    (hd : d ≤ width Q) (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n)
    {B H : ℤ → ℂ → ℂ} {I χ : ℤ → ℂ}
    (hm : ∀ n ∈ J, Mode α d η Q n (B n) (H n) (I n))
    (hχ : ∀ n ∈ J, ‖χ n‖ ≤ 1) (hb : 0 ≤ b)
    (ha : ∀ n ∈ J, ∀ i : ℤ, |center n i-α| ≤ d → ‖B n (center n i)‖ ≤ b) :
    ∑ n ∈ J, ‖χ n * I n‖ ≤ (16*(K:ℝ)+1)*(2*K+1)*b := by
  classical
  let P := J.filter (fun n => pole α d n)
  have hsub : P ⊆ J := Finset.filter_subset _ _
  have hp : ∀ n ∈ P, pole α d n := by
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have hcard := subtractions h hk hd P (fun n hn => hr n (hsub hn)) hp
  calc
    ∑ n ∈ J, ‖χ n * I n‖ = ∑ n ∈ P, ‖χ n * I n‖ := by
      symm
      apply Finset.sum_subset hsub
      intro n hn hnP
      have hfree : ¬pole α d n := by
        intro hpn
        exact hnP (Finset.mem_filter.mpr ⟨hn, hpn⟩)
      rw [((hm n hn).free hfree).1, mul_zero, norm_zero]
    _ ≤ ∑ _n ∈ P, b := by
      apply Finset.sum_le_sum
      intro n hn
      have hnJ := hsub hn
      obtain ⟨i, hi⟩ := hp n hn
      rw [norm_mul, ((hm n hnJ).test i hi).1]
      calc
        ‖χ n‖ * ‖B n (center n i)‖ ≤ 1 * b :=
          mul_le_mul (hχ n hnJ) (ha n hnJ i hi) (norm_nonneg _) zero_le_one
        _ = b := one_mul b
    _ = (P.card : ℝ) * b := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (16*(K:ℝ)+1)*(2*K+1)*b :=
      mul_le_mul_of_nonneg_right hcard hb

end Disk

end TwistBand
