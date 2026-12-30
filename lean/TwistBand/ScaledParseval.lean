-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma multiplier_norm_le (x y z : ℂ) (hx : ‖x‖ ≤ 1) :
    ‖x * y / z‖ ≤ ‖z‖⁻¹ * ‖y‖ := by
  rw [norm_div, norm_mul, div_eq_mul_inv, mul_comm (‖x‖ * ‖y‖)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg z))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg y)

theorem multiplier_l1_l2 {ι : Type*} (s : Finset ι) (b m χ : ι → ℂ) (K L : ℝ)
    (hK : ∑ i ∈ s, (‖m i‖ ^ 2)⁻¹ ≤ K^2) (hL : ∀ i ∈ s, ‖b i‖ ≤ L)
    (hχ : ∀ i ∈ s, ‖χ i‖ ≤ 1) :
    ∑ i ∈ s, ‖χ i * b i / m i‖^2 ≤ (K*L)^2 := by
  calc
    _ ≤ ∑ i ∈ s, (‖m i‖ ^ 2)⁻¹ * L^2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h : ‖χ i * b i / m i‖ ≤ ‖m i‖⁻¹ * L :=
        (multiplier_norm_le (χ i) (b i) (m i) (hχ i hi)).trans
          (mul_le_mul_of_nonneg_left (hL i hi)
            (inv_nonneg.mpr (norm_nonneg (m i))))
      simpa only [mul_pow, inv_pow] using
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ (K*L)^2 := by
      rw [← Finset.sum_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right hK (sq_nonneg L)

theorem multiplier_l2_sup {ι : Type*} (s : Finset ι) (b m χ : ι → ℂ) (K L : ℝ)
    (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hK : ∑ i ∈ s, (‖m i‖ ^ 2)⁻¹ ≤ K^2) (hL : ∑ i ∈ s, ‖b i‖^2 ≤ L^2)
    (hχ : ∀ i ∈ s, ‖χ i‖ ≤ 1) :
    ‖∑ i ∈ s, χ i * b i / m i‖ ≤ K*L := by
  have hsum : ‖∑ i ∈ s, χ i * b i / m i‖ ≤
      ∑ i ∈ s, ‖m i‖⁻¹ * ‖b i‖ := by
    refine (norm_sum_le s (fun i => χ i * b i / m i)).trans ?_
    exact Finset.sum_le_sum fun i hi =>
      multiplier_norm_le (χ i) (b i) (m i) (hχ i hi)
  refine le_of_sq_le_sq ?_ (mul_nonneg hk hl)
  calc
    _ ≤ (∑ i ∈ s, ‖m i‖⁻¹ * ‖b i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ (∑ i ∈ s, (‖m i‖⁻¹)^2) * (∑ i ∈ s, ‖b i‖^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖m i‖⁻¹) (fun i => ‖b i‖)
    _ ≤ (K*L)^2 := by
      simp only [inv_pow, mul_pow]
      exact mul_le_mul hK hL
        (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg K)

end TwistBand
