-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Correct
public import TwistBand.Prepare

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed

private lemma budget_pow_swap (x : ℝ) (m n : ℕ) :
    (x ^ m) ^ n = (x ^ n) ^ m := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm m n]

private lemma budget_geometric_bound (M s r : ℝ) (hr : 0 ≤ r) :
    ∃ D A : ℝ, 1 ≤ D ∧ 1 ≤ A ∧ ∀ j : ℕ, ∀ k η : ℝ,
      k / η = s * r ^ j →
      8*k/η ≤ D*A^j ∧ 4*M*k/η ≤ D*A^j ∧ stepCost M k η ≤ D*A^j := by
  let T := 10 * (100 * M ^ 4 * s ^ 2) ^ 4
  let D := max 1 (max (8 * s) (max (4 * M * s) T))
  let A := max 1 (max r (r ^ 8))
  have hD : 1 ≤ D := le_max_left _ _
  have hA : 1 ≤ A := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hd : max (8 * s) (max (4 * M * s) T) ≤ D := le_max_right _ _
  obtain ⟨hd₁, hd₂₃⟩ := max_le_iff.mp hd
  obtain ⟨hd₂, hd₃⟩ := max_le_iff.mp hd₂₃
  have ha : max r (r ^ 8) ≤ A := le_max_right _ _
  obtain ⟨ha₁, ha₂⟩ := max_le_iff.mp ha
  refine ⟨D, A, hD, hA, ?_⟩
  intro j k η hk
  have hp : r ^ j ≤ A ^ j := pow_le_pow_left₀ hr ha₁ j
  have hr8 : 0 ≤ r ^ 8 := pow_nonneg hr 8
  have hp8 : (r ^ 8) ^ j ≤ A ^ j := pow_le_pow_left₀ hr8 ha₂ j
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc, hk, ← mul_assoc]
    exact mul_le_mul hd₁ hp (pow_nonneg hr j) hD0
  · rw [mul_div_assoc, hk, ← mul_assoc]
    exact mul_le_mul hd₂ hp (pow_nonneg hr j) hD0
  · calc
      stepCost M k η = T * (r ^ 8) ^ j := by
        unfold stepCost rowCost T
        rw [mul_div_assoc, ← div_pow, hk, budget_pow_swap r 8 j]
        ring
      _ ≤ D * A ^ j :=
        mul_le_mul hd₃ hp8 (pow_nonneg hr8 j) hD0

theorem geometric_budgets {M C : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C) (B : ℕ) :
    ∃ D A : ℝ, 1 ≤ D ∧ 1 ≤ A ∧ ∀ j : ℕ,
      let η := (1/16 : ℝ)*(1/2:ℝ)^j
      let k := factor M * (C*(η⁻¹)^B)^2
      1 ≤ k ∧ 8*k/η ≤ D*A^j ∧ 4*M*k/η ≤ D*A^j ∧ stepCost M k η ≤ D*A^j := by
  let K := factor M * (C * (16 : ℝ) ^ B) ^ 2
  let q := ((2 : ℝ) ^ B) ^ 2
  have hF : 1 ≤ factor M := by
    unfold factor
    have hm₁ : 1 ≤ M + 1 := by linarith
    have hm₂ : 1 ≤ 1 + M := by linarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hm₁)) hm₂
  have hK : 1 ≤ K := by
    unfold K
    have h16 : 1 ≤ (16 : ℝ) ^ B :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)
    exact one_le_mul_of_one_le_of_one_le hF
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC h16))
  have hq : 1 ≤ q := by
    unfold q
    exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hr : 0 ≤ q * 2 :=
    mul_nonneg (zero_le_one.trans hq) (by norm_num)
  obtain ⟨D, A, hD, hA, hbound⟩ :=
    budget_geometric_bound M (K * 16) (q * 2) hr
  refine ⟨D, A, hD, hA, ?_⟩
  intro j η k
  have hη : η⁻¹ = 16 * (2 : ℝ) ^ j := by
    simp only [η, one_div, mul_inv_rev, ← inv_pow, inv_inv, mul_comm]
  have hk : k = K * q ^ j := by
    unfold k K q
    rw [hη, mul_pow (16 : ℝ) (2 ^ j) B,
      budget_pow_swap (2 : ℝ) j B,
      budget_pow_swap ((2 : ℝ) ^ B) 2 j]
    ring
  constructor
  · rw [hk]
    exact one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hq)
  · apply hbound j k η
    rw [div_eq_mul_inv, hη, hk, mul_pow q 2]
    ring

end TwistBand
