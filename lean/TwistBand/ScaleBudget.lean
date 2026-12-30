-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Ladders
public import TwistBand.JointClose
public import TwistBand.JointRestrict

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma budget_power {a b c : ℕ} (h : a + b ≤ c) :
    (2 : ℝ)^a * (1/2 : ℝ)^c ≤ (1/2 : ℝ)^b := by
  calc
    (2 : ℝ)^a * (1/2 : ℝ)^c
        ≤ (2 : ℝ)^a * (1/2 : ℝ)^(a+b) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _ = (1/2 : ℝ)^b := by
          rw [pow_add, ← mul_assoc, ← mul_pow,
            show (2 : ℝ) * (1/2) = 1 by norm_num, one_pow, one_mul]

private lemma budget_power_one {a c : ℕ} (h : a ≤ c) :
    (2 : ℝ)^a * (1/2 : ℝ)^c ≤ 1 := by
  simpa only [pow_zero] using
    (budget_power (a := a) (b := 0) (c := c) (by omega))

private lemma budget_square {C n : ℕ} (hn : 2 * C ≤ n) (hn1 : 1 ≤ n) :
    C * (n+1) ≤ n^2 := by
  calc
    C * (n+1) ≤ C * (2*n) := Nat.mul_le_mul_left C (by omega)
    _ = 2 * C * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n hn
    _ = n^2 := by ring

theorem scaled_budget (B m : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ k : ℕ, B ≤ k ∧ ∀ n : ℕ, k ≤ n →
      cost B n * tol n ≤ 1 ∧ cost B n * tol n ≤ (δ/8)*(1/2:ℝ)^n ∧
      cost B n * tol n ^ 2 ≤ tol (n+1) ∧
      ∀ s : ℝ, 0 < s → s^(m+2) < tol n → s * cost B n ≤ 1 := by
  have ht : Tendsto (fun l : ℕ => (1/2 : ℝ)^l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), x < δ/8 :=
    Iio_mem_nhds (by positivity)
  obtain ⟨l, hl⟩ := (ht.eventually he).exists
  have hB : B ≤ B * (m+2) := by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left B (show 1 ≤ m+2 by omega))
  refine ⟨2 * (B * (m+2) + 4) + l, by omega, ?_⟩
  intro n hn
  have hsq : (B * (m+2) + 4) * (n+1) ≤ n^2 :=
    budget_square (by omega) (by omega)
  rw [Nat.add_mul] at hsq
  have hBn := Nat.mul_le_mul_right (n+1) hB
  have hlinear : B * (n+1) + (2*n+1) ≤ n^2 := by omega
  have hgeom : B * (n+1) + (l+n) ≤ n^2 := by omega
  have hscale : B * (n+1) * (m+2) ≤ n^2 := by
    calc
      B * (n+1) * (m+2) = B * (m+2) * (n+1) := by ring
      _ ≤ n^2 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cost tol
    apply budget_power_one
    omega
  · calc
      cost B n * tol n ≤ (1/2 : ℝ)^(l+n) := budget_power hgeom
      _ = (1/2 : ℝ)^l * (1/2 : ℝ)^n := by rw [pow_add]
      _ ≤ (δ/8) * (1/2 : ℝ)^n :=
        mul_le_mul_of_nonneg_right hl.le (by positivity)
  · unfold cost tol
    rw [← pow_mul]
    apply budget_power
    rw [show (n+1)^2 = n^2 + (2*n+1) by ring]
    omega
  · intro s _hs hst
    have hc : 0 < cost B n := by
      unfold cost
      positivity
    have hcap : cost B n ^ (m+2) * tol n ≤ 1 := by
      unfold cost tol
      rw [← pow_mul]
      exact budget_power_one hscale
    have hsmall : (s * cost B n)^(m+2) < 1 := by
      rw [mul_pow, mul_comm]
      exact (mul_lt_mul_of_pos_left hst (pow_pos hc (m+2))).trans_le hcap
    apply le_of_not_gt
    intro h
    have hle : 1 ≤ (s * cost B n)^(m+2) := one_le_pow₀ h.le
    exact (not_lt_of_ge hle) hsmall

end Joint

end TwistBand
