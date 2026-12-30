-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Division Divisors

theorem solution_squared {f : Fn} {α r η M B : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hη : 0 < η) (hr : η/Q < r) (hb : 0 ≤ B)
    (hmean : ∀ v : ℝ, |v| ≤ r → ∀ n : ℤ, ‖coefficient (row f v) n‖ ≤ B)
    (hshift : shiftLaw f r) (hs : Summable (weight α Q η))
    (hw : (∑' n : ℤ, weight α Q η n) ≤ M^2) :
    l2control α f (r - η/Q) (M*B) := by
  intro v hv s
  have hd : 0 ≤ η / (Q : ℝ) := by positivity
  have hvr : |v| ≤ r := hv.trans (sub_le_self _ hd)
  have hcoeff (n : ℤ) :
      ‖coefficient (row f v) n‖ ≤
        B * Real.exp (-|(n : ℝ)| * (η / Q)) := by
    obtain ⟨u, hu, he⟩ : ∃ u : ℝ, |u| ≤ r ∧
        -(n : ℝ) * v =
          -(n : ℝ) * u + (-|(n : ℝ)| * (η / Q)) := by
      have hv' := abs_le.mp hv
      by_cases hn : 0 ≤ (n : ℝ)
      · refine ⟨v - η / Q, ?_, ?_⟩
        · apply abs_le.mpr
          constructor <;> linarith [hv'.1, hv'.2]
        · rw [abs_of_nonneg hn]
          ring
      · refine ⟨v + η / Q, ?_, ?_⟩
        · apply abs_le.mpr
          constructor <;> linarith [hv'.1, hv'.2]
        · rw [abs_of_neg (lt_of_not_ge hn)]
          ring
    have hfactor : coefficient (row f v) n =
        coefficient (row f u) n *
          (Real.exp (-|(n : ℝ)| * (η / Q)) : ℂ) := by
      rw [hshift v hvr n, hshift u hu n, he, Real.exp_add,
        Complex.ofReal_mul, mul_assoc]
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hmean u hu n) (Real.exp_pos _).le
  have hpoint (n : ℤ) :
      ‖coefficient (row f v) n / symbol α n‖ ^ 2 ≤
        weight α Q η n * B ^ 2 := by
    have he : Real.exp (-|(n : ℝ)| * (η / Q)) ^ 2 =
        Real.exp (-2 * η * |(n : ℝ)| / Q) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [norm_div, div_pow]
    calc
      _ ≤ (B * Real.exp (-|(n : ℝ)| * (η / Q))) ^ 2 /
          ‖symbol α n‖ ^ 2 :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hcoeff n) 2)
          (sq_nonneg _)
      _ = weight α Q η n * B ^ 2 := by
        rw [mul_pow, he]
        unfold weight symbol
        ring
  have hnonneg (n : ℤ) : 0 ≤ weight α Q η n := by
    unfold weight
    positivity
  calc
    _ ≤ ∑ n ∈ s, weight α Q η n * B ^ 2 :=
      Finset.sum_le_sum (fun n _ => hpoint n)
    _ = (∑ n ∈ s, weight α Q η n) * B ^ 2 := by
      rw [Finset.sum_mul]
    _ ≤ M ^ 2 * B ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (hs.sum_le_tsum s (fun n _ => hnonneg n)).trans hw
    _ = (M * B) ^ 2 := (mul_pow M B 2).symm

end TwistBand
