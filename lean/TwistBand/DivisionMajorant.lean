-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Division Divisors

private lemma wave_norm_bound (t : ℝ) (z : ℂ) :
    ‖wave t z‖ ≤ Real.exp (|t| * |z.im|) := by
  rw [wave, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
    sub_zero, zero_add, zero_sub]
  simpa only [abs_mul] using neg_le_abs (t * z.im)

private lemma summable_exp_abs_int (a : ℝ) (ha : a < 0) :
    Summable (fun n : ℤ => Real.exp (|(n : ℝ)| * a)) := by
  have h : Summable (fun n : ℕ => Real.exp ((n : ℝ) * a)) := by
    simp_rw [Real.exp_nat_mul]
    exact summable_geometric_of_lt_one (Real.exp_pos a).le
      ((Real.exp_lt_exp.mpr ha).trans_eq Real.exp_zero)
  have hcast (n : ℕ) : |(n : ℝ)| = (n : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg n)
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast, hcast] using h
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, hcast] using h

private lemma exp_div_majorant (x d : ℝ) :
    Real.exp x / d ≤ (1 / 2 : ℝ) * (Real.exp x / d ^ 2 + Real.exp x) := by
  let b := Real.exp (x / 2)
  have hb : b ^ 2 = Real.exp x := by
    dsimp [b]
    rw [pow_two, ← Real.exp_add, add_halves]
  have hprod (u v : ℝ) :
      u * v ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (u - v)]
  rw [← hb]
  calc
    b ^ 2 / d = b / d * b := by ring
    _ ≤ (1 / 2 : ℝ) * ((b / d) ^ 2 + b ^ 2) := hprod (b / d) b
    _ = (1 / 2 : ℝ) * (b ^ 2 / d ^ 2 + b ^ 2) := by rw [div_pow]

private lemma term_exp_bound {f : Fn} {α r d M : ℝ} {n : ℤ} {z : ℂ}
    (hc : ‖coefficient (row f 0) n‖ ≤ M * Real.exp (-r * |(n : ℝ)|))
    (hz : z ∈ strip (r - d)) :
    ‖term α f n z‖ ≤
      M * (Real.exp (|(n : ℝ)| * (-d)) / ‖multiplier α n‖) := by
  change |z.im| ≤ r - d at hz
  have hw : ‖wave n z‖ ≤ Real.exp (|(n : ℝ)| * (r - d)) :=
    (wave_norm_bound n z).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hz (abs_nonneg _)))
  calc
    ‖term α f n z‖ =
        ‖coefficient (row f 0) n‖ / ‖multiplier α n‖ * ‖wave n z‖ := by
      rw [term, symbol, norm_mul, norm_div]
    _ ≤ (M * Real.exp (-r * |(n : ℝ)|) / ‖multiplier α n‖) *
          Real.exp (|(n : ℝ)| * (r - d)) :=
      mul_le_mul (div_le_div_of_nonneg_right hc (norm_nonneg _)) hw
        (norm_nonneg _) (div_nonneg ((norm_nonneg _).trans hc) (norm_nonneg _))
    _ = M * (Real.exp (|(n : ℝ)| * (-d)) / ‖multiplier α n‖) := by
      rw [show |(n : ℝ)| * (-d) =
        -r * |(n : ℝ)| + |(n : ℝ)| * (r - d) by ring, Real.exp_add]
      ring

theorem normal_majorant {f : Fn} {α r η : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hη : 0 < η) (hr : η/Q < r)
    (hc : ∃ M : ℝ, 0 < M ∧ ∀ n : ℤ, ‖coefficient (row f 0) n‖ ≤
       M * Real.exp (-r * |(n:ℝ)|))
    (hs : Summable (weight α Q (η/4))) :
    sumControl α f (r - η/(2*Q)) := by
  obtain ⟨M, hM, hc⟩ := hc
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let a : ℝ := -(η / (2 * (Q : ℝ)))
  have ha : a < 0 := neg_neg_of_pos (div_pos hη (by positivity))
  have hg := summable_exp_abs_int a ha
  refine ⟨fun n => (M * (1 / 2 : ℝ)) *
    (weight α Q (η / 4) n + Real.exp (|(n : ℝ)| * a)),
    (hs.add hg).mul_left _, ?_⟩
  intro n z hz
  have he : -2 * (η / 4) * |(n : ℝ)| / (Q : ℝ) = |(n : ℝ)| * a := by
    dsimp [a]
    field_simp <;> ring
  change ‖term α f n z‖ ≤ (M * (1 / 2 : ℝ)) *
    (Real.exp (-2 * (η / 4) * |(n : ℝ)| / (Q : ℝ)) /
      ‖multiplier α n‖ ^ 2 + Real.exp (|(n : ℝ)| * a))
  rw [he, mul_assoc M]
  exact (term_exp_bound (α := α) (r := r) (d := η / (2 * (Q : ℝ)))
    (hc n) hz).trans
    (mul_le_mul_of_nonneg_left
      (exp_div_majorant (|(n : ℝ)| * a) ‖multiplier α n‖) hM.le)

end TwistBand
