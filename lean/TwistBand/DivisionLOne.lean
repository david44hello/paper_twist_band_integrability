-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Division Divisors

private def divisionDecay (α : ℝ) (Q : ℕ) (η : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-η * |(n : ℝ)| / Q) / ‖multiplier α n‖

private lemma divisionDecay_sq (α : ℝ) (Q : ℕ) (η : ℝ) (n : ℤ) :
    divisionDecay α Q η n ^ 2 = weight α Q η n := by
  unfold divisionDecay weight
  rw [div_pow, pow_two (Real.exp _), ← Real.exp_add]
  have he : -η * |(n : ℝ)| / Q + -η * |(n : ℝ)| / Q =
      -2 * η * |(n : ℝ)| / Q := by ring
  rw [he]

private lemma divisionWave_norm (n : ℤ) (z : ℂ) :
    ‖wave n z‖ = Real.exp (-(n : ℝ) * z.im) := by
  unfold wave
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma divisionTerm_norm {f : Fn} {α r η : ℝ} {Q : ℕ}
    (hshift : shiftLaw f r) (z : ℂ) (u : ℝ) (hu : |u| ≤ r) (n : ℤ)
    (he : -(n : ℝ) * u + -η * |(n : ℝ)| / Q = -(n : ℝ) * z.im) :
    ‖term α f n z‖ =
      ‖coefficient (row f u) n‖ * divisionDecay α Q η n := by
  have hcast (x : ℝ) : ‖(Real.exp x : ℂ)‖ = Real.exp x := by
    rw [Complex.ofReal_exp, Complex.norm_exp, Complex.ofReal_re]
  unfold term symbol divisionDecay
  rw [norm_mul, norm_div, divisionWave_norm, hshift u hu n, norm_mul,
    hcast, ← he, Real.exp_add]
  ring

private lemma divisionDecay_sum_le {α η M : ℝ} {Q : ℕ}
    (hs : Summable (weight α Q η))
    (hw : (∑' n : ℤ, weight α Q η n) ≤ M^2) (s : Finset ℤ) :
    ∑ n ∈ s, divisionDecay α Q η n ^ 2 ≤ M^2 := by
  simp only [divisionDecay_sq]
  have hnonneg (n : ℤ) : 0 ≤ weight α Q η n := by
    unfold weight
    exact div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact (hs.sum_le_tsum s (fun n _ => hnonneg n)).trans hw

theorem solution_absolute {f : Fn} {α r η M B : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hη : 0 < η) (hr : η/Q < r) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hmean : ∀ v : ℝ, |v| ≤ r → ∀ S : Finset ℤ,
       ∑ n ∈ S, ‖coefficient (row f v) n‖^2 ≤ B^2)
    (hshift : shiftLaw f r) (hs : Summable (weight α Q η))
    (hw : (∑' n : ℤ, weight α Q η n) ≤ M^2) :
    l1control α f (r - η/Q) (2*M*B) := by
  intro z hz s
  change |z.im| ≤ r - η / (Q : ℝ) at hz
  have hd : 0 ≤ η / (Q : ℝ) := by positivity
  obtain ⟨hzlo, hzhi⟩ := abs_le.mp hz
  have hlo : |z.im - η / (Q : ℝ)| ≤ r := by
    apply abs_le.mpr
    constructor <;> linarith only [hzlo, hzhi, hd]
  have hhi : |z.im + η / (Q : ℝ)| ≤ r := by
    apply abs_le.mpr
    constructor <;> linarith only [hzlo, hzhi, hd]
  have side : ∀ (t : Finset ℤ) (u : ℝ), |u| ≤ r →
      (∀ n ∈ t, -(n : ℝ) * u + -η * |(n : ℝ)| / Q =
        -(n : ℝ) * z.im) →
      ∑ n ∈ t, ‖term α f n z‖ ≤ M * B := by
    intro t u hu he
    have hsum : (∑ n ∈ t, ‖term α f n z‖) =
        ∑ n ∈ t, ‖coefficient (row f u) n‖ * divisionDecay α Q η n := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      exact divisionTerm_norm hshift z u hu n (he n hn)
    rw [hsum]
    apply le_of_sq_le_sq _ (mul_nonneg hm hb)
    calc
      (∑ n ∈ t, ‖coefficient (row f u) n‖ * divisionDecay α Q η n) ^ 2
          ≤ (∑ n ∈ t, ‖coefficient (row f u) n‖ ^ 2) *
            (∑ n ∈ t, divisionDecay α Q η n ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq t
          (fun n => ‖coefficient (row f u) n‖) (divisionDecay α Q η)
      _ ≤ B ^ 2 * M ^ 2 :=
        mul_le_mul (hmean u hu t) (divisionDecay_sum_le hs hw t)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = (M * B) ^ 2 := by ring
  rw [← Finset.sum_filter_add_sum_filter_not s
    (fun n : ℤ => 0 ≤ (n : ℝ)) (fun n => ‖term α f n z‖)]
  calc
    _ ≤ M * B + M * B := by
      apply add_le_add
      · apply side _ (z.im - η / Q) hlo
        intro n hn
        have hn0 : 0 ≤ (n : ℝ) := (Finset.mem_filter.mp hn).2
        rw [abs_of_nonneg hn0]
        ring
      · apply side _ (z.im + η / Q) hhi
        intro n hn
        have hn0 : ¬ (0 ≤ (n : ℝ)) := (Finset.mem_filter.mp hn).2
        rw [abs_of_neg (lt_of_not_ge hn0)]
        ring
    _ = 2 * M * B := by ring

end TwistBand
