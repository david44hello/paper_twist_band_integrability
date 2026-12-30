-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Division
open scoped ComplexConjugate

private lemma wave_neg_conj (t : ℝ) (z : ℂ) :
    wave (-t) (conj z) = conj (wave t z) := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul]

private lemma wave_neg_real (t x : ℝ) :
    wave (-t) x = conj (wave t x) := by
  simpa only [Complex.conj_ofReal] using wave_neg_conj t (x : ℂ)

private lemma coefficient_neg_of_real (g : ℝ → ℂ)
    (hg : ∀ x : ℝ, conj (g x) = g x) (n : ℤ) :
    coefficient g (-n) = conj (coefficient g n) := by
  have hint :
      (fun x : ℝ => g x * wave (-((-n : ℤ) : ℝ)) x) =
        (fun x : ℝ => conj (g x * wave (-(n : ℝ)) x)) := by
    funext x
    rw [map_mul, hg x, ← wave_neg_real, Int.cast_neg]
  unfold coefficient
  rw [hint, map_div₀, Complex.conj_ofReal]
  simp only [intervalIntegral, map_sub, integral_conj]

private lemma symbol_neg_conj (α : ℝ) (n : ℤ) :
    symbol α (-n) = conj (symbol α n) := by
  unfold symbol Divisors.multiplier
  rw [Int.cast_neg, wave_neg_real, map_sub, map_one]

private lemma term_neg_conj {f : Fn} {r : ℝ}
    (hr : 0 ≤ r) (hf : StripFunction r f) (α : ℝ) (n : ℤ) (z : ℂ) :
    term α f (-n) (conj z) = conj (term α f n z) := by
  have hrow : ∀ x : ℝ, conj (row f 0 x) = row f 0 x := by
    intro x
    have hx : (x : ℂ) ∈ strip r := by
      simpa only [strip, mem_setOf_eq, Complex.ofReal_im, abs_zero] using hr
    simpa [row] using (hf.2.2 (x : ℂ) hx).symm
  unfold term
  rw [coefficient_neg_of_real (row f 0) hrow n, symbol_neg_conj,
    Int.cast_neg, wave_neg_conj, map_mul, map_div₀]

private lemma hasSum_conj_int (g : ℤ → ℂ) (a : ℂ) (h : HasSum g a) :
    HasSum (fun n => conj (g n)) (conj a) := by
  have hc : Continuous (fun w : ℂ => conj w) := continuous_star
  change Tendsto (fun s : Finset ℤ => ∑ n ∈ s, g n) atTop (𝓝 a) at h
  change Tendsto (fun s : Finset ℤ => ∑ n ∈ s, conj (g n)) atTop (𝓝 (conj a))
  simpa only [Function.comp_def, map_sum] using (hc.tendsto a).comp h

private lemma tsum_conj_int (g : ℤ → ℂ) :
    (∑' n : ℤ, conj (g n)) = conj (∑' n : ℤ, g n) := by
  by_cases hg : Summable g
  · exact (hasSum_conj_int g _ hg.hasSum).tsum_eq
  · have hng : ¬ Summable (fun n => conj (g n)) := by
      intro h
      apply hg
      simpa using (hasSum_conj_int (fun n => conj (g n)) _ h.hasSum).summable
    rw [tsum_eq_zero_of_not_summable hng, tsum_eq_zero_of_not_summable hg, map_zero]

theorem solution_symmetry {f : Fn} {α r : ℝ}
    (hr : 0 ≤ r) (hf : StripFunction r f) :
    ∀ z : ℂ, solution α f (conj z) = conj (solution α f z) := by
  intro z
  unfold solution
  calc
    (∑' n : ℤ, term α f n (conj z)) =
        ∑' n : ℤ, term α f (-n) (conj z) :=
      ((Equiv.neg ℤ).tsum_eq (fun n : ℤ => term α f n (conj z))).symm
    _ = ∑' n : ℤ, conj (term α f n z) := by
      apply tsum_congr
      intro n
      exact term_neg_conj hr hf α n z
    _ = conj (∑' n : ℤ, term α f n z) :=
      tsum_conj_int (fun n => term α f n z)

end TwistBand
