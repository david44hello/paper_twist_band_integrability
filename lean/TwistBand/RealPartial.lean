-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Strip

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff Row
open scoped ComplexConjugate

private lemma partial_supported_neg {r : ℝ} {n : ℤ}
    (hn : n ∈ supported r) : -n ∈ supported r := by
  simp only [supported, Finset.mem_Icc] at hn ⊢
  omega

private lemma partial_supported_bound {s : ℝ} (hs : 0 < s) {n : ℤ}
    (hn : n ∈ supported (s / 16)) : |(n : ℝ)| * s ≤ 16 := by
  have hn' : |n| ≤ ⌊(s / 16)⁻¹⌋ :=
    abs_le.mpr (Finset.mem_Icc.mp hn)
  have hn'' : |(n : ℝ)| ≤ (⌊(s / 16)⁻¹⌋ : ℤ) := by
    exact_mod_cast hn'
  have hb := hn''.trans (Int.floor_le ((s / 16)⁻¹))
  rw [inv_div] at hb
  exact (le_div_iff₀ hs).mp hb

private lemma partial_wave_conj (t x : ℝ) :
    conj (wave t x) = wave (-t) x := by
  have he (z : ℂ) : conj (Complex.exp z) = Complex.exp (conj z) := by
    simp only [Complex.exp_conj]
  simp only [wave, he, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

private lemma partial_integral_conj (g : ℝ → ℂ) :
    conj (∫ x in (0 : ℝ)..period, g x) =
      ∫ x in (0 : ℝ)..period, conj (g x) := by
  simp only [intervalIntegral, map_sub, integral_conj]

private lemma partial_coefficient_conj (f : ℂ → ℂ)
    (hr : ∀ x : ℝ, conj (f x) = f x) (n : ℤ) :
    conj (coefficient (row f 0) n) = coefficient (row f 0) (-n) := by
  have hrow (x : ℝ) : conj (row f 0 x) = row f 0 x := by
    simpa [row] using hr x
  unfold coefficient
  rw [map_div₀, Complex.conj_ofReal, partial_integral_conj]
  simp only [map_mul, hrow, partial_wave_conj, Int.cast_neg]

private lemma partialPoly_conj_axis (f : ℂ → ℂ) (s : ℝ)
    (hr : ∀ x : ℝ, conj (f x) = f x) (x : ℝ) :
    conj (partialPoly f s x) = partialPoly f s x := by
  unfold partialPoly
  rw [map_sum]
  refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
  · intro n hn
    exact partial_supported_neg hn
  · intro n _ m _ h
    exact neg_inj.mp h
  · intro n hn
    exact ⟨-n, partial_supported_neg hn, neg_neg n⟩
  · intro n _
    simp only [map_mul, partial_coefficient_conj f hr,
      partial_wave_conj, Int.cast_neg]

private lemma partial_real_of_conj (z : ℂ) (hz : conj z = z) :
    z = Complex.ofReal z.re := by
  have hi := congrArg Complex.im hz
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith

private lemma partial_wave_period (n : ℤ) (x : ℝ) :
    wave n ((x + period : ℝ) : ℂ) = wave n x := by
  have hp : Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (period : ℂ)) = 1 := by
    rw [show Complex.I * ((n : ℝ) : ℂ) * (period : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          unfold period
          push_cast
          <;> ring]
    rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  unfold wave
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, hp, mul_one]

private lemma partialPoly_continuous (f : ℂ → ℂ) (s : ℝ) :
    Continuous (partialPoly f s) := by
  unfold partialPoly wave
  fun_prop

private lemma partialPoly_trace_periodic (f : ℂ → ℂ) (s : ℝ) :
    Function.Periodic (trace (partialPoly f s)) period := by
  intro x
  simp only [trace, partialPoly, partial_wave_period]

theorem partialPoly_trig {s : ℝ} (hs : 0 < s) (f : ℂ → ℂ)
    (hr : ∀ x : ℝ, conj (f x) = f x) :
    trig s 16 (partialPoly f s) ∧ (∀ x : ℝ, partialPoly f s x =
      Complex.ofReal (trace (partialPoly f s) x)) ∧ admissibleInput (trace (partialPoly f s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨supported (s / 16), coefficient (row f 0), ?_, ?_⟩
    · intro n hn
      exact partial_supported_bound hs hn
    · intro y
      simp only [partialPoly, wave, Complex.ofReal_intCast]
  · intro x
    exact partial_real_of_conj _ (partialPoly_conj_axis f s hr x)
  · exact Complex.continuous_re.comp
      ((partialPoly_continuous f s).comp Complex.continuous_ofReal)
  · exact partialPoly_trace_periodic f s

end TwistBand
