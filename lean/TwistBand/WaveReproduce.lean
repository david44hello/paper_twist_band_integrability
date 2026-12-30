-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff Row

private lemma integrable_mul_wave {k : ℝ → ℂ}
    (hk : MeasureTheory.Integrable k) (t : ℝ) :
    MeasureTheory.Integrable (fun a : ℝ => k a * wave t a) := by
  have hc : Continuous (fun a : ℝ => wave t a) := by
    unfold wave
    fun_prop
  refine hk.mono (hk.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with a
  simp [norm_mul, wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma wave_shift_real (t x r a : ℝ) :
    wave t (Complex.ofReal (x + r * a)) =
      wave t x * wave (r * t) a := by
  unfold wave
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  ring

private lemma wave_row_factor (t : ℝ) (z : ℂ) :
    wave t z.re * Complex.ofReal (Real.exp (-z.im * t)) = wave t z := by
  unfold wave
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  apply congrArg Complex.exp
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma reproduce_wave_factor {χ K g} (h : KernelData χ K g)
    {r : ℝ} (hr : 0 < r) (z : ℂ) (t : ℝ) (ht : |r * t| ≤ 1 / 2) :
    wave t z.re * (∫ a : ℝ, K (z.im / r) a * wave (r * t) a) =
      wave t z := by
  have he : -(z.im / r) * (r * t) = -z.im * t := by
    field_simp <;> ring
  rw [h.transform, h.flat _ ht, one_mul, he]
  exact wave_row_factor t z

theorem reproduces_trig {χ K g} (h : KernelData χ K g) {s : ℝ} (hs : 0 < s)
    {p : ℂ → ℂ} (ht : trig s 16 p) (hr : ∀ x : ℝ, p x = Complex.ofReal (trace p x)) :
    convolve K (s/32) (trace p) = p := by
  obtain ⟨S, c, hc, hp⟩ := ht
  have hpoly (y : ℂ) : p y = ∑ n ∈ S, c n * wave (n : ℝ) y := by
    simpa [wave] using hp y
  funext z
  let r : ℝ := s / 32
  have hrpos : 0 < r := by
    dsimp [r]
    positivity
  let F : ℤ → ℝ → ℂ := fun n a =>
    (c n * wave (n : ℝ) z.re) *
      (K (z.im / r) a * wave (r * (n : ℝ)) a)
  have hF (n : ℤ) : MeasureTheory.Integrable (F n) := by
    exact (integrable_mul_wave (h.integrable (z.im / r))
      (r * (n : ℝ))).const_mul (c n * wave (n : ℝ) z.re)
  have heq (a : ℝ) :
      K (z.im / r) a * Complex.ofReal (trace p (z.re + r * a)) =
        ∑ n ∈ S, F n a := by
    rw [← hr, hpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    dsimp only [F]
    rw [wave_shift_real]
    ring
  change (∫ a : ℝ, K (z.im / r) a *
    Complex.ofReal (trace p (z.re + r * a))) = p z
  calc
    _ = ∫ a : ℝ, ∑ n ∈ S, F n a := by
      exact integral_congr_ae (Filter.Eventually.of_forall heq)
    _ = ∑ n ∈ S, ∫ a : ℝ, F n a := by
      apply integral_finsetSum
      exact fun n _ => hF n
    _ = p z := by
      rw [hpoly z]
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hband : |r * (n : ℝ)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hrpos]
        dsimp [r]
        linarith only [hc n hn]
      dsimp only [F]
      rw [integral_const_mul, mul_assoc,
        reproduce_wave_factor h hrpos z (n : ℝ) hband]

end TwistBand
