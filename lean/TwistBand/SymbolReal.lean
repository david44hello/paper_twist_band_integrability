-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Symbol

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral
open scoped FourierTransform ComplexConjugate

private lemma integral_real_of_neg_conj (f : ℝ → ℂ)
    (hf : ∀ x : ℝ, f (-x) = conj (f x)) :
    (∫ x, f x) = Complex.ofReal (∫ x, f x).re := by
  have hc : conj (∫ x, f x) = ∫ x, f x := by
    rw [← integral_conj]
    simp_rw [← hf]
    apply integral_neg_eq_self
  have hi := congrArg Complex.im hc
  simp only [Complex.conj_im] at hi
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    linarith

theorem kernel_real {χ : ℝ → ℝ} (h : Symbol χ) (a : ℝ) :
    rowKernel χ 0 a = Complex.ofReal (realKernel χ a) := by
  have hneg (x : ℝ) : symbolAt χ 0 (-x) = symbolAt χ 0 x := by
    unfold symbolAt
    rw [mul_neg, h.even (-period * x)]
    simp
  have hreal (x : ℝ) : conj (symbolAt χ 0 x) = symbolAt χ 0 x := by
    simp [symbolAt]
  have htwo : conj (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  unfold realKernel rowKernel
  rw [Real.fourierInv_eq]
  apply integral_real_of_neg_conj
  intro x
  simp [hneg, hreal, htwo, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    ← Complex.exp_conj, inner_neg_left, inner_neg_right]

end TwistBand
