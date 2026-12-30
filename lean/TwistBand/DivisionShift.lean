-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Division

theorem multiplier_nonzero {α : ℝ} (ha : Irrational (α / period)) {n : ℤ} (hn : n ≠ 0) :
    symbol α n ≠ 0 := by
  intro h
  unfold symbol Divisors.multiplier wave at h
  rw [sub_eq_zero, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have he := congrArg Complex.im hk
  simp [Complex.mul_re, Complex.mul_im] at he
  have hprod : (n : ℝ) * α = (k : ℝ) * period := by
    unfold period
    linear_combination he
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hp : period ≠ 0 := by
    unfold period
    positivity
  apply ha
  refine ⟨(k : ℚ) / (n : ℚ), ?_⟩
  push_cast
  apply (div_eq_div_iff hn' hp).2
  rw [mul_comm α]
  exact hprod.symm

theorem inverse_shift {f : Fn} {α r : ℝ} (ha : Irrational (α / period))
    (hs : sumControl α f r) (hm : MeanZero f)
    (hinv : ∀ z ∈ strip r, (∑' n : ℤ, coefficient (row f 0) n * wave n z) = f z) :
    ∀ z ∈ strip r, solution α f (z+α) - solution α f z = f z := by
  intro z hz
  have hz' : z + (α : ℂ) ∈ strip r := by
    change |(z + (α : ℂ)).im| ≤ r
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using
      (show |z.im| ≤ r from hz)
  obtain ⟨b, hb, hbound⟩ := hs
  have hsum (w : ℂ) (hw : w ∈ strip r) :
      Summable (fun n : ℤ => term α f n w) :=
    Summable.of_norm_bounded hb (fun n => hbound n w hw)
  unfold solution
  rw [← (hsum _ hz').tsum_sub (hsum _ hz), ← hinv z hz]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    have hc : coefficient (row f 0) 0 = 0 := by
      unfold MeanZero at hm
      simp [coefficient, row, wave, hm]
    simp [term, hc]
  · have hw : wave n (z + (α : ℂ)) = wave n z * wave n α := by
      unfold wave
      rw [mul_add, Complex.exp_add]
    calc
      term α f n (z + α) - term α f n z =
          (coefficient (row f 0) n / symbol α n * symbol α n) * wave n z := by
            unfold term
            rw [hw]
            unfold symbol Divisors.multiplier
            ring
      _ = coefficient (row f 0) n * wave n z := by
            rw [div_mul_cancel₀ _ (multiplier_nonzero ha hn)]

end TwistBand
