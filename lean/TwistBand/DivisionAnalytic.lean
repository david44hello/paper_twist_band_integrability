-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Division

private theorem wave_periodic_int (n : ℤ) (z : ℂ) :
    wave n (z + (period : ℂ)) = wave n z := by
  have hp : Complex.I * ((n : ℝ) : ℂ) * (period : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold period
    push_cast
    ring
  unfold wave
  rw [mul_add, Complex.exp_add, hp, Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private theorem solution_periodic (f : Fn) (α : ℝ) :
    Function.Periodic (solution α f) (period : ℂ) := by
  intro z
  unfold solution
  apply tsum_congr
  intro n
  unfold term
  rw [wave_periodic_int]

open Complex in
private theorem solution_differentiableOn {f : Fn} {α d : ℝ}
    (hs : sumControl α f d) :
    DifferentiableOn ℂ (solution α f) (openStrip d) := by
  obtain ⟨b, hb, hbound⟩ := hs
  have hop : IsOpen (openStrip d) := by
    exact isOpen_lt Complex.continuous_im.abs continuous_const
  have hterm : ∀ n : ℤ, DifferentiableOn ℂ (term α f n) (openStrip d) := by
    intro n
    unfold term wave
    fun_prop
  have hle : ∀ n : ℤ, ∀ z ∈ openStrip d, ‖term α f n z‖ ≤ b n := by
    intro n z hz
    exact hbound n z (le_of_lt (show |z.im| < d from hz))
  change DifferentiableOn ℂ (fun z => ∑' n : ℤ, term α f n z) (openStrip d)
  apply differentiableOn_tsum_of_summable_norm
  all_goals
    first
    | exact hb
    | exact hop
    | exact hterm
    | exact hle
    | exact fun z hz n => hle n z hz
    | exact b

theorem solution_analytic {f : Fn} {α r d : ℝ}
    (hr : r < d) (hs : sumControl α f d) :
    AnalyticOnNhd ℂ (solution α f) (strip r) ∧
    Function.Periodic (solution α f) (period : ℂ) := by
  refine ⟨?_, solution_periodic f α⟩
  have hop : IsOpen (openStrip d) := by
    exact isOpen_lt Complex.continuous_im.abs continuous_const
  have ha : AnalyticOnNhd ℂ (solution α f) (openStrip d) :=
    (solution_differentiableOn hs).analyticOnNhd hop
  intro z hz
  exact ha z (lt_of_le_of_lt (show |z.im| ≤ r from hz) hr)

end TwistBand
