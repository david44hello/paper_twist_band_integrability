-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PoissonCoeff
public import TwistBand.PoissonCont
public import TwistBand.PoissonOne
public import TwistBand.PoissonTwo
public import TwistBand.PoissonSeries
public import TwistBand.PoissonPositive
public import TwistBand.PoissonMod
public import TwistBand.PoissonSum
public import TwistBand.PoissonSymbol
public import TwistBand.RowParseval

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division

variable {d r v : ℝ} {F : Fn}

theorem kernel_continuous (hd : 0 < d) : Continuous (kernel d) :=
  series_continuous _ (summable_weights hd)

theorem kernel_coeff (hd : 0 < d) (n : ℤ) : coefficient (kernel d) n = weight d n :=
  series_coefficient _ (summable_weights hd) n

theorem kernel_normalized (hd : 0 < d) : coefficient (kernel d) 0 = 1 := by
  rw [kernel_coeff hd]; simp [weight]

theorem kernel_positive (hd : 0 < d) (x : ℝ) : ‖kernel d x‖ = (kernel d x).re := by
  rw [kernel_formula hd]
  apply formula_positive
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hw : ‖wave 1 x‖ = 1 := by simp [wave,Complex.norm_exp,Complex.mul_re]
  rw [hw,mul_one]
  exact Real.exp_lt_one_iff.mpr (by linarith)

theorem mod_continuous (hd : 0 < d) (m : ℤ) : Continuous (modulated d m) := by
  exact (show Continuous (fun x : ℝ => wave m x) by unfold wave; fun_prop).mul
    (kernel_continuous hd)

theorem mod_coeff (hd : 0 < d) (m n : ℤ) :
    coefficient (modulated d m) n = weight d (n-m) :=
  (shifted_symbol (m:=m) (n:=n) (kernel_continuous hd)).trans (kernel_coeff hd _)

theorem contraction {f g : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f period)
    (hg : Continuous g) (hm : (∫ y in (0:ℝ)..period, ‖g y‖) = period)
    {n : ℕ} (hn : n = 1 ∨ n = 2) : power n (conv g f) ≤ power n f := by
  rcases hn with rfl|rfl
  · exact conv_one hf hp hg hm
  · exact conv_two hf hp hg hm

theorem row_per (hp : Function.Periodic F (period:ℂ)) (v : ℝ) :
    Function.Periodic (row F v) period := by
  intro x
  simp only [row, Complex.ofReal_add,add_right_comm (x:ℂ) (period:ℂ),hp _]

theorem rows_three (hd : 0 < d) (hv : |v| ≤ r) : |v-d| ≤ r+d ∧ |v+d| ≤ r+d ∧ |v| ≤ r+d := by
  rw [abs_le] at hv
  simp only [abs_le]
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

end Poisson

end TwistBand
