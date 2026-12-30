-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division
public import TwistBand.FourierPoly
public import TwistBand.FourierUniqueness

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Division

private lemma period_pos_row : 0 < period := by
  unfold period
  positivity

lemma continuous_row_parseval {f : Fn} {r v : ℝ}
    (h : AnalyticOnNhd ℂ f (strip r)) (hv : |v| ≤ r) :
    Continuous (row f v) := by
  let g : ℝ → ℂ := fun y => (y : ℂ) + (v : ℂ) * Complex.I
  have hg : Continuous g := by
    unfold g
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  have hx : g x ∈ strip r := by
    simpa [g, strip] using hv
  have hf : ContinuousAt f (g x) := (h _ hx).continuousAt
  change ContinuousAt (f ∘ g) x
  exact hf.comp (hg.continuousAt (x := x))

private lemma fourierCoeffOn_eq_coefficient (u : ℝ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn period_pos_row u n = coefficient u n := by
  letI : Fact (0 < period - 0) := ⟨sub_pos.mpr period_pos_row⟩
  have hw (x : ℝ) :
      AddCircle.fourier (-n) (x : AddCircle (period - 0)) • u x =
        u x * wave (-(n : ℝ)) x := by
    rw [smul_eq_mul, mul_comm, AddCircle.fourier_coe_apply]
    apply congrArg (fun z : ℂ => u x * z)
    unfold wave
    apply congrArg Complex.exp
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.pi_ne_zero
    simp only [period, sub_zero]
    push_cast
    field_simp
    <;> ring
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [hw]
  simp only [coefficient, sub_zero, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_zero, smul_eq_mul, one_div, div_eq_mul_inv, mul_one,
    one_mul, mul_comm]

theorem complex_parseval {f : Fn} {r v : ℝ} (h : AnalyticOnNhd ℂ f (strip r)) (hv : |v| ≤ r) :
    HasSum (fun n : ℤ => ‖coefficient (row f v) n‖ ^ 2) (rowPower 2 f v) := by
  have hc := continuous_row_parseval h hv
  have hmem : MemLp (row f v) 2 (volume.restrict (Ioc 0 period)) := by
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    exact ((hc.norm.pow 2).intervalIntegrable 0 period).1
  have hs := AddCircle.hasSum_sq_fourierCoeffOn (f := row f v)
    period_pos_row hmem
  simpa only [fourierCoeffOn_eq_coefficient, sub_zero, rowPower, row,
    intervalIntegral.integral_of_le period_pos_row.le, smul_eq_mul,
    one_div, div_eq_mul_inv, mul_comm] using hs

theorem row_parseval {f : Fn} {r v : ℝ} (h : StripFunction r f) (hv : |v| ≤ r) :
    HasSum (fun n : ℤ => ‖coefficient (row f v) n‖ ^ 2) (rowPower 2 f v) :=
  complex_parseval h.1 hv

theorem complex_coefficient_one {f : Fn} {v : ℝ} (n : ℤ) :
    ‖coefficient (row f v) n‖ ≤ rowPower 1 f v := by
  have hp := period_pos_row
  have hw (x : ℝ) : ‖wave (-(n : ℝ)) x‖ = 1 := by
    simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [coefficient, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  unfold rowPower
  apply div_le_div_of_nonneg_right _ hp.le
  rw [intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_of_le hp.le]
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) period, ‖row f v x * wave (-(n : ℝ)) x‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      simp only [norm_mul, hw, mul_one, pow_one, row]

theorem coefficient_one {f : Fn} {r v : ℝ} (_h : StripFunction r f) (_hv : |v| ≤ r) (n : ℤ) :
    ‖coefficient (row f v) n‖ ≤ rowPower 1 f v :=
  complex_coefficient_one n

end TwistBand
