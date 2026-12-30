-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Strip

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral

private lemma wave_neg_int_periodic (n : ℤ) :
    Function.Periodic (wave (-(n : ℝ))) (period : ℂ) := by
  have he :
      Complex.exp (Complex.I * Complex.ofReal (-(n : ℝ)) * (period : ℂ)) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-n, ?_⟩
    unfold period
    push_cast
    ring
  intro z
  unfold wave
  rw [mul_add, Complex.exp_add, he, mul_one]

private lemma wave_on_row (t v x : ℝ) :
    wave t (x : ℂ) =
      wave t ((x : ℂ) + (v : ℂ) * Complex.I) *
        (Real.exp (t * v) : ℂ) := by
  have hphase :
      Complex.I * (t : ℂ) * ((v : ℂ) * Complex.I) =
        -((t * v : ℝ) : ℂ) := by
    rw [mul_comm (v : ℂ) Complex.I, mul_mul_mul_comm, Complex.I_mul_I,
      neg_one_mul, Complex.ofReal_mul]
  unfold wave
  rw [Complex.ofReal_exp, ← Complex.exp_add, mul_add, hphase,
    add_assoc, neg_add_cancel, add_zero]

private lemma horizontal_integrals_eq {r : ℝ} (hr : 0 < r)
    {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (strip r))
    (hp : Function.Periodic g (period : ℂ))
    {v : ℝ} (hv : |v| ≤ r) :
    (∫ x in (0 : ℝ)..period, g (x : ℂ)) =
      ∫ x in (0 : ℝ)..period, g ((x : ℂ) + (v : ℂ) * Complex.I) := by
  let w : ℂ := ⟨period, v⟩
  have hwr : w.re = period := rfl
  have hwi : w.im = v := rfl
  have hrect : DifferentiableOn ℂ g
      {z : ℂ | z.re ∈ uIcc (0 : ℝ) period ∧ z.im ∈ uIcc (0 : ℝ) v} := by
    apply hd.mono
    intro z hz
    change |z.im| ≤ r
    have hy : z.im ∈ uIcc (0 : ℝ) v := hz.2
    obtain ⟨hvn, hvp⟩ := abs_le.mp hv
    apply abs_le.mpr
    exact ⟨(le_min (neg_nonpos.mpr hr.le) hvn).trans hy.1,
      hy.2.trans (max_le hr.le hvp)⟩
  have hb := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (f := g) (z := (0 : ℂ)) (w := w) hrect
  have hedge (y : ℝ) :
      g ((period : ℂ) + (y : ℂ) * Complex.I) =
        g ((y : ℂ) * Complex.I) := by
    rw [add_comm, hp _]
  simp only [Complex.zero_re, Complex.zero_im, hwr, hwi,
    Complex.ofReal_zero, zero_mul, zero_add, add_zero, hedge,
    smul_eq_mul] at hb
  apply sub_eq_zero.mp
  linear_combination hb

theorem coefficient_shift_complex {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ f (strip r) ∧ Function.Periodic f (period:ℂ)) : shiftLaw f r := by
  intro v hv n
  let g : ℂ → ℂ := fun z => f z * wave (-(n : ℝ)) z
  have hd : DifferentiableOn ℂ g (strip r) := by
    intro z hz
    have hf : DifferentiableAt ℂ f z := (h.1 z hz).differentiableAt
    have hw : DifferentiableAt ℂ (wave (-(n : ℝ))) z := by
      unfold wave
      fun_prop
    exact (hf.mul hw).differentiableWithinAt
  have hp : Function.Periodic g (period : ℂ) := by
    intro z
    dsimp only [g]
    rw [h.2 z, wave_neg_int_periodic n z]
  have hi := horizontal_integrals_eq hr hd hp hv
  have hrow :
      (fun x : ℝ => row f v x * wave (-(n : ℝ)) x) =
        (fun x : ℝ => g ((x : ℂ) + (v : ℂ) * Complex.I) *
          (Real.exp (-(n : ℝ) * v) : ℂ)) := by
    funext x
    dsimp only [row, g]
    rw [wave_on_row (-(n : ℝ)) v x, mul_assoc]
  unfold coefficient
  rw [hrow, intervalIntegral.integral_mul_const, ← hi]
  simp only [row, g, Complex.ofReal_zero, zero_mul, add_zero]
  ring

theorem coefficient_shift {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (h : StripFunction r f) : shiftLaw f r :=
  coefficient_shift_complex hr ⟨h.1, h.2.1⟩

end TwistBand
