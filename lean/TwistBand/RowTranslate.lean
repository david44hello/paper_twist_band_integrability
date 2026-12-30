-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RowLoss

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Phase

private theorem periodic_row_integral (g : ℝ → ℝ) (hg : Continuous g)
    (hp : Function.Periodic g period) (b : ℝ) :
    (∫ x in (0 : ℝ)..period, g (x + b)) =
      ∫ x in (0 : ℝ)..period, g x := by
  have hi (u w : ℝ) : IntervalIntegrable g volume u w :=
    hg.intervalIntegrable u w
  have hshift : (∫ x in period..period + b, g x) =
      ∫ x in (0 : ℝ)..b, g x := by
    have he : (fun x : ℝ => g (x + period)) = g := funext hp
    calc
      _ = ∫ x in (0 : ℝ)..b, g (x + period) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add,
          add_comm b period]
      _ = _ := by rw [he]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 b) (hi b (period + b))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (period + b))
  rw [hshift, add_comm] at h₂
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  exact add_left_cancel (h₁.trans h₂.symm)

theorem row_translate {f : Fn} {r v : ℝ} (hf : ContinuousOn f (strip r))
    (hp : Function.Periodic f period) (hv : |v| ≤ r) (p : ℕ) (a : ℝ) :
    rowPower p (back a f) v = rowPower p f v := by
  let g : ℝ → ℝ := fun x =>
    ‖f ((x : ℂ) + (v : ℂ) * Complex.I)‖ ^ p
  have hg : Continuous g := by
    have hrow : Continuous (fun x : ℝ =>
        (x : ℂ) + (v : ℂ) * Complex.I) := by
      fun_prop
    have hc : Continuous (fun x : ℝ =>
        f ((x : ℂ) + (v : ℂ) * Complex.I)) := by
      apply continuousOn_univ.mp
      exact hf.comp hrow.continuousOn (by
        intro x _
        simpa [strip] using hv)
    exact hc.norm.pow p
  have hper : Function.Periodic g period := by
    intro x
    dsimp only [g]
    rw [Complex.ofReal_add, add_right_comm (x : ℂ) (period : ℂ), hp _]
  have hback (x : ℝ) :
      back a f ((x : ℂ) + (v : ℂ) * Complex.I) =
        f (((x + -a : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
    unfold back
    rw [Complex.ofReal_add, Complex.ofReal_neg, sub_eq_add_neg,
      add_right_comm]
  unfold rowPower
  simp only [hback]
  exact congrArg (fun t : ℝ => t / period)
    (periodic_row_integral g hg hper (-a))

private theorem circle_mem_strip {r d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : z ∈ strip r) (θ : ℝ) :
    z + (d : ℂ) * Complex.exp (θ * Complex.I) ∈ strip (r + d) := by
  have hn : ‖(d : ℂ) * Complex.exp (θ * Complex.I)‖ = d := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
      Complex.norm_exp]
    simp
  change |z.im| ≤ r at hz
  change |(z + (d : ℂ) * Complex.exp (θ * Complex.I)).im| ≤ r + d
  rw [Complex.add_im]
  exact (abs_add_le _ _).trans
    (add_le_add hz ((Complex.abs_im_le_norm _).trans hn.le))

open intervalIntegral in
theorem envelope_continuous {f : Fn} {r d : ℝ} (hd : 0 < d)
    (hf : ContinuousOn f (strip (r+d))) : ContinuousOn (RowLoss.envelopeC f d) (strip r) := by
  let G : strip r → ℝ → ℝ := fun z θ =>
    ‖f ((z : ℂ) + (d : ℂ) * Complex.exp (θ * Complex.I))‖
  have hG : Continuous (Function.uncurry G) := by
    let Z : strip r × ℝ → ℂ := fun x =>
      (x.1 : ℂ) + (d : ℂ) * Complex.exp (x.2 * Complex.I)
    have hZ : Continuous Z := by
      unfold Z
      fun_prop
    have hm : MapsTo Z univ (strip (r + d)) := by
      intro x _
      exact circle_mem_strip hd x.1.property x.2
    have hc : Continuous (f ∘ Z) :=
      continuousOn_univ.mp (hf.comp hZ.continuousOn hm)
    exact hc.norm
  have hs : IsClosed (strip r) :=
    isClosed_le Complex.continuous_im.abs continuous_const
  letI : LocallyCompactSpace (strip r) := hs.locallyCompactSpace
  have hI : Continuous (fun z : strip r =>
      ∫ θ in (0 : ℝ)..period, G z θ) := by
    apply continuous_parametric_intervalIntegral_of_continuous
    · exact hG
    · exact continuous_const
  rw [continuousOn_iff_continuous_restrict]
  exact Complex.continuous_ofReal.comp (hI.div_const period)

end TwistBand
