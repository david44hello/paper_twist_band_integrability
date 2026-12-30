-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Taylor
public import TwistBand.Frame

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private theorem periodic_deriv_of_translate {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiff ℝ 1 f) (h : ∀ x, f (x + period) = f x + c) :
    Function.Periodic (deriv f) period := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  intro x
  have hshift : HasDerivAt (fun t : ℝ => t + period) 1 x :=
    (hasDerivAt_id' x).add_const period
  have hleft : HasDerivAt (fun t => f (t + period))
      (deriv f (x + period) * 1) x :=
    (hd (x + period)).hasDerivAt.comp x hshift
  have heq : (fun t => f (t + period)) = (fun t => f t + c) :=
    funext h
  rw [heq, mul_one] at hleft
  exact hleft.unique ((hd x).hasDerivAt.add_const c)

private theorem continuous_periodic_upper_bound {f : ℝ → ℝ}
    (hf : Continuous f) (hp : Function.Periodic f period) :
    ∃ A : ℝ, ∀ y : ℝ, f y ≤ A := by
  have hT : 0 < period := by
    unfold period
    positivity
  have hb : BddAbove (f '' Icc (0 : ℝ) period) :=
    (isCompact_Icc.image hf).bddAbove
  obtain ⟨A, hA⟩ := hb
  refine ⟨A, ?_⟩
  intro y
  let n : ℤ := ⌊y / period⌋
  have hlo : (n : ℝ) * period ≤ y :=
    (le_div_iff₀ hT).mp (Int.floor_le (y / period))
  have hhi : y < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (y / period))
  have hm : y - n • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    constructor <;> linarith
  have he : f y = f (y - n • period) := by
    simpa only [sub_add_cancel] using hp.zsmul n (y - n • period)
  rw [he]
  exact hA (mem_image_of_mem f hm)

private theorem frame_bounds_at {γ V : ℝ → ℝ} {y A : ℝ}
    (hA : 1 + (‖speed V y‖ + ‖(speed V y)⁻¹‖ +
      ‖speed V y * Motion.slope γ V y‖) ≤ A) :
    ‖frame γ V y 1 0‖ ≤ A ∧ ‖frame γ V y 0 1‖ ≤ A ∧
      ∀ w : Plane, ‖Motion.inv γ V y w‖ ≤ A * ‖w‖ := by
  have hk := norm_nonneg (speed V y)
  have hi := norm_nonneg ((speed V y)⁻¹)
  have hs := norm_nonneg (speed V y * Motion.slope γ V y)
  have hA0 : 0 ≤ A := by linarith
  have hkA : ‖speed V y‖ ≤ A := by linarith
  have hiA : ‖(speed V y)⁻¹‖ ≤ A := by linarith
  have hsA : ‖speed V y * Motion.slope γ V y‖ ≤ A := by linarith
  have hsum : ‖speed V y‖ + ‖speed V y * Motion.slope γ V y‖ ≤ A := by
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [frame, Prod.norm_def, mul_one, zero_div, add_zero]
    exact max_le hkA hsA
  · simp only [frame, Prod.norm_def, mul_zero, zero_add, one_div, norm_zero]
    exact max_le hA0 hiA
  · intro w
    have hw₁ : ‖w.1‖ ≤ ‖w‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have hw₂ : ‖w.2‖ ≤ ‖w‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖w.1 / speed V y‖ ≤ A * ‖w‖
      rw [div_eq_mul_inv, norm_mul, mul_comm]
      exact mul_le_mul hiA hw₁ (norm_nonneg _) hA0
    · change ‖speed V y * (w.2 - Motion.slope γ V y * w.1)‖ ≤ A * ‖w‖
      rw [mul_sub, ← mul_assoc]
      calc
        ‖speed V y * w.2 - speed V y * Motion.slope γ V y * w.1‖
            ≤ ‖speed V y * w.2‖ + ‖speed V y * Motion.slope γ V y * w.1‖ :=
          norm_sub_le _ _
        _ = ‖speed V y‖ * ‖w.2‖ +
            ‖speed V y * Motion.slope γ V y‖ * ‖w.1‖ := by
          simp only [norm_mul]
        _ ≤ ‖speed V y‖ * ‖w‖ +
            ‖speed V y * Motion.slope γ V y‖ * ‖w‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hw₂ hk)
            (mul_le_mul_of_nonneg_left hw₁ hs)
        _ = (‖speed V y‖ + ‖speed V y * Motion.slope γ V y‖) * ‖w‖ := by
          rw [add_mul]
        _ ≤ A * ‖w‖ :=
          mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

theorem frame_bounds {γ V : ℝ → ℝ} (hp : PositiveSpeed V) (hc : ContDiff ℝ 1 γ)
    (hv : Lift V) (hg : Function.Periodic γ period) : frameBounds γ V := by
  have hspeed : Continuous (speed V) :=
    hp.1.continuous_deriv le_rfl
  have hslope : Continuous (Motion.slope γ V) :=
    (hc.continuous_deriv le_rfl).comp hp.1.continuous
  have hinv : Continuous (fun y => (speed V y)⁻¹) :=
    hspeed.inv₀ (fun y => (hp.2 y).ne')
  have hsp : Function.Periodic (speed V) period :=
    periodic_deriv_of_translate (f := V) (c := period) hp.1 hv
  have hgp : Function.Periodic (deriv γ) period :=
    periodic_deriv_of_translate (f := γ) (c := 0) hc (by
      intro y
      rw [hg y, add_zero])
  have hsl : Function.Periodic (Motion.slope γ V) period := by
    intro y
    unfold Motion.slope
    rw [hv y, hgp (V y)]
  let f : ℝ → ℝ := fun y =>
    1 + (‖speed V y‖ + ‖(speed V y)⁻¹‖ + ‖speed V y * Motion.slope γ V y‖)
  have hfc : Continuous f := by
    exact continuous_const.add
      ((hspeed.norm.add hinv.norm).add (hspeed.mul hslope).norm)
  have hfp : Function.Periodic f period := by
    intro y
    dsimp only [f]
    rw [hsp y, hsl y]
  obtain ⟨A, hA⟩ := continuous_periodic_upper_bound hfc hfp
  refine ⟨A, ?_, ?_⟩
  · refine le_trans ?_ (hA 0)
    dsimp only [f]
    exact le_add_of_nonneg_right (by positivity)
  · intro y
    exact frame_bounds_at (γ := γ) (V := V) (y := y) (hA y)

end TwistBand
