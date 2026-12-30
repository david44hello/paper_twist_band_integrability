-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Maximal
public import TwistBand.SobolevTransport

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Kernel

private theorem convolution_periodic_bound {g : ℝ → ℝ}
    (hg : Continuous g) (hp : Function.Periodic g period) :
    ∃ C : ℝ, ∀ x : ℝ, ‖g x‖ ≤ C := by
  have hP : 0 < period := by
    unfold period
    positivity
  have hcpt : IsCompact (Icc (0 : ℝ) period) := isCompact_Icc
  obtain ⟨C, hC⟩ := (hcpt.image hg.norm).bddAbove
  refine ⟨C, fun x => ?_⟩
  let n : ℤ := ⌊x / period⌋
  have h₁ : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hP).mp (Int.floor_le (x / period))
  have h₂ : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / period))
  have hx : x - n • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    constructor <;> linarith
  have he : g (x - n • period) = g x := by
    have h := (hp.zsmul n) (x - n • period)
    rw [sub_add_cancel] at h
    exact h.symm
  rw [← he]
  exact hC (mem_image_of_mem (fun t => ‖g t‖) hx)

private theorem convolution_shift_deriv {v : ℝ → ℝ}
    (hv : Differentiable ℝ v) (c x : ℝ) :
    HasDerivAt (fun t => v (t + c)) (deriv v (x + c)) x := by
  have h : HasDerivAt (fun t : ℝ => t + c) 1 x :=
    (hasDerivAt_id' x).add_const c
  simpa only [Function.comp_def, mul_one, one_mul] using
    (hv (x + c)).hasDerivAt.comp x h

private theorem convolution_deriv_periodic {v : ℝ → ℝ}
    (hv : Differentiable ℝ v) (hl : Lift v) :
    Function.Periodic (deriv v) period := by
  intro x
  have h := convolution_shift_deriv hv period x
  have he : (fun t => v (t + period)) = (fun t => v t + period) :=
    funext hl
  rw [he] at h
  exact h.unique ((hv x).hasDerivAt.add_const period)

private theorem convolution_integrable {K v : ℝ → ℝ}
    (hK : Moments K) (hv : Continuous v) (hl : Lift v) (s y : ℝ) :
    MeasureTheory.Integrable (fun a => K a * v (y + s * a)) := by
  have hp : Function.Periodic (fun t => v t - t) period := by
    intro t
    change v (t + period) - (t + period) = v t - t
    rw [hl t]
    ring
  obtain ⟨C, hC⟩ := convolution_periodic_bound (hv.sub continuous_id) hp
  have hmaj : MeasureTheory.Integrable
      (fun a => ‖K a‖ * (C + ‖y‖) + ‖K a * a‖ * ‖s‖) :=
    (hK.int0.norm.mul_const (C + ‖y‖)).add (hK.int1.norm.mul_const ‖s‖)
  have hc : Continuous (fun a => K a * v (y + s * a)) :=
    hK.cont.mul
      (hv.comp (continuous_const.add (continuous_const.mul continuous_id)))
  refine hmaj.mono' hc.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  have hb : ‖v (y + s * a)‖ ≤ C + (‖y‖ + ‖s * a‖) := by
    calc
      ‖v (y + s * a)‖ =
          ‖(v (y + s * a) - (y + s * a)) + (y + s * a)‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖v (y + s * a) - (y + s * a)‖ + ‖y + s * a‖ :=
        norm_add_le _ _
      _ ≤ C + (‖y‖ + ‖s * a‖) :=
        add_le_add (hC (y + s * a)) (norm_add_le _ _)
  calc
    ‖K a * v (y + s * a)‖ = ‖K a‖ * ‖v (y + s * a)‖ := norm_mul _ _
    _ ≤ ‖K a‖ * (C + (‖y‖ + ‖s * a‖)) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖K a‖ * (C + ‖y‖) + ‖K a * a‖ * ‖s‖ := by
      rw [norm_mul s a, norm_mul (K a) a]
      ring

theorem convolution_derivative {K v : ℝ → ℝ} (hK : Moments K) (hv : ContDiff ℝ 1 v)
    (hl : Lift v) (s y : ℝ) :
    HasDerivAt (smooth K v s) (∫ a, K a * deriv v (y+s*a)) y := by
  have hd : Differentiable ℝ v := hv.differentiable (by simp)
  have hdc : Continuous (deriv v) := hv.continuous_deriv le_rfl
  obtain ⟨B, hB⟩ :=
    convolution_periodic_bound hdc (convolution_deriv_periodic hd hl)
  have hF (x : ℝ) : Continuous (fun a => K a * v (x + s * a)) :=
    hK.cont.mul
      (hv.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hF' : Continuous (fun a => K a * deriv v (y + s * a)) :=
    hK.cont.mul
      (hdc.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hint := convolution_integrable hK hv.continuous hl s y
  have hbound : MeasureTheory.Integrable (fun a => ‖K a‖ * B) :=
    hK.int0.norm.mul_const B
  have hle (a x : ℝ) : ‖K a * deriv v (x + s * a)‖ ≤ ‖K a‖ * B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hdiff (a x : ℝ) :
      HasDerivAt (fun z => K a * v (z + s * a))
        (K a * deriv v (x + s * a)) x :=
    (convolution_shift_deriv hd (s * a) x).const_mul (K a)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ))
    (F := fun x a : ℝ => K a * v (x + s * a))
    (F' := fun x a : ℝ => K a * deriv v (x + s * a))
    (bound := fun a => ‖K a‖ * B)
    (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 y)
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    hint
    hF'.aestronglyMeasurable
    (ae_of_all _ fun a x _ => hle a x)
    hbound
    (ae_of_all _ fun a x _ => hdiff a x)
  exact h.2

theorem convolution_gradient {K f u : ℝ → ℝ} (hK : Moments K) (hu : ContDiff ℝ 1 u)
    (hl : Lift u) (hf : ContDiff ℝ 1 f) (hfl : Lift f) (α : ℝ)
    (he : ∀ y, f (u y) = u (y+α)) (s : ℝ) :
    WeightedEuler.δ f (smooth K u s) α = commutator K u f s ∧
    deriv (WeightedEuler.δ f (smooth K u s) α) = grad K u f s := by
  have hshift (y : ℝ) : smooth K u s (y + α) = smooth K (f ∘ u) s y := by
    unfold smooth
    apply integral_congr_ae
    refine ae_of_all _ fun a => ?_
    simp only [Function.comp_apply, he, add_right_comm y α (s * a)]
  have hδ : WeightedEuler.δ f (smooth K u s) α = commutator K u f s := by
    funext y
    change smooth K u s (y + α) - f (smooth K u s y) =
      smooth K (f ∘ u) s y - f (smooth K u s y)
    rw [hshift]
  refine ⟨hδ, ?_⟩
  rw [hδ]
  have hfu : Lift (f ∘ u) := by
    intro t
    change f (u (t + period)) = f (u t) + period
    rw [hl t, hfl (u t)]
  have hdu : Differentiable ℝ u := hu.differentiable (by simp)
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hchain (x : ℝ) :
      deriv (f ∘ u) x = deriv u x * deriv f (u x) := by
    rw [mul_comm]
    exact ((hdf (u x)).hasDerivAt.comp x (hdu x).hasDerivAt).deriv
  funext y
  have h₁ := convolution_derivative hK (hf.comp hu) hfu s y
  simp only [hchain] at h₁
  have h₂ := (hdf (smooth K u s y)).hasDerivAt.comp y
    (convolution_derivative hK hu hl s y)
  exact (h₁.sub h₂).deriv

end TwistBand
