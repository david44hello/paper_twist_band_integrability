-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TaylorPoint
public import TwistBand.SmoothShift
public import TwistBand.MomentAlgebra
public import TwistBand.MomentLimit
public import TwistBand.GradBound
public import TwistBand.KernelL2

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Kernel WeightedEuler

theorem pointwise_moment {K u f : ℝ → ℝ} {L M : ℝ} (y : ℝ)
    (hk : Moments K) (hu : ContDiff ℝ 1 u) (hl : boundedSpeed u L)
    (hf : ContDiff ℝ 1 f) (hd : DifferentiableAt ℝ (deriv f) (u y))
    (hm : majorant f (u y) M) (hdu : ∀ y, |deriv u y| ≤ L) :
    Tendsto (fun s => commutator K u f s y / s^2) (𝓝[>] 0) (𝓝 0) ∧
    ∀ s : ℝ, 0 < s →
      |commutator K u f s y| ≤ M * L^2 * (mass2 K + (mass1 K)^2) * s^2 ∧
      |grad K u f s y| ≤ M*L^2*mass1 K*(1+mass0 K)*s := by
  obtain ⟨hi,hshift,hshift0⟩ := smooth_shift hk hu.continuous hl y
    (hu.differentiable one_ne_zero y)
  have hb := tangent_bound (hf.differentiable one_ne_zero) hm
  have hr (s : ℝ) := moment_remainder s y hk hu.continuous hl hf.continuous hm hb (hi s) (hshift s)
  constructor
  · have ha := quadratic_moment_limit y hk hu hl hf hd hm hb (tangent_limit hf (u y) hd)
    have hz := tangent_limit hf (u y) hd (fun s => smooth K u s y - u y) 0 hshift0
    simp only [add_sub_cancel, add_sub_cancel_left, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_div] at hz
    have hsub := ha.sub hz
    rw [sub_zero] at hsub
    apply hsub.congr'
    exact Eventually.of_forall fun s => by dsimp; rw [(hr s).1, sub_div]
  · intro s hs
    exact ⟨(hr s).2, by simpa only [abs_of_pos hs] using gradient_bound s y hk hu hl hf hm hdu (hshift s)⟩

/-- The zero first and second moments give the two different orders in the
successor estimates. Expansion at the original point u(y) gives one majorant
independent of the scale. -/
theorem successor_error {K u f : ℝ → ℝ} {L α : ℝ}
    (hk : Moments K) (hu : ContDiff ℝ 1 u) (hl : boundedSpeed u L)
    (hf : ContDiff ℝ 1 f) (hdu : ∀ y, |deriv u y| ≤ L)
    (hs : slopeControl u f)
    (hsmooth : ∀ s : ℝ, 0 < s → ContDiff ℝ 1 (smooth K u s))
    (hcomm : ∀ s : ℝ, δ f (smooth K u s) α = commutator K u f s ∧
      deriv (δ f (smooth K u s) α) = grad K u f s) :
    realSuccessor f (smooth K u) α := by
  obtain ⟨M,hm,he⟩ := hs
  let A := L^2 * (mass2 K + (mass1 K)^2)
  let B := L^2 * mass1 K * (1+mass0 K)
  let C := max 1 (max A B)
  have hc : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  apply integrated_commutator hc hsmooth hf M hm
  filter_upwards [he] with y hy
  obtain ⟨hlim,hb⟩ := pointwise_moment y hk hu hl hf hy.2 hy.1 hdu
  constructor
  · apply hlim.congr'
    exact Eventually.of_forall fun s => by dsimp; rw [(hcomm s).1]
  intro s hp
  rw [(hcomm s).2, (hcomm s).1]
  obtain ⟨hδ,hg⟩ := hb s hp
  refine ⟨hδ.trans ?_, hg.trans ?_⟩
  · rw [mul_assoc (M y) (L^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_max_left A B).trans (le_max_right 1 _)) hy.1.1) (sq_nonneg _)
  · simp only [mul_assoc] at hg ⊢
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_max_right A B).trans (le_max_right 1 _)) hy.1.1) hp.le
    simpa only [B, C, mul_assoc] using h

end TwistBand
