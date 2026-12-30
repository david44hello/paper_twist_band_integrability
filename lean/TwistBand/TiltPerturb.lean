-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltUpdate
public import TwistBand.SlabLift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}
theorem variation_on_strip {ν : ℝ} (h : Regular α (r+2*δ) d ν A)
    (hb : bounded α (r+2*δ) d ν A M)
    (hd : 0 < δ) {y u : ℂ} (hy : (y,t) ∈ box α r d ν)
    (hu : ‖u‖ ≤ δ) : ‖A (y+u) t-A y t‖ ≤ M/δ*‖u‖ := by
  let s := r - ν * |t.im|
  have hy₀ : y ∈ strip s := by
    change |y.im| ≤ r - ν * |t.im|
    exact le_sub_iff_add_le.mpr hy.1
  have hy₁ : y ∈ strip (s + δ) := by
    change |y.im| ≤ s + δ
    exact le_trans (show |y.im| ≤ s from hy₀) (le_add_of_nonneg_right hd.le)
  have hy₂ : y + u ∈ strip (s + δ) := by
    have hball : y + u ∈ Metric.closedBall y δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hu
    exact phase_closedBall_subset hy₀ hball
  have hbox : ∀ z ∈ strip (s + δ + δ), (z,t) ∈ box α (r+2*δ) d ν := by
    intro z hz
    refine ⟨?_, hy.2⟩
    change |z.im| + ν * |t.im| ≤ r + 2 * δ
    change |z.im| ≤ r - ν * |t.im| + δ + δ at hz
    linarith only [hz]
  have ha : AnalyticOnNhd ℂ (sectionAt A t) (strip (s + δ + δ)) := by
    intro z hz
    change AnalyticAt ℂ ((Function.uncurry A) ∘ (fun w : ℂ => (w,t))) z
    apply AnalyticAt.comp
    · exact h.an (z,t) (hbox z hz)
    · first
      | exact analyticAt_id.prodMk analyticAt_const
      | exact analyticAt_id.prod analyticAt_const
      | fun_prop
  have hs : supBound (sectionAt A t) (s + δ + δ) M := by
    intro z hz
    exact hb (z,t) (hbox z hz)
  simpa only [sectionAt, add_sub_cancel_left] using
    phase_change_bound hd ha hs y (y+u) hy₁ hy₂

end Tilt

end TwistBand
