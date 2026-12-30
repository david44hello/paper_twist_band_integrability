-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectField
public import TwistBand.ProjectBoundOne
public import TwistBand.ProjectBoundTwo

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Division Disk Spectral

/-- A single finite holomorphic Fourier inverse for every retained mode,
with output estimates in each of the two scale-critical norms. -/
theorem inverse {A : Trial} {K Q : ℕ} {r D d α η w : ℝ}
    (hs : Scale α Q) (hk : K ≤ Q) (hd : d ≤ width Q)
    (hη : 0 < η) (he : η ≤ 1) (hr : 0 < r) (hw : 0 < w)
    (hD : d+η/(Q:ℝ)^2 < D) (ha : Joint.Field α r D A) :
    let d' := d-η/(Q:ℝ)^2
    ∃ H I, DivisionData A H I α d η K Q ∧
      Joint.Field α r d' (out w (K*Q) H) ∧ vanishes (out w (K*Q) H) α d' ∧
      (∀ b : ℝ, 0 ≤ b → (∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 1 (Joint.sectionAt A t) r b) →
        ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d' →
        rowBound 2 (Joint.sectionAt (out w (K*Q) H) t) r (outputCost K Q η*b)) ∧
      (∀ b : ℝ, 0 ≤ b → (∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 2 (Joint.sectionAt A t) r b) →
        ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d' →
        supBound (Joint.sectionAt (out w (K*Q) H) t) r (outputCost K Q η*b)) := by
  obtain ⟨H,I,h⟩ := exist_data hs hk hd hη he hr.le hD ha
  have hq := hs.pos
  have hδ : 0 < η/(Q:ℝ)^2 := by positivity
  have hD' := (lt_add_of_pos_right d hδ).trans hD
  obtain ⟨hf,hz⟩ := output_field (r':=r) h hw hr.le hD'.le (sub_lt_self d hδ) ha
  exact ⟨H,I,h,hf,hz,fun _ hb h1 _ ht => output_one h hw hr hD ha hb h1 ht,
    fun _ hb h2 _ ht => output_two h hw hr hD ha hb h2 ht⟩

end Projected

end TwistBand
