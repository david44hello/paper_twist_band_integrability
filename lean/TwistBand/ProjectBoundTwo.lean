-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectData
public import TwistBand.ProjectInputL2

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Division Disk Spectral

theorem output_two {α d η w b D r : ℝ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {Q K : ℕ}
    (h : DivisionData A H I α d η K Q)
    (hw : 0 < w) (hr : 0 < r) (hD : d+η/(Q:ℝ)^2 < D)
    (ha : Joint.Field α r D A) (hb : 0 ≤ b)
    (hs : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 2 (Joint.sectionAt A t) r b)
    {t : ℂ} (ht : ‖t-(α:ℂ)‖ ≤ d-η/(Q:ℝ)^2) :
    supBound (Joint.sectionAt (out w (K*Q) H) t) r (outputCost K Q η*b) := by
  intro z hz
  have hq := h.scale.pos
  have he := h.margin
  have hd : d < D := lt_trans (lt_add_of_pos_right d (by positivity)) hD
  have rows (u : ℂ) (hu : ‖u-(α:ℂ)‖ ≤ D) :=
    coeff_bound_two (v:=z.im) hr ha hu hz hb (hs u hu)
  have ht' : ‖t-(α:ℂ)‖ ≤ D := ht.trans
    ((sub_le_self d (by positivity : 0 ≤ η/(Q:ℝ)^2)).trans hd.le)
  obtain ⟨χ,hχ,hpoly⟩ := height_out hw z t (K*Q) H
  have ha' (n : ℤ) (u : ℂ) (hu : u ∈ Metric.closedBall (α:ℂ) (d+η/(Q:ℝ)^2)) :
      ‖atHeight z.im (coeffs A) n u‖ ≤ b := by
    exact (rows u (by simpa only [dist_eq_norm] using
      (Metric.mem_closedBall.mp hu).trans hD.le)).1 n
  have hh := projected_two h.scale h.cutoff h.top h.margin h.small ht (support (K*Q))
    (fun _ hn => (retained_mode hn).1) (height_mode h z.im hr.le hd ha)
    (χ:=χ) (fun n _ => hχ n) hb (fun n _ => ha' n) ((rows t ht').2 _)
  change ‖out w (K*Q) H z t‖ ≤ _
  rw [hpoly]
  exact hh.trans (le_of_eq (by unfold outputCost; ring))

end Projected

end TwistBand
