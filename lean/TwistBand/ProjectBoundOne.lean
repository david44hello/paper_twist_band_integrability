-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectData
public import TwistBand.ProjectPolynomialBound
public import TwistBand.ProjectInputL1

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Division Disk Spectral

variable {α d η w b D r : ℝ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {Q K : ℕ}

theorem output_one (h : DivisionData A H I α d η K Q)
    (hw : 0 < w) (hr : 0 < r) (hD : d+η/(Q:ℝ)^2 < D)
    (ha : Joint.Field α r D A) (hb : 0 ≤ b)
    (hs : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 1 (Joint.sectionAt A t) r b)
    {t : ℂ} (ht : ‖t-(α:ℂ)‖ ≤ d-η/(Q:ℝ)^2) :
    rowBound 2 (Joint.sectionAt (out w (K*Q) H) t) r (outputCost K Q η*b) := by
  intro v hv
  have hq := h.scale.pos
  have he := h.margin
  have hd : d < D := lt_trans (lt_add_of_pos_right d (by positivity)) hD
  have rows (n : ℤ) (z : ℂ) (hz : z ∈ Metric.closedBall (α:ℂ) (d+η/(Q:ℝ)^2)) :
      ‖atHeight v (coeffs A) n z‖ ≤ b := by
    have htz : ‖z-(α:ℂ)‖ ≤ D := by
      simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp hz).trans hD.le
    exact coeff_bound_one hr ha htz hv (hs z htz) n
  have hh := projected_one h.scale h.cutoff h.top h.margin h.small ht (support (K*Q))
    (fun _ hn => (retained_mode hn).1) (height_mode h v hr.le hd ha)
    (χ:=factor w (K*Q)) (fun n _ => factor_bound hw _ n) hb (fun n _ => rows n)
  change rowPower 2 (polynomial (K*Q) (fun n => factor w (K*Q) n * H n t)) v ≤ _
  rw [parseval_poly]
  refine le_trans ?_ (hh.trans ?_)
  · simp only [atHeight,mul_assoc,le_refl]
  let c := (16*(K:ℝ)+1)*(2*K+2)
  have hc : 1 ≤ c := by
    unfold c
    exact one_le_mul_of_one_le_of_one_le (by simp) (by linarith [Nat.cast_nonneg (α:=ℝ) K])
  calc
    _ ≤ c^2 * (64*Q/η*b)^2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)
    _ = (outputCost K Q η * b)^2 := by unfold c outputCost; ring

end Projected

end TwistBand
