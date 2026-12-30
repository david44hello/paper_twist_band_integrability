-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeEnv
public import TwistBand.NodeSample

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Division Chain RowLoss

/-- Sample the local Cauchy majorants on the primitive orbit. The larger
disks are disjoint in horizontal projection when d is at most a mesh length. -/
theorem sample_envelopes {p : Problem} {Ω : Set ComplexPlane} {r d M E B : ℝ}
    (h : Bounds p Ω r d M) (hg : d ≤ period/p.q) {y : ℂ} (hy : y ∈ strip r)
    (hE : 1 ≤ E) (hk : 80*period/(d*p.q) ≤ E)
    (hb : rowBound 2 p.A (r+4*d) B) :
    size p.q (fun j => envelopeC p.A d (p.phase y j)) (E*B) := by
  have hd := h.hd
  have hh (j : ℕ) : ContinuousOn p.A (Metric.closedBall (p.phase y j) d) := by
    apply h.flux.1.continuousOn.mono
    intro z hz
    have hp : p.phase y j ∈ strip (r+5*d) := by
      change |(p.phase y j).im| ≤ r+5*d
      rw [show (p.phase y j).im = y.im by simp [Problem.phase,Complex.mul_im]]
      exact le_trans hy (show r ≤ r+5*d by linarith)
    exact le_trans (phase_closedBall_subset hp hz) (show r+5*d+d ≤ r+6*d by linarith)
  choose z hz hz' using fun j : ℕ => max_envelope hd (hh j)
  obtain ⟨i,hi,ht⟩ := h.ht
  have hgrid : 4*d/4 ≤ period/p.q := by linarith
  have hq : 0 < (p.q:ℝ) := by exact_mod_cast h.hq
  have hα : AnalyticOnNhd ℂ p.A (strip (r+4*d)) :=
    h.flux.1.mono (fun _ hw => le_trans hw (show r+4*d ≤ r+6*d by linarith))
  have hm (j : ℕ) (_ : j < p.q) :
      ‖z j - ((y.re+j*Disk.center p.q i:ℝ) + (y.im:ℂ)*Complex.I)‖ ≤ 4*d/4 := by
    rw [← ht, show ((y.re+j*p.t:ℝ) : ℂ) + (y.im:ℂ)*Complex.I = p.phase y j by
      simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,Problem.phase]
      rw [add_right_comm,Complex.re_add_im]]
    simpa only [Metric.mem_closedBall,dist_eq_norm,show 4*d/4=d by ring] using hz j
  have hs := Sample.sampling h.hq hi (Or.inr rfl) (show 0 < 4*d by positivity)
    hgrid hα h.flux.2 hb (show |y.im| ≤ r from hy) y.re z hm
  have hk' : 80*period/(4*d*p.q) ≤ E^2 := by
    refine le_trans ?_ (hk.trans (by nlinarith : E ≤ E^2))
    have hp : 0 < period := by unfold period; positivity
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [mul_pos hd hq])
  unfold size
  calc
    _ ≤ ∑ j ∈ Finset.range p.q, ‖p.A (z j)‖^2 := by
      exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hz' j) 2
    _ ≤ E^2*B^2*p.q := (div_le_iff₀ hq).mp
      (hs.trans (mul_le_mul_of_nonneg_right hk' (sq_nonneg _)))
    _ = _ := by ring

end Node

end TwistBand
