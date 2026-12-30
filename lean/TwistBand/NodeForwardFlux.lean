-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeExpansion
public import TwistBand.SlabTaylorF
public import TwistBand.SlabTaylorB

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

theorem miss_A (h : Bounds p Ω r d M) (hy : y ∈ strip r) (hu : 0 ≤ u) (hfit : p.q*u ≤ d/4) (hs : size p.q D u) {j : ℕ} (hj : 0 < j) (hj' : j < p.q)
    (h₃ : p.arg y D j = p.arg y D (j-1)+p.t+D (j-1)) :
    ‖p.mismatch p.A y D j‖ ≤ (4/d) * ‖RowLoss.envelopeC p.A d (p.phase y (j-1))‖ * ‖D (j-1)‖ := by
  have ha : RowLoss.analytic p.A (r + 5*d + d) := by
    rw [show r + 5*d + d = r + 6*d by ring]
    exact h.flux.1
  have hz : p.phase y (j-1) ∈ strip (r + 5*d) := by
    change |y.im| ≤ r at hy
    change |(p.phase y (j-1)).im| ≤ r + 5*d
    simpa [Problem.phase, Complex.mul_im] using
      (show |y.im| ≤ r + 5*d by linarith [h.hd])
  obtain ⟨hn, _, hlip⟩ :=
    circle_pointwise (f := p.A) (r := r + 5*d) h.hd ha
      (p.phase y (j-1)) hz
  have hphase : p.phase y j = p.phase y (j-1) + (p.t : ℂ) := by
    cases j with
    | zero => omega
    | succ i =>
      simp only [Problem.phase, Nat.succ_sub_one, Nat.cast_succ]
      ring
  have hmem (k : ℕ) (hk : k ≤ p.q) :
      p.phase y (j-1) + integrate D k ∈
        Metric.closedBall (p.phase y (j-1)) (d/2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact ((hs.nodes hu k hk).trans hfit).trans (by linarith [h.hd])
  have hw : p.arg y D (j-1) ∈
      Metric.closedBall (p.phase y (j-1)) (d/2) := by
    exact hmem (j-1) (by omega)
  have hv : p.arg y D j - p.t ∈
      Metric.closedBall (p.phase y (j-1)) (d/2) := by
    have heq : p.arg y D j - p.t =
        p.phase y (j-1) + integrate D j := by
      rw [Problem.arg, hphase]
      ring
    rw [heq]
    exact hmem j hj'.le
  have hdiff : p.arg y D (j-1) - (p.arg y D j - p.t) =
      -D (j-1) := by
    rw [h₃]
    ring
  have hb := hlip _ hw _ hv
  rw [hdiff, norm_neg] at hb
  rw [RowLoss.envelopeC, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hn]
  exact hb

end Node

end TwistBand
