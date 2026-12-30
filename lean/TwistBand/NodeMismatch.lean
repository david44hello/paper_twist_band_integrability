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
theorem miss_a (h : Bounds p Ω r d M) (hy : y ∈ strip r) (hu : 0 ≤ u) (hfit : p.q*u ≤ d/4) (hs : size p.q D u) {j : ℕ} (hj : 0 < j) (hj' : j < p.q)
    (h₁ : p.arg y D (j-1) ∈ strip (r+d)) (h₂ : p.arg y D j ∈ strip (r+d))
    (h₃ : p.arg y D j = p.arg y D (j-1)+p.t+D (j-1)) :
    ‖p.mismatch p.a y D j‖ ≤ M/d * ‖D (j-1)‖ := by
  have hwidth : r + 5*d + d = r + 6*d := by ring
  have ha : AnalyticOnNhd ℂ p.a (strip (r + 5*d + d)) := by
    rw [hwidth]
    exact h.coef.1
  have hb : supBound p.a (r + 5*d + d) M := by
    rw [hwidth]
    intro z hz
    exact (h.coef.2 z hz).2.1
  have hsub : strip (r+d) ⊆ strip (r+5*d) := by
    intro z hz
    change |z.im| ≤ r+d at hz
    change |z.im| ≤ r+5*d
    linarith [h.hd]
  have hz : p.arg y D j - p.t ∈ strip (r+5*d) := by
    change |(p.arg y D j - (p.t : ℂ)).im| ≤ r+5*d
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hsub h₂
  have hdiff : p.arg y D (j-1) - (p.arg y D j - p.t) = -D (j-1) := by
    rw [h₃]
    ring
  have hbound := phase_change_bound (r := r+5*d) (d := d) (B := M)
    h.hd ha hb (p.arg y D j - p.t) (p.arg y D (j-1)) hz (hsub h₁)
  rw [hdiff, norm_neg] at hbound
  unfold Problem.mismatch
  exact hbound

end Node

end TwistBand
