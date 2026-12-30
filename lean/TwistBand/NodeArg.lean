-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Node

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem shifted_nodes (h : Bounds p Ω r d M) (hy : y ∈ strip r) (hu : 0 ≤ u) (hfit : p.q*u ≤ d/4) (hs : size p.q D u) :
    (∀ j ≤ p.q, p.arg y D j ∈ strip (r+d)) ∧
    (∀ j < p.q, ‖D j‖ ≤ d/4 ∧
      p.arg y D (j+1) = p.arg y D j + p.t + D j ∧
      (p.val y D j,p.val y D (j+1)) ∈ Ω) := by
  have hd := h.hd
  change |y.im| ≤ r at hy
  have hnodes : ∀ j ≤ p.q, p.arg y D j ∈ strip (r+d) := by
    intro j hj
    have hw : ‖integrate D j‖ ≤ d/4 :=
      (hs.nodes hu j hj).trans hfit
    have him : |(integrate D j).im| ≤ d/4 :=
      (Complex.abs_im_le_norm (integrate D j)).trans hw
    have hphase : (p.phase y j).im = y.im := by
      simp [Problem.phase, Complex.mul_im]
    change |(p.arg y D j).im| ≤ r+d
    rw [Problem.arg, Complex.add_im, hphase]
    calc
      |y.im + (integrate D j).im| ≤ |y.im| + |(integrate D j).im| :=
        abs_add_le _ _
      _ ≤ r + d/4 := add_le_add hy him
      _ ≤ r + d := by linarith
  have hwide : ∀ j ≤ p.q, p.arg y D j ∈ strip (r+8*d) := by
    intro j hj
    have hn := hnodes j hj
    change |(p.arg y D j).im| ≤ r+d at hn
    change |(p.arg y D j).im| ≤ r+8*d
    linarith
  refine ⟨hnodes, ?_⟩
  intro j hj
  have hD : ‖D j‖ ≤ d/4 :=
    ((size_bound hu hs).2 j hj).trans hfit
  have hstep : p.arg y D (j+1) = p.arg y D j + p.t + D j := by
    simp only [Problem.arg, Problem.phase, integrate, Finset.sum_range_succ,
      Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨hD, hstep, ?_⟩
  have hdiff : p.arg y D (j+1) - (p.arg y D j + p.t) = D j := by
    rw [hstep]
    ring
  have hdist : ‖p.arg y D (j+1) - (p.arg y D j + p.t)‖ ≤ 2*d := by
    rw [hdiff]
    linarith
  exact (h.edge _ (hwide j hj.le) _ (hwide (j+1) (Nat.succ_le_of_lt hj)) hdist).1

end Node

end TwistBand
