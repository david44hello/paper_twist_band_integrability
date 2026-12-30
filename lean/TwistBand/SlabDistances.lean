-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartChanges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}
theorem distances (h : Data p Ω r a s e M k) (y : ℂ) (hy : y ∈ strip r) :
    y-p.t ∈ strip (r+a) ∧ p.g y ∈ strip (r+a) ∧ p.g (y-p.t) ∈ strip (r+2*a) ∧
    p.g (y-p.t) ∈ Metric.closedBall (y-p.b) (a/2) ∧
    p.g y-p.b ∈ Metric.closedBall (y-p.b) (a/2) ∧
    ‖p.D y‖ ≤ a ∧ ‖p.D (y-p.t)‖ ≤ a := by
  have hy' : |y.im| ≤ r := hy
  have hya : |y.im| ≤ r + a := by
    linarith only [hy', h.ha]
  have ht : |p.t.im| ≤ a := by
    linarith only [h.shift, h.ha]
  have hm : |(y - p.t).im| ≤ r + a := by
    rw [Complex.sub_im, sub_eq_add_neg]
    exact (abs_add_le _ _).trans
      (add_le_add hy' (by rw [abs_neg]; exact ht))
  have hp : |(y + p.t).im| ≤ r + a := by
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add hy' ht)
  have hw (z : ℂ) (hz : |z.im| ≤ r + a) : ‖p.w z‖ ≤ a / 2 := by
    have hz' : z ∈ strip (r + 6*a) := by
      change |z.im| ≤ r + 6*a
      linarith only [hz, h.ha]
    exact (h.w.2 z hz').trans (by linarith only [h.tiny, h.ha])
  have hg (z : ℂ) (hz : |z.im| ≤ r + a) :
      |(p.g z).im| ≤ |z.im| + a / 2 := by
    rw [Phase.Step.g, Complex.add_im]
    exact (abs_add_le _ _).trans
      (add_le_add le_rfl ((Complex.abs_im_le_norm _).trans (hw z hz)))
  have hd (z : ℂ) (hz : |z.im| ≤ r + a)
      (hz' : |(z + p.t).im| ≤ r + a) : ‖p.D z‖ ≤ a := by
    rw [p.D_same h.same, Phase.delta]
    calc
      ‖p.w (z + p.t) - p.w z‖ ≤ ‖p.w (z + p.t)‖ + ‖p.w z‖ :=
        norm_sub_le _ _
      _ ≤ a / 2 + a / 2 := add_le_add (hw _ hz') (hw _ hz)
      _ = a := by ring
  refine ⟨hm, ?_, ?_, ?_, ?_, hd y hya hp, hd (y - p.t) hm ?_⟩
  · change |(p.g y).im| ≤ r + a
    linarith only [hg y hya, hy', h.ha]
  · change |(p.g (y - p.t)).im| ≤ r + 2*a
    linarith only [hg (y - p.t) hm, hm, h.ha]
  · have heq : p.g (y - p.t) - (y - p.b) = p.w (y - p.t) := by
      rw [h.same, Phase.Step.g]
      abel
    rw [Metric.mem_closedBall, dist_eq_norm, heq]
    exact hw _ hm
  · have heq : p.g y - p.b - (y - p.b) = p.w y := by
      rw [Phase.Step.g]
      abel
    rw [Metric.mem_closedBall, dist_eq_norm, heq]
    exact hw y hya
  · rw [sub_add_cancel]
    exact hya

end Slab

end TwistBand
