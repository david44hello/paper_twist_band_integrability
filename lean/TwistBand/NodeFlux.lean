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
theorem flux_bound (h : Bounds p Ω r d M) (hy : y ∈ strip r) (hu : 0 ≤ u) (hfit : p.q*u ≤ d/4) (hs : size p.q D u) (hb : 0 ≤ b)
    (ha : size p.q (fun j => p.A (p.arg y D j)) b) :
    size p.q (p.flux y D) (b+(M/d*(p.q*u))*u) := by
  have hd := h.hd
  have hM : 0 ≤ M := le_trans zero_le_one h.hm
  have hmd : 0 ≤ M/d := div_nonneg hM hd.le
  have hK : 0 ≤ M/d*(p.q*u) :=
    mul_nonneg hmd (mul_nonneg (Nat.cast_nonneg _) hu)
  have hwidth : r + 5*d + d = r + 6*d := by ring
  have han : AnalyticOnNhd ℂ p.a (strip (r + 5*d + d)) := by
    rw [hwidth]
    exact h.coef.1
  have hsup : supBound p.a (r + 5*d + d) M := by
    rw [hwidth]
    exact fun z hz => (h.coef.2 z hz).2.1
  let X : Vec := fun j => (p.a (p.arg y D j) - p.a (p.phase y j)) * D j
  have hx : size p.q X ((M/d*(p.q*u))*u) := by
    refine Chain.size.scale hs hK ?_
    intro j hj
    have hjb : ‖integrate D j‖ ≤ p.q*u :=
      Chain.size.nodes hs hu j (Nat.le_of_lt hj)
    have hphase : |(p.phase y j).im| ≤ r := by
      change |y.im| ≤ r at hy
      simpa [Problem.phase, Complex.mul_im] using hy
    have hz : p.phase y j ∈ strip (r + 5*d) := by
      change |(p.phase y j).im| ≤ r + 5*d
      linarith
    have hw : p.arg y D j ∈ strip (r + 5*d) := by
      change |(p.phase y j + integrate D j).im| ≤ r + 5*d
      rw [Complex.add_im]
      calc
        _ ≤ |(p.phase y j).im| + |(integrate D j).im| := abs_add_le _ _
        _ ≤ r + d/4 :=
          add_le_add hphase ((Complex.abs_im_le_norm _).trans (hjb.trans hfit))
        _ ≤ r + 5*d := by linarith
    have hdiff : ‖p.arg y D j - p.phase y j‖ ≤ p.q*u := by
      simpa [Problem.arg] using hjb
    have hchange :=
      phase_change_bound hd han hsup (p.phase y j) (p.arg y D j) hz hw
    have hcoef : ‖p.a (p.arg y D j) - p.a (p.phase y j)‖ ≤ M/d*(p.q*u) :=
      hchange.trans (mul_le_mul_of_nonneg_left hdiff hmd)
    change ‖(p.a (p.arg y D j) - p.a (p.phase y j)) * D j‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  have heq : p.flux y D = (fun j => p.A (p.arg y D j)) + X := by
    funext j
    simp only [Problem.flux, Problem.used, Problem.base, Pi.add_apply, X]
    ring
  rw [heq]
  exact Chain.size.plus ha hx hb (mul_nonneg hK hu)

end Node

end TwistBand
