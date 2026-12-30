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
theorem sample_nodes (h : Bounds p Ω r d M) (hy : y ∈ strip r) (hu : 0 ≤ u) (hfit : p.q*u ≤ d/4) (hs : size p.q D u) {B : ℝ} {f : Fn} {n : ℕ} (hn : n=1 ∨ n=2)
    (ha : AnalyticOnNhd ℂ f (strip (r+d))) (hp : Function.Periodic f (period:ℂ))
    (hb : rowBound n f (r+d) B) :
    (∑ j ∈ Finset.range p.q, ‖f (p.arg y D j)‖^n)/(p.q:ℝ) ≤
      80*period/(d*p.q)*B^n := by
  obtain ⟨i, hi, ht⟩ := h.ht
  refine Sample.sampling (r := r) (v := y.im) h.hq hi hn h.hd h.grid
    ha hp hb hy y.re (p.arg y D) ?_
  intro j hj
  have hphase :
      ((y.re + j * Disk.center p.q i : ℝ) : ℂ) + (y.im : ℂ) * Complex.I =
        p.phase y j := by
    rw [Problem.phase, ht]
    push_cast
    rw [add_right_comm, Complex.re_add_im]
  rw [hphase, Problem.arg, add_sub_cancel_left]
  exact (hs.nodes hu j hj.le).trans hfit

end Node

end TwistBand
