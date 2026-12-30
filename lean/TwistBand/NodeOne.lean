-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeSample
public import TwistBand.NodeFlux

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem sample_one (h : Bounds p Ω r d M) (hy : y ∈ strip r) (hu : 0 ≤ u) (hfit : p.q*u ≤ d/4) (hs : size p.q D u) {E fB : ℝ} (hE : 1 ≤ E)
    (hk : 80*period/(d*p.q) ≤ E) (hfB : 0 ≤ fB) (hf : rowBound 1 p.R (r+d) fB) :
    mass p.q (fun j => p.R (p.arg y D j)) (E*fB) := by
  have hw : r + d ≤ r + 6*d := by linarith [h.hd]
  have ha : AnalyticOnNhd ℂ p.R (strip (r+d)) := by
    intro z hz
    apply h.rem.1 z
    exact le_trans (show |z.im| ≤ r+d from hz) hw
  have hsample := sample_nodes h hy hu hfit hs (n := 1)
    (Or.inl rfl) ha h.rem.2 hf
  simp only [pow_one] at hsample
  have havg := hsample.trans (mul_le_mul_of_nonneg_right hk hfB)
  have hq : 0 < (p.q : ℝ) := by exact_mod_cast h.hq
  have hsum := (div_le_iff₀ hq).mp havg
  rw [mul_comm (E*fB) (p.q : ℝ)] at hsum
  exact hsum

end Node

end TwistBand
