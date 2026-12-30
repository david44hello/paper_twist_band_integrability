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
theorem sample_two (h : Bounds p Ω r d M) (hy : y ∈ strip r) (hu : 0 ≤ u) (hfit : p.q*u ≤ d/4) (hs : size p.q D u) {E fB : ℝ} (hE : 1 ≤ E)
    (hk : 80*period/(d*p.q) ≤ E) (hf : rowBound 2 p.A (r+d) fB) :
    size p.q (fun j => p.A (p.arg y D j)) (E*fB) := by
  have ha : AnalyticOnNhd ℂ p.A (strip (r+d)) := by
    intro z hz
    apply h.flux.1 z
    change |z.im| ≤ r + 6*d
    change |z.im| ≤ r + d at hz
    linarith only [hz, h.hd]
  have havg := sample_nodes h hy hu hfit hs (n := 2) (Or.inr rfl)
    ha h.flux.2 hf
  have hsq : E ≤ E^2 := by
    nlinarith only [hE, sq_nonneg (E - 1)]
  have hbound := havg.trans
    (mul_le_mul_of_nonneg_right (hk.trans hsq) (sq_nonneg fB))
  rw [← mul_pow] at hbound
  have hq : 0 < (p.q : ℝ) := by
    exact_mod_cast h.hq
  have hsum := (div_le_iff₀ hq).mp hbound
  unfold Chain.size
  linarith only [hsum]

end Node

end TwistBand
