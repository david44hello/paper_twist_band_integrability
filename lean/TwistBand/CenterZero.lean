-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Centered
public import TwistBand.NodePos
public import TwistBand.NodeSystem
public import TwistBand.NodeAnalytic
public import TwistBand.NodeArg
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem zero_of_update (h : Bounds p Ω r d M) (hy : y-gauge p.q D ∈ strip r) (hu : 0 ≤ u)
    (hfit : p.q*u ≤ d/4) (hs : size p.q D u) (hc : p.centered y D = D) :
    fixed p.q D ∧ p.path y D := by
  change p.update (y - gauge p.q D) D = D at hc
  have hden := Chain.denom h.hq h.hm (base_positive h hy)
  have hdata := fixed_solve hden.2.1 hden.2.2
    (p.flux (y - gauge p.q D) D) (p.force (y - gauge p.q D) D)
  have hstat := stationary_nodes hc hdata
  refine ⟨hstat.1, ?_⟩
  intro j hj hjq
  have harg := (shifted_nodes h hy hu hfit hs).1 j (le_of_lt hjq)
  have hwide : p.arg (y - gauge p.q D) D j ∈ strip (r + 8*d) := by
    change |(p.arg (y - gauge p.q D) D j).im| ≤ r + d at harg
    change |(p.arg (y - gauge p.q D) D j).im| ≤ r + 8*d
    linarith only [harg, h.hd]
  have hpos : 0 < M⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le zero_lt_one h.hm)
  have hne : deriv p.V (p.arg (y - gauge p.q D) D j) ≠ 0 := by
    intro hz
    have hreal := lt_of_lt_of_le hpos (h.speed _ hwide).1
    rw [hz, Complex.zero_re] at hreal
    exact (lt_irrefl _) hreal
  have hres := hstat.2 j hj hjq
  unfold Problem.residual at hres
  exact (mul_eq_zero.mp hres).resolve_left hne

end Node

end TwistBand
