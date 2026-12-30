-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeSelect
public import TwistBand.NodeRadius
public import TwistBand.NodeMap
public import TwistBand.NodePos
public import TwistBand.NodeOne
public import TwistBand.NodeTwo
public import TwistBand.NodeForce
public import TwistBand.NodeEnvelope
public import TwistBand.NodeInv

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Division Chain RowLoss

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem}
  {r d M E N P ε : ℝ} {D : Vec} {y : ℂ}

structure BallData (p : Problem) (Ω : Set ComplexPlane) (r d M E N P ε : ℝ) : Prop extends
    Bounds p Ω r d M where
  mesh : d ≤ period/p.q
  num : p.q*d ≤ N
  sample : 80*period/(d*p.q) ≤ E
  n1 : 1 ≤ N
  e1 : 1 ≤ E
  norm : P = node_constant M N E
  eps : 0 < ε
  small : P^2*ε ≤ 1
  limit : 16*N*P*ε ≤ 1
  hA : rowBound 2 p.A (r+4*d) (d^2*ε)
  hR : rowBound 1 p.R (r+4*d) (d^3*ε)

def radius (d P ε : ℝ) : ℝ := d^2*(P*ε)

theorem BallData.estimates (h : BallData p Ω r d M E N P ε) :
    1 ≤ P ∧ 0 < radius d P ε ∧ p.q*(4*radius d P ε) ≤ d/4 ∧
    multiplier M * (E*ε + M*N*(4*P*ε)^2 +
        N * (E*ε + 4*E*ε*(4*P*ε) + 2*(M+M^3)*(4*P*ε)^2)) ≤ P*ε/2 := by
  have hd := h.hd
  have he := h.eps
  have hh := choose_nodes h.hm h.n1 h.e1
  have hp : 1 ≤ P := h.norm.symm ▸ hh.1
  refine ⟨hp,by unfold radius; positivity,fits_ball h.hq hd h.num hp he h.limit,?_⟩
  rw [h.norm]
  exact hh.2 ε he (h.norm ▸ h.small)

theorem update_small (gen : Generating F U Ω p.L) (h : BallData p Ω r d M E N P ε)
    (hy : y ∈ strip r) (hs : size p.q D (4*radius d P ε)) :
    fixed p.q (p.update y D) ∧ size p.q (p.update y D) (radius d P ε/2) := by
  have hd := h.hd
  have hm := h.hm
  have he := h.eps
  have hE := h.e1
  obtain ⟨hp,hp0,fit,hsmall⟩ := h.estimates
  let b := E * (d^2*ε)
  let c := E * (d^3*ε)
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hu : 0 ≤ 4*radius d P ε := by positivity
  have hle : r+d ≤ r+4*d := by linarith
  have ha' := sample_two h.toBounds hy hu fit hs hE h.sample
    (show rowBound 2 p.A (r+d) (d^2*ε) from fun v hv => h.hA v (hv.trans hle))
  have hr' := sample_one h.toBounds hy hu fit hs hE h.sample (by positivity : 0 ≤ d^3*ε)
    (fun v hv => h.hR v (hv.trans hle))
  have hx := sample_envelopes h.toBounds h.mesh hy hE h.sample h.hA
  have hA := flux_bound h.toBounds hy hu fit hs hb ha'
  have hR := force_bound h.toBounds gen hy hu fit hs hb hc hx hr'
  refine update_bound h.toBounds hy (base_positive h.toBounds hy) (by positivity)
    (by positivity) hA hR ?_
  exact map_estimate h.hq hm hd hE hp he h.num (by unfold radius; ring) rfl rfl hsmall

end Node

end TwistBand
