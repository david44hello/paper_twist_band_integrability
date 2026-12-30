-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodePath

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem closed_momentum (gen : Generating F U Ω p.L)
    {γ : ℝ → ℝ} (hg : InvariantGraph F γ)
    (hq : 0 < p.q) (hp : p.path y D) (hm : p.admissible Ω y D)
    (hr : p.real_nodes y D)
    (hinit : γ (p.nodes y D 0).re = (L₁ p.L (p.nodes y D 0) (p.nodes y D 1)).re) :
    ∀ j < p.q, γ (p.nodes y D (j+1)).re = -(L₂ p.L (p.nodes y D j) (p.nodes y D (j+1))).re := by
  have step : ∀ j < p.q,
      γ (p.nodes y D j).re = (L₁ p.L (p.nodes y D j) (p.nodes y D (j+1))).re →
      γ (p.nodes y D (j+1)).re = -(L₂ p.L (p.nodes y D j) (p.nodes y D (j+1))).re := by
    intro j hj hin
    have hx := hr j (Nat.le_of_lt hj)
    have hX := hr (j+1) (Nat.succ_le_of_lt hj)
    have hmem : (((p.nodes y D j).re : ℂ), ((p.nodes y D (j+1)).re : ℂ)) ∈ Ω := by
      rw [hx, hX]
      exact hm j hj
    have hF := (gen.real (p.nodes y D j).re (p.nodes y D (j+1)).re hmem).2.2
    rw [hx, hX, ← hin] at hF
    have hgraph := hg.2.2 (p.nodes y D j).re
    unfold successor at hgraph
    rw [hF] at hgraph
    exact hgraph.symm
  intro j
  induction j with
  | zero =>
    intro _
    exact step 0 hq hinit
  | succ j ih =>
    intro hj
    apply step (j+1) hj
    have hprev := ih (Nat.lt_trans (Nat.lt_succ_self j) hj)
    have he := congrArg Complex.re (hp (j+1) (Nat.succ_pos j) hj)
    rw [Nat.add_sub_cancel, Complex.add_re, Complex.zero_re] at he
    rw [hprev]
    linarith only [he]

end Node

end TwistBand
