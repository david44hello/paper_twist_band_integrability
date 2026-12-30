-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PathReturn
public import TwistBand.PathOrbit
public import TwistBand.PathBound
public import TwistBand.PathIterate
public import TwistBand.PathOffsetDelta
public import TwistBand.PathPeriodicD

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

private lemma equation_edge_reg {L : ComplexPlane → ℂ}
    (gen : Generating F U Ω L) : edgeReg Ω L := by
  cases gen
  constructor
  · first | assumption | grind
  · intro z hz
    first
    | solve_by_elim
    | rcases z with ⟨x, X⟩
      change L (x + period, X + period) = L (x, X)
      first | solve_by_elim | grind

private lemma equation_pair_comp {a b : ℂ → ℂ} {G : ComplexPlane → ℂ}
    {z : ℂ} (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z)
    (hG : AnalyticAt ℂ G (a z, b z)) :
    AnalyticAt ℂ (fun w => G (a w, b w)) z := by
  have hab : AnalyticAt ℂ (fun w => (a w, b w)) z := by
    first
    | exact ha.prodMk hb
    | exact ha.prod hb
  exact AnalyticAt.comp (f := fun w => (a w, b w)) hG hab

theorem analytic_eqn (gen : Generating F U Ω p.L)
    {V : Fn} (hv : AnalyticOnNhd ℂ V (openStrip r))
    (h : ∀ y ∈ openStrip r, (V y,V (y+p.t)) ∈ Ω ∧ (V (y-p.t),V y) ∈ Ω) :
    AnalyticOnNhd ℂ (fun y => L₁ p.L (V y) (V (y+p.t)) +
      L₂ p.L (V (y-p.t)) (V y)) (openStrip r) := by
  have hL : edgeReg Ω p.L := equation_edge_reg gen
  have h₁ := (edge_reg_first gen hL).1
  have h₂ := (edge_reg_second gen hL).1
  intro y hy
  have hyp : y + (p.t : ℂ) ∈ openStrip r := by
    simpa [openStrip] using hy
  have hym : y - (p.t : ℂ) ∈ openStrip r := by
    simpa [openStrip] using hy
  have hi : AnalyticAt ℂ (fun z : ℂ => z) y := analyticAt_id
  have ht : AnalyticAt ℂ (fun _ : ℂ => (p.t : ℂ)) y :=
    analyticAt_const
  have hp : AnalyticAt ℂ (fun z : ℂ => V (z + p.t)) y :=
    AnalyticAt.comp (f := fun z : ℂ => z + (p.t : ℂ))
      (hv _ hyp) (hi.add ht)
  have hm : AnalyticAt ℂ (fun z : ℂ => V (z - p.t)) y :=
    AnalyticAt.comp (f := fun z : ℂ => z - (p.t : ℂ))
      (hv _ hym) (hi.sub ht)
  have hf := equation_pair_comp (hv y hy) hp (h₁ _ (h y hy).1)
  have hb := equation_pair_comp hm (hv y hy) (h₂ _ (h y hy).2)
  exact hf.add hb

end Node

end TwistBand
