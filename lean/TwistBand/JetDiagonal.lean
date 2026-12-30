-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Jet
public import TwistBand.FixedTaylorB
public import TwistBand.FieldSlope

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Joint Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {W : Trial} {x t : ℂ}

private lemma pair_variation {G : ComplexPlane → ℂ}
    {a b : ℂ → ℂ} {u v : ℂ}
    (hG : DifferentiableAt ℂ G (a t, b t))
    (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun z => G (a z, b z))
      (u * Phase.partial₁ G (a t) (b t) +
       v * Phase.partial₂ G (a t) (b t)) t := by
  have hp : HasDerivAt (fun z => (a z, b z)) (u, v) t :=
    ha.prodMk hb
  rw [(Phase.partials_at hG).1, (Phase.partials_at hG).2,
    ← Phase.linear_pair]
  exact hG.hasFDerivAt.comp_hasDerivAt t hp

theorem action_variation {a b c : ℂ → ℂ} {u v w : ℂ}
    (gen : Generating F U Ω L)
    (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) (hc : HasDerivAt c w t)
    (hp : (a t,b t) ∈ Ω) (hm : (c t,a t) ∈ Ω) :
    HasDerivAt (fun z => L₁ L (a z) (b z) + L₂ L (c z) (a z))
      (u*(deriv (fun y => L₁ L y (b t)) (a t) + deriv (fun y => L₂ L (c t) y) (a t)) +
       v*L₁₂ L (a t) (b t) + w*L₁₂ L (c t) (a t)) t := by
  have hreg : edgeReg Ω L :=
    ⟨gen.holomorphic, fun p h => (gen.periodic p h).2.2⟩
  have h₁ : DifferentiableAt ℂ (edgeD₁ L) (a t, b t) :=
    ((edge_reg_first gen hreg).1 _ hp).differentiableAt
  have h₂ : DifferentiableAt ℂ (edgeD₂ L) (c t, a t) :=
    ((edge_reg_second gen hreg).1 _ hm).differentiableAt
  have hforward : HasDerivAt (fun z => L₁ L (a z) (b z))
      (u * deriv (fun y => L₁ L y (b t)) (a t) +
       v * L₁₂ L (a t) (b t)) t :=
    pair_variation h₁ ha hb
  have hbackward : HasDerivAt (fun z => L₂ L (c z) (a z))
      (w * deriv (fun y => L₂ L y (a t)) (c t) +
       u * deriv (fun y => L₂ L (c t) y) (a t)) t :=
    pair_variation h₂ hc ha
  rw [(backward_mixed_derivative gen hm).deriv] at hbackward
  have rearrange (A B C D : ℂ) :
      u * (A + B) + v * C + w * D =
        (u * A + v * C) + (w * D + u * B) := by
    ring
  rw [rearrange]
  exact hforward.add hbackward

end Jet

end TwistBand
