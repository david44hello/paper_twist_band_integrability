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
theorem moving (h : AnalyticAt ℂ (Function.uncurry W) (x,t)) (b : ℂ) :
    HasDerivAt (fun z => W (x+b*(z-t)) z) (velocity W x t + b*Joint.slope W x t) t := by
  let p : ℂ → ComplexPlane := fun z => (x + b * (z - t), z)
  have hx : HasDerivAt (fun z : ℂ => x + b * (z - t)) b t := by
    simpa using (((hasDerivAt_id' t).sub_const t).const_mul b).const_add x
  have hp : HasDerivAt p (b, 1) t := by
    first
    | exact hx.prodMk (hasDerivAt_id' t)
    | exact hx.prod (hasDerivAt_id' t)
  have hpt : p t = (x, t) := by simp [p]
  have hd := h.differentiableAt
  have hf : HasFDerivAt (Function.uncurry W)
      (fderiv ℂ (Function.uncurry W) (x, t)) (p t) := by
    rw [hpt]
    exact hd.hasFDerivAt
  obtain ⟨h₁, h₂⟩ := Phase.partials_at hd
  change Joint.slope W x t = _ at h₁
  change velocity W x t = _ at h₂
  have he : fderiv ℂ (Function.uncurry W) (x, t) (b, 1) =
      velocity W x t + b * Joint.slope W x t := by
    rw [Phase.linear_pair, ← h₁, ← h₂, one_mul, add_comm]
  rw [← he]
  exact hf.comp_hasDerivAt t hp

end Jet

end TwistBand
