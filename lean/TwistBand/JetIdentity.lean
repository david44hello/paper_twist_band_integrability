-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.JetMoving
public import TwistBand.JetStationary
public import TwistBand.JetDiagonal

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
  {L : ComplexPlane → ℂ} {W : Trial} {x t : ℂ}

private theorem spatial (h : AnalyticAt ℂ (Function.uncurry W) (x,t)) :
    HasDerivAt (fun z => W z t) (Joint.slope W x t) x := by
  have hp : AnalyticAt ℂ (fun z => (z,t)) x := by fun_prop
  exact (AnalyticAt.comp (f:=fun z => (z,t)) h hp).differentiableAt.hasDerivAt

/-- An exact lift at one parameter already implies the differentiated
compatibility in the resonant modes. No choice of the lift's parameter
derivative is needed for this identity. -/
theorem variation_at_solution (gen : Generating F U Ω L)
    (h₀ : AnalyticAt ℂ (Function.uncurry W) (x,t))
    (hP : AnalyticAt ℂ (Function.uncurry W) (x+t,t))
    (hM : AnalyticAt ℂ (Function.uncurry W) (x-t,t))
    (hp : (W x t,W (x+t) t) ∈ Ω) (hm : (W (x-t) t,W x t) ∈ Ω)
    (hslope : DifferentiableAt ℂ (Joint.slope W x) t)
    (hz : ∀ᶠ y in 𝓝 x, eqn L W y t = 0) :
    HasDerivAt (E L W x) (J L W x t - J L W (x-t) t) t := by
  have hyP : HasDerivAt (fun z => W (z+t) t) (Joint.slope W (x+t) t) x := by
    simpa only [Function.comp_def,mul_one] using
      (spatial hP).comp x ((hasDerivAt_id' x).add_const t)
  have hyM : HasDerivAt (fun z => W (z-t) t) (Joint.slope W (x-t) t) x := by
    simpa only [Function.comp_def,mul_one] using
      (spatial hM).comp x ((hasDerivAt_id' x).sub_const t)
  have ht₀ : HasDerivAt (W x) (velocity W x t) t := by
    simpa only [zero_mul,add_zero] using moving h₀ 0
  have htP : HasDerivAt (fun z => W (x+z) z)
      (velocity W (x+t) t + Joint.slope W (x+t) t) t := by
    simpa only [one_mul,show ∀ z, x+t+(z-t)=x+z from fun z => by ring] using moving hP 1
  have htM : HasDerivAt (fun z => W (x-z) z)
      (velocity W (x-t) t - Joint.slope W (x-t) t) t := by
    simpa only [neg_one_mul,← sub_eq_add_neg,show ∀ z, x-t-(z-t)=x-z from fun z => by ring]
      using moving hM (-1)
  exact stationary_test hz hslope
    (action_variation gen (spatial h₀) hyP hyM hp hm)
    (action_variation gen ht₀ htP htM hp hm)

end Jet

end TwistBand
