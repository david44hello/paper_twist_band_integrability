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
theorem stationary_test (h : ∀ᶠ y in 𝓝 x, eqn L W y t = 0)
    (hs : DifferentiableAt ℂ (Joint.slope W x) t)
    (hy : HasDerivAt (fun z => eqn L W z t)
      (variation L W x t (Joint.slope W x t) (Joint.slope W (x+t) t) (Joint.slope W (x-t) t)) x)
    (ht : HasDerivAt (eqn L W x)
      (variation L W x t (velocity W x t) (velocity W (x+t) t + Joint.slope W (x+t) t)
        (velocity W (x-t) t - Joint.slope W (x-t) t)) t) :
    HasDerivAt (E L W x) (J L W x t - J L W (x-t) t) t := by
  have hz : HasDerivAt (fun z => eqn L W z t) 0 x :=
    (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h
  have hvar := hy.unique hz
  have h0 : eqn L W x t = 0 := h.self_of_nhds
  have hprod := hs.hasDerivAt.mul ht
  simp only [h0, mul_zero, zero_mul, zero_add, add_zero] at hprod
  have hJ : J L W x t - J L W (x-t) t =
      Joint.slope W x t *
        variation L W x t (velocity W x t)
          (velocity W (x+t) t + Joint.slope W (x+t) t)
          (velocity W (x-t) t - Joint.slope W (x-t) t) -
      velocity W x t *
        variation L W x t (Joint.slope W x t)
          (Joint.slope W (x+t) t) (Joint.slope W (x-t) t) := by
    simp only [J, variation, sub_add_cancel]
    ring
  rw [hJ, hvar, mul_zero, sub_zero]
  exact hprod

end Jet

end TwistBand
