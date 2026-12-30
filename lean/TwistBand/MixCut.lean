-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FieldCut
public import TwistBand.ProjectSlice
public import TwistBand.StripInversionData
public import TwistBand.JetLift
public import TwistBand.FieldDifference

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
theorem cut_agreement (ha : 0 ≤ r) (A H w : Trial) (y t : ℂ) (hy : y ∈ strip r) :
    Phase.divisionTarget (sectionAt (cut r w) t) (sectionAt A t) (sectionAt H t) y =
      Phase.divisionTarget (sectionAt w t) (sectionAt A t) (sectionAt H t) y := by
  have hw : sectionAt (cut r w) t y = sectionAt w t y :=
    localize_eq (sectionAt w t) hy
  have hreal (x : ℝ) : sectionAt (cut r w) t (x : ℂ) = sectionAt w t (x : ℂ) :=
    localize_real ha (sectionAt w t) x
  have hmean (f : Phase.PhaseFn) :
      Phase.phaseMean (f / sectionAt (cut r w) t) =
        Phase.phaseMean (f / sectionAt w t) := by
    unfold Phase.phaseMean
    apply congrArg (fun c : ℂ => (period : ℂ)⁻¹ * c)
    apply intervalIntegral.integral_congr
    intro x _
    change f (x : ℂ) / sectionAt (cut r w) t (x : ℂ) =
      f (x : ℂ) / sectionAt w t (x : ℂ)
    rw [hreal x]
  have hc :
      Phase.divisionConstant (sectionAt (cut r w) t) (sectionAt A t) (sectionAt H t) =
        Phase.divisionConstant (sectionAt w t) (sectionAt A t) (sectionAt H t) := by
    unfold Phase.divisionConstant
    rw [hmean (sectionAt H t - sectionAt A t), hmean (1 : Phase.PhaseFn)]
  unfold Phase.divisionTarget Phase.divisionQuotient
  rw [hc, hw]

end Joint

end TwistBand
