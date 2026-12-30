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
theorem transfer_rows {p : ℕ} {f g : Fn} {c : ℝ} (h : EqOn f g (strip r))
    (h0 : 0 ≤ b) (h1 : b ≤ c) (h2 : rowBound p g r b) :
    rowBound p f r c := by
  intro v hv
  have he : rowPower p f v = rowPower p g v := by
    unfold rowPower
    apply congrArg (fun x : ℝ => x / period)
    apply intervalIntegral.integral_congr
    intro x _
    have hx : (x : ℂ) + (v : ℂ) * Complex.I ∈ strip r := by
      simpa [strip] using hv
    exact congrArg (fun z : ℂ => ‖z‖ ^ p) (h hx)
  rw [he]
  exact (h2 v hv).trans (pow_le_pow_left₀ h0 h1 p)

end Joint

end TwistBand
