-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.TestSecond
public import TwistBand.TestDeltaSubtract
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}
theorem field_arith (hf : Joint.Field a r d H) (hg : Joint.Field a r d W) :
    Joint.Field a r d (H+W) ∧ Joint.Field a r d (H-W) := by
  constructor
  · constructor
    · intro z hz
      exact (hf.analytic z hz).add (hg.analytic z hz)
    · intro t ht y
      exact congrArg₂ (fun u v : ℂ => u + v) (hf.per t ht y) (hg.per t ht y)
    · intro z hz
      simp only [Pi.add_apply, hf.real z hz, hg.real z hz, map_add]
  · constructor
    · intro z hz
      exact (hf.analytic z hz).sub (hg.analytic z hz)
    · intro t ht y
      exact congrArg₂ (fun u v : ℂ => u - v) (hf.per t ht y) (hg.per t ht y)
    · intro z hz
      simp only [Pi.sub_apply, hf.real z hz, hg.real z hz, map_sub]

end Tilt

end TwistBand
