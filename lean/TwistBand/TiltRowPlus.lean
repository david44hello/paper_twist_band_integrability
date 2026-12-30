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
theorem row_one_plus {f g : Fn} (hf : ContinuousOn f (strip r)) (hg : ContinuousOn g (strip r))
    (h1 : rowBound 1 f r b) (h2 : rowBound 1 g r c) :
    rowBound 1 (f+g) r (b+c) := by
  refine row_one_to_bound (g := f + g) (hf.add hg) (by intro z _; rfl) ?_
  intro v hv
  exact Phase.LOne.add (row_one_of_bound hf hv h1) (row_one_of_bound hg hv h2)

end Tilt

end TwistBand
