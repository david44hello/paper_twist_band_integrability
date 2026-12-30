-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.PatchAlgebra
public import TwistBand.PatchGood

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
theorem euler_means (gen : Generating F U Ω L)
    (p : Patch L Ω γ S V α r d a M) (ha : 0 ≤ a) (hd : 0 < d) (hr : 6*d < r) :
    vanishes (Jet.E L V) α d := by
  have hV : Shape α r d V := by
    cases p
    first
    | assumption
    | constructor <;> assumption
  have hs : Shape α (r-d) d V :=
    hV.shrink (sub_le_self r hd.le) le_rfl
  have hf : fits Ω α (r-d) d V :=
    (Joint.coeff_good (r' := r-d) p ha hd.le (by linarith)).1
  intro t ht
  exact Joint.euler_zero gen hs hd (by linarith) hf ht

end Tilt

end TwistBand
