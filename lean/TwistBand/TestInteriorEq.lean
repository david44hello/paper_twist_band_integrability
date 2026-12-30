-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltSample
public import TwistBand.TiltShiftCoeff
public import TwistBand.TiltLocal
public import TwistBand.Stage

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
open Testing Disk
variable {τ g h j : ℝ} {G X Y E : Trial} {f : Fn}
theorem near_equations {c : Trial} (hr : 0 < r)
    (pt : Point L V R c G X Y E f a r τ x b g) :
    ∀ᶠ z in 𝓝 (a:ℂ), ∀ y : ℝ,
      E y z = backward (sectionAt X z - sectionAt (forward H - G) z) z y +
         (Y + (diff H + R)) y z := by
  filter_upwards [pt.sample.eqn] with z hz
  intro y
  have hback (p : Fn) : backward p z y = p y - p ((y : ℂ) - z) := by
    rfl
  rw [hz y]
  simp only [hback, Pi.add_apply, Pi.sub_apply, sectionAt, forward, diff]
  rw [show (y : ℂ) - z + z / 2 = (y : ℂ) - z / 2 by ring]
  ring

end Tilt

end TwistBand
