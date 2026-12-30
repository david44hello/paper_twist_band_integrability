-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltUpdate
public import TwistBand.SlabLift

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
theorem taylor_formula {y : ℂ}
    (hV : DifferentiableAt ℂ (sectionAt V t) (y+W y t))
    (hW : DifferentiableAt ℂ (sectionAt W t) y) :
    let p := trialStep L V W t
    let z := y+W y t
    Jet.E L (reparam V W) y t = deriv p.g y *
      (Jet.E L V z t + skew L V (z+t/2) t * diff W (y+t/2) t -
        skew L V (z-t/2) t * diff W (y-t/2) t +
          (p.forwardRem y + p.backwardRem y)) := by
  let p := trialStep L V W t
  have hb : p.b = t := rfl
  have ht : p.t = t := rfl
  have ha (u : ℂ) : p.a u = skew L V (u+t/2) t := by
    change coeff L (sectionAt V t) t u =
      coeff L (sectionAt V t) t (u+t/2-t/2)
    rw [show u+t/2-t/2 = u by ring]
  have hD (u : ℂ) : p.D u = diff W (u+t/2) t := by
    rw [p.D_same rfl]
    change W (u+t) t - W u t =
      W (u+t/2+t/2) t - W (u+t/2-t/2) t
    rw [show u+t/2+t/2 = u+t by ring,
        show u+t/2-t/2 = u by ring]
  have hhalf (u : ℂ) : u-t+t/2 = u-t/2 := by ring
  have h := p.taylor_at y hV hW
  simp only [ha, hD, hb, ht, hhalf] at h
  exact h

end Tilt

end TwistBand
