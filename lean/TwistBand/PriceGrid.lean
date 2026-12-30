-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts
public import TwistBand.TiltUpdate

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}
theorem test_price (hP : 2 ≤ P) (hN : (N:ℝ) ≤ P)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : 0 ≤ g') (hh : 0 ≤ h)
    (hM : 1 ≤ M) (he : 0 < e)
    (ht : Real.exp (-δ*N) ≤ e) :
    M*testCharge N (disk P) δ (x*e^2) (y*e^2+h*e^2) (2*(h*e+g'*e)) ≤
      M*(2*(2*(x+grid P (y+h))+3*(2*(2*(h+g')))))*e^2 := by
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := by linarith
  have hdiv (w : ℝ) : w / (disk P / 2) = 128 * P^4 * w := by
    unfold disk radius
    field_simp <;> ring
  calc
    M*testCharge N (disk P) δ (x*e^2) (y*e^2+h*e^2) (2*(h*e+g'*e))
        ≤ M*(2*(2*(x*e^2+grid P (y*e^2+h*e^2))+
            3*e*(2*(2*(h*e+g'*e))))) := by
          unfold testCharge rowCharge grid
          rw [hdiv]
          gcongr
    _ = M*(2*(2*(x+grid P (y+h))+3*(2*(2*(h+g')))))*e^2 := by
          unfold grid
          ring

end Tilt.Price

end TwistBand
