-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Projection

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem input_symmetry {D : ℝ} (hr : 0 ≤ r) (ha : Joint.Field α r D A)
    (ht : ‖t-(α:ℂ)‖ ≤ D) (n : ℤ) :
    coeffs A (-n) (conj t) = conj (coeffs A n t) := by
  have hfun :
      (fun x : ℝ => A x (conj t) * wave (-((-n : ℤ) : ℝ)) x) =
      (fun x : ℝ => conj (A x t * wave (-(n : ℝ)) x)) := by
    funext x
    have hx : ((x : ℂ), t) ∈ closedBox α r D :=
      ⟨by simpa using hr, ht⟩
    have hA : A x (conj t) = conj (A x t) := by
      simpa only [Complex.conj_ofReal] using ha.real ((x : ℂ), t) hx
    rw [Int.cast_neg, neg_neg, map_mul, hA]
    unfold wave
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [Complex.ofReal_neg, neg_mul_neg]
  unfold coeffs coefficient
  rw [hfun, map_div₀, Complex.conj_ofReal]
  simp only [intervalIntegral, integral_conj, map_sub]

end Projected

end TwistBand
