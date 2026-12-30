-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem root_compatible {V : Trial} {a : ℝ} (h : ∀ x : ℝ, V x a = 0)
    (hj : ∀ k : ℤ, wave k a = 1 → HasDerivAt (coeffs V k) 0 (a:ℂ))
    (n : ℤ) (hm : m n a = 0 → wave n a = 1) :
    coeffs V n a = 0 ∧ (m n a = 0 → HasDerivAt (coeffs V n) 0 (a:ℂ)) := by
  constructor
  · simp [coeffs, coefficient, h]
  · intro hz
    exact hj n (hm hz)

end Testing

end TwistBand
