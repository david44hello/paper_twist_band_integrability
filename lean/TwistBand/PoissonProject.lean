-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Poisson
public import TwistBand.WaveReproduce

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division
open scoped ComplexConjugate
variable {d r v B : ℝ} {N : ℕ} {f g : ℝ → ℂ}
theorem projected_coeff {F : Fn} (hd : 0 < d)
    (ht : ∀ n, n ∉ Finset.Icc (-(N:ℤ)) (N:ℤ) → low d N n = 0)
    (hs : shiftLaw F r) (hv : |v| ≤ r) (n : ℤ) :
    coefficient (row (project d N F) v) n = (low d N n:ℂ) * coefficient (row F v) n := by
  calc
    coefficient (row (project d N F) v) n =
        (low d N n : ℂ) * coefficient (row F 0) n * Real.exp (-v * n) := by
      exact coefficient_wave_sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun m => (low d N m : ℂ) * coefficient (row F 0) m) v n (by
          intro hn
          simp [ht n hn])
    _ = (low d N n : ℂ) * coefficient (row F v) n := by
      rw [hs v hv n, mul_assoc, show -v * (n : ℝ) = -(n : ℝ) * v by ring]

end Poisson

end TwistBand
