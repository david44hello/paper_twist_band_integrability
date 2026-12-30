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
theorem mean_removed {F : Fn} {N : ℕ} {w : ℝ}
    (hm : coefficient (row F 0) 0 = 0) :
    (fun z => Poisson.project w N F z) =
    polynomial N (fun n => factor w N n * coefficient (row F 0) n) := by
  funext z
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]
    omega
  simpa only [Poisson.project, polynomial, Projected.support, factor, hm,
    mul_zero, zero_mul, zero_add] using
    (Finset.add_sum_erase (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun n : ℤ => factor w N n * coefficient (row F 0) n * wave n z) h0).symm

end Testing

end TwistBand
