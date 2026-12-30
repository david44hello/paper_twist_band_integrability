-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem grouped_sum (J : Finset ℤ) (g : ℤ → ℤ) (b : ℤ → ℝ) {A : ℝ}
    (h : ∀ s : Finset ℤ, s ⊆ J → (∀ i ∈ s, ∀ j ∈ s, g i = g j) →
      ∑ i ∈ s, b i ≤ A) :
    ∑ i ∈ J, b i ≤ ((J.image g).card:ℝ)*A := by
  calc
    ∑ i ∈ J, b i =
        ∑ k ∈ J.image g, ∑ i ∈ J with g i = k, b i := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro i hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    _ ≤ ∑ _k ∈ J.image g, A := by
      refine Finset.sum_le_sum fun k _ => ?_
      apply h
      · exact Finset.filter_subset _ _
      · intro i hi j hj
        exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    _ = ((J.image g).card : ℝ) * A := by
      rw [Finset.sum_const, nsmul_eq_mul]

end Disk

end TwistBand
