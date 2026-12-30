-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectRow
public import TwistBand.ProjectInputConj

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem polynomial_symmetry {a b : ℤ → ℂ} (N : ℕ)
    (h : ∀ n ∈ support N, a (-n) = conj (b n)) (z : ℂ) :
    polynomial N a (conj z) = conj (polynomial N b z) := by
  have hneg : ∀ n ∈ support N, -n ∈ support N := by
    intro n hn
    simp only [support, Finset.mem_erase, Finset.mem_Icc] at hn ⊢
    omega
  unfold polynomial
  rw [map_sum]
  symm
  refine Finset.sum_bij (fun n _ => -n) (fun n hn => hneg n hn) ?_ ?_ ?_
  · intro n hn m hm hnm
    exact neg_injective hnm
  · intro n hn
    exact ⟨-n, hneg n hn, neg_neg n⟩
  · intro n hn
    rw [map_mul, h n hn]
    simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Int.cast_neg, Complex.ofReal_neg, mul_neg, neg_mul]

end Projected

end TwistBand
