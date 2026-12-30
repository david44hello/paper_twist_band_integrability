-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}

private lemma star_mul_self_re (z : ℂ) :
    (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.sq_norm]

theorem pair_test (hq : 0 < q) (hb : 0 ≤ b)
    (h : ‖pair q (D-G) D - pair q (D-G) G‖ ≤ q*length q (D-G)*b) :
    size q (D-G) b := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsum : (pair q (D-G) D - pair q (D-G) G).re =
      ∑ j ∈ Finset.range q, ‖(D-G) j‖ ^ 2 := by
    unfold pair
    rw [← Finset.sum_sub_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← mul_sub]
    exact star_mul_self_re ((D-G) j)
  have hbound : (∑ j ∈ Finset.range q, ‖(D-G) j‖ ^ 2) ≤
      (q : ℝ) * length q (D-G) * b := by
    rw [← hsum]
    exact (Complex.re_le_norm _).trans h
  have hs : 0 ≤ ∑ j ∈ Finset.range q, ‖(D-G) j‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : length q (D-G) ^ 2 =
      (∑ j ∈ Finset.range q, ‖(D-G) j‖ ^ 2) / (q : ℝ) := by
    unfold length
    exact Real.sq_sqrt (div_nonneg hs hq'.le)
  have hlen : length q (D-G) ^ 2 ≤ length q (D-G) * b := by
    rw [hsq, div_le_iff₀ hq']
    calc
      _ ≤ (q : ℝ) * length q (D-G) * b := hbound
      _ = length q (D-G) * b * (q : ℝ) := by ring
  have hl : length q (D-G) ≤ b := by
    by_contra! hlt
    rw [pow_two] at hlen
    exact (mul_lt_mul_of_pos_left hlt (hb.trans_lt hlt)).not_ge hlen
  have hfinal : length q (D-G) ^ 2 ≤ b ^ 2 := by
    calc
      _ ≤ length q (D-G) * b := hlen
      _ ≤ b * b := mul_le_mul_of_nonneg_right hl hb
      _ = b ^ 2 := (pow_two b).symm
  rw [hsq, div_le_iff₀ hq', mul_comm (b ^ 2)] at hfinal
  exact hfinal

end Chain

end TwistBand
