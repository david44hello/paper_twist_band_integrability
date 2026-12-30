-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Centered
public import TwistBand.NodePos
public import TwistBand.NodeSystem
public import TwistBand.NodeAnalytic
public import TwistBand.NodeArg
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

private lemma offset_integrate_succ (G : Vec) (j : ℕ) :
    integrate G (j+1) = integrate G j + G j := by
  unfold integrate
  rw [Finset.sum_range_succ]

private lemma offset_integrate_rotate {q : ℕ} (D : Vec) :
    ∀ j < q, integrate (rotate q D) j = integrate D (j+1) - D 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [integrate]
  | succ j ih =>
    intro hj
    have hj' : j < q := Nat.lt_trans (Nat.lt_succ_self j) hj
    have hr : rotate q D j = D (j+1) := by
      rw [rotate, if_pos hj', Nat.mod_eq_of_lt hj]
    change integrate (rotate q D) (j+1) = integrate D ((j+1)+1) - D 0
    rw [offset_integrate_succ (rotate q D) j, ih hj',
      offset_integrate_succ D (j+1), hr]
    ring

private lemma offset_gauge_rotate {q : ℕ} (hq : 0 < q) (hf : fixed q D) :
    gauge q (rotate q D) = gauge q D - D 0 := by
  have hz : (∑ j ∈ Finset.range q, D j) = 0 := hf.1
  have htot : total q (integrate (rotate q D)) =
      total q (integrate D) - (q : ℂ) * D 0 := by
    change (∑ j ∈ Finset.range q, integrate (rotate q D) j) =
      (∑ j ∈ Finset.range q, integrate D j) - (q : ℂ) * D 0
    calc
      _ = ∑ j ∈ Finset.range q, (integrate D j + D j - D 0) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [offset_integrate_rotate D j (Finset.mem_range.mp hj),
          offset_integrate_succ D j]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hz, add_zero,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hq' : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hq)
  unfold gauge
  rw [htot, sub_div, mul_comm (q : ℂ) (D 0), mul_div_assoc,
    div_self hq', mul_one]

theorem shifted_offset {q : ℕ} (hq : 0 < q) (hf : fixed q D) :
    ∀ j < q, offset q (rotate q D) j = offset q D (j+1) := by
  intro j hj
  unfold offset
  rw [offset_integrate_rotate D j hj, offset_gauge_rotate hq hf]
  ring

end Node

end TwistBand
