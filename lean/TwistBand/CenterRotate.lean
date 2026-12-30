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

private lemma sum_rotate_values {α : Type*} [AddCommMonoid α]
    {q : ℕ} (hq : 0 < q) (D : Vec) (f : ℂ → α) :
    (∑ j ∈ Finset.range q, f (rotate q D j)) =
      ∑ j ∈ Finset.range q, f (D j) := by
  cases q with
  | zero => exact (Nat.lt_irrefl 0 hq).elim
  | succ n =>
    have hsum :
        (∑ j ∈ Finset.range n, f (rotate (n+1) D j)) =
          ∑ j ∈ Finset.range n, f (D (j+1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      have hlt : j < n+1 := Nat.lt_succ_of_lt hj'
      have hnext : j+1 < n+1 := Nat.succ_lt_succ hj'
      rw [rotate, if_pos hlt, Nat.mod_eq_of_lt hnext]
    have hlast : rotate (n+1) D n = D 0 := by
      rw [rotate, if_pos (Nat.lt_succ_self n), Nat.mod_self]
    rewrite [Finset.sum_range_succ, hsum, hlast, Finset.sum_range_succ']
    ac_rfl

theorem rotate_fixed {q : ℕ} (hq : 0 < q) (hf : fixed q D) (hs : size q D u) :
    fixed q (rotate q D) ∧ size q (rotate q D) u := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have ht : total q (rotate q D) = total q D :=
      sum_rotate_values hq D (fun z => z)
    exact ht.trans hf.1
  · intro j hj
    rw [rotate, if_neg (Nat.not_lt.mpr hj)]
  · unfold size at hs ⊢
    calc
      (∑ j ∈ Finset.range q, ‖rotate q D j‖^2) =
          ∑ j ∈ Finset.range q, ‖D j‖^2 :=
        sum_rotate_values hq D (fun z => ‖z‖^2)
      _ ≤ q*u^2 := hs

end Node

end TwistBand
