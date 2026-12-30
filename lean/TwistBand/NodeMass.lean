-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeExpansion

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

private lemma sum_interior_le {q : ℕ} (f g k : ℕ → ℝ)
    (hf : f 0 = 0) (hg : 0 ≤ g 0) (hk : ∀ j, 0 ≤ k j)
    (h : ∀ j, 0 < j → j < q → f j ≤ g j + k (j-1)) :
    (∑ j ∈ Finset.range q, f j) ≤
      (∑ j ∈ Finset.range q, g j) + ∑ j ∈ Finset.range q, k j := by
  cases q with
  | zero => simp
  | succ n =>
    have hf' : (∑ j ∈ Finset.range (n+1), f j) =
        ∑ j ∈ Finset.range n, f (j+1) := by
      rw [Finset.sum_range_succ']
      simp only [hf, add_zero, zero_add]
    have hg' : (∑ j ∈ Finset.range n, g (j+1)) ≤
        ∑ j ∈ Finset.range (n+1), g j := by
      rw [Finset.sum_range_succ']
      linarith only [hg]
    have hk' : (∑ j ∈ Finset.range n, k j) ≤
        ∑ j ∈ Finset.range (n+1), k j := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (hk n)
    rw [hf']
    refine le_trans ?_ (add_le_add hg' hk')
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    simpa only [Nat.add_sub_cancel] using
      h (j+1) (Nat.succ_pos j) (Nat.succ_lt_succ (Finset.mem_range.mp hj))

theorem sum_force {X E : Vec} {B : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hB : 0 ≤ B) (hd : 0 < d)
    (hx : size p.q X b) (he : mass p.q E c) (hs : size p.q D u)
    (h : ∀ j, 0 < j → j < p.q → ‖p.force y D j‖ ≤
      ‖E j‖ + 4/d * ‖X (j-1)‖ * ‖D (j-1)‖ +
      B * (‖D (j-1)‖^2 + ‖D j‖^2)) :
    mass p.q (p.force y D) (c+4/d*b*u+2*B*u^2) := by
  have hsum := sum_interior_le (q := p.q)
    (fun j => ‖p.force y D j‖)
    (fun j => ‖E j‖ + B * ‖D j‖^2)
    (fun j => 4/d * (‖X j‖ * ‖D j‖) + B * ‖D j‖^2)
    (by simp [Problem.force])
    (by positivity)
    (by intro j; positivity)
    (by
      intro j hj hjq
      refine le_trans (h j hj hjq) ?_
      exact le_of_eq (by ring))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, pow_two] at hsum
  have hcross := Chain.size_cross hb hu hx hs
  have hsquare := Chain.size_cross hu hu hs hs
  have h4 : 0 ≤ 4/d := by positivity
  have hcross' := mul_le_mul_of_nonneg_left hcross h4
  have hsquare' := mul_le_mul_of_nonneg_left hsquare hB
  unfold Chain.mass at he ⊢
  refine le_trans hsum ?_
  refine le_trans (add_le_add (add_le_add he hsquare')
    (add_le_add hcross' hsquare')) ?_
  exact le_of_eq (by ring)

end Node

end TwistBand
