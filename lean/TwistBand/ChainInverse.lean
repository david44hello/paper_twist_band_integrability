-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainSolve
public import TwistBand.ChainUnique
public import TwistBand.ChainDen
public import TwistBand.ChainCauchy
public import TwistBand.ChainConstant
public import TwistBand.ChainPrimitive
public import TwistBand.ChainSum
public import TwistBand.ChainBound
public import TwistBand.ChainLinear
public import TwistBand.ChainAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain

variable {q : ℕ} {a B F D G : Vec} {M b c : ℝ}

theorem size.const (q : ℕ) {z : ℂ} (h : ‖z‖ ≤ b) :
    size q (fun _ => z) b := by
  unfold size
  simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (Nat.cast_nonneg (α:=ℝ) q)

theorem size.plus (hd : size q D b) (hf : size q F c) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    size q (D+F) (b+c) := size_add hd hf (size_cross hb hc hd hf)

theorem size.scale (hd : size q D b) (hm : 0 ≤ M)
    (hf : ∀ j < q, ‖F j‖ ≤ M*‖D j‖) : size q F (M*b) := by
  unfold size at *
  calc
    _ ≤ ∑ j ∈ Finset.range q, M^2 * ‖D j‖^2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf j (Finset.mem_range.mp hj)) 2
    _ = M^2 * ∑ j ∈ Finset.range q, ‖D j‖^2 := by rw [Finset.mul_sum]
    _ ≤ M^2 * (q*b^2) := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ = _ := by ring

theorem size.neg (hd : size q D b) : size q (-D) b := by
  simpa [size] using hd

theorem size.mono (hd : size q D b) (hb : 0 ≤ b) (hc : b ≤ c) : size q D c :=
  hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hc 2) (by positivity))

theorem size.nodes (hd : size q D b) (hb : 0 ≤ b) : ∀ j ≤ q, ‖integrate D j‖ ≤ q*b :=
  (primitive_bound hb (size_bound hb hd).1).2

/-- Dirichlet estimate with normalized square and absolute sums. -/
theorem inverse_bound (hq : 0 < q) (hm : 1 ≤ M) (ha : positive q M a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : size q B b) (hF : mass q F c) :
    size q (solve q a B F) (multiplier M * (b+q*c)) := by
  let G := primitive B F
  let v := b+q*c
  have hv : 0 ≤ v := by unfold v; positivity
  have hG : size q G v := by
    unfold v
    rw [add_comm]
    exact (primitive_bound hc hF).1.plus hB.neg (by positivity) hb
  have hC := balance_bound hq hm hv ha (size_bound hv hG).1 (denom hq hm ha).1
  have ht := hG.plus (size.const q hC) hv (by positivity)
  rw [show multiplier M*(b+q*c) = M*(v+M^2*v) by unfold multiplier v; ring]
  refine ht.scale (zero_le_one.trans hm) ?_
  intro j hj
  rw [solve,if_pos hj,div_eq_mul_inv,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (ha j hj).2 (norm_nonneg _)

/-- The zero endpoint condition removes the only additive ambiguity. -/
theorem dirichlet (hq : 0 < q) (hm : 1 ≤ M) (ha : positive q M a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : size q B b) (hF : mass q F c) :
    let D := solve q a B F
    let r := multiplier M * (b+q*c)
    fixed q D ∧ system q a B F D ∧ size q D r ∧
      (∀ j ≤ q, ‖integrate D j‖ ≤ q*r) ∧
      ∀ G, fixed q G → system q a B F G → G = D := by
  obtain ⟨_,h0,ha'⟩ := denom hq hm ha
  obtain ⟨hf,hs⟩ := fixed_solve h0 ha' B F
  have hd := inverse_bound hq hm ha hb hc hB hF
  exact ⟨hf,hs,hd,hd.nodes (by unfold multiplier; positivity),
    fun _ hg ht => fixed_unique h0 ha' hg hf ht hs⟩

end Chain

end TwistBand
