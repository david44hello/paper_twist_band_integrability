-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem iterate_decay {U : Set ℂ} {T : ℂ → Vec → Vec} (h : MapData q r U T)
    (hl : LipschitzHalf q r U T) (hv : ∀ n, valid q r U (iterate T n)) (n : ℕ) :
    ∀ y ∈ U, size q (iterate T (n+1) y - iterate T n y) (r*(1/2:ℝ)^n) := by
  intro y hy
  have hr := h.radius
  have hs (k : ℕ) : iterate T (k+1) y = T y (iterate T k y) := by
    unfold iterate
    rw [Function.iterate_succ_apply']
  induction n with
  | zero =>
    have hz : iterate T 0 y = 0 := rfl
    rw [hz, sub_zero, pow_zero, mul_one]
    exact ((hv 1).1 y hy).2
  | succ n ih =>
    have hn := (hv n).1 y hy
    have hn' := (hv (n+1)).1 y hy
    have hp : (1/2 : ℝ)^n ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hb : r * (1/2 : ℝ)^n ≤ 2*r := by
      have hle := mul_le_mul_of_nonneg_left hp hr.le
      linarith
    have heq : r * (1/2 : ℝ)^(n+1) = r * (1/2 : ℝ)^n / 2 := by
      rw [pow_succ]
      ring
    rw [hs n, hs (n+1), heq]
    exact hl y hy (iterate T (n+1) y) (iterate T n y)
      hn'.1 hn.1 hn'.2 hn.2 (r * (1/2 : ℝ)^n) (by positivity) hb ih

end Chain

end TwistBand
