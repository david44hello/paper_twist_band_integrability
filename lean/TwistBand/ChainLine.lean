-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainPair
public import TwistBand.ChainInterp
public import TwistBand.ChainLength

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain

/-- Scalar Cauchy estimate against a fixed test vector, keeping the
normalized square norm instead of paying a factor for the number of nodes. -/
theorem test_line {U : Set ℂ} {q : ℕ} {r b : ℝ} {T : ℂ → Vec → Vec}
    (h : MapData q r U T) {y : ℂ} (hy : y ∈ U)
    {D G : Vec} (hD : fixed q D) (hG : fixed q G)
    (hg : size q G r) (hb : 0 < b) (hb' : b ≤ 2*r) (hh : size q (D-G) b)
    (X : Vec) :
    ‖pair q X (T y D) - pair q X (T y G)‖ ≤ q*length q X*(b/2) := by
  let f : ℂ → ℂ := fun z => pair q X (T y (interp D G z))
  have hr := h.radius
  have inside := fun {z : ℂ} (hz : z ∈ Metric.closedBall (0:ℂ) (1+r/b)) =>
    line_inside hr hD hG hg hb hb' hh hz
  have han : AnalyticOnNhd ℂ f (Metric.closedBall (0:ℂ) (1+r/b)) := by
    intro z hz
    have ht := h.an y hy (z:=z) (fun _ => y) (interp D G) rfl analyticAt_const
      (inside hz).1 (inside hz).2 (by
        intro j
        change AnalyticAt ℂ (fun w => G j + w * (D j-G j)) z
        fun_prop)
    unfold f pair
    apply Finset.analyticAt_fun_sum
    exact fun j _ => analyticAt_const.mul (ht j)
  have hnorm (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) (1+r/b)) :
      ‖f z‖ ≤ q*length q X*(r/2) :=
    pair_bound (exact_length h.count X).1 (half_pos hr).le (exact_length h.count X).2
      (h.maps y hy _ (inside hz).1 (inside hz).2).2
  have hbound := (Disk.derivative_disk (div_pos hr hb) zero_le_one han hnorm).2
    1 (by simp [Metric.mem_closedBall]) 0 (by simp [Metric.mem_closedBall])
  have hzero : interp D G 0 = G := by simp [interp]
  have hone : interp D G 1 = D := by simp [interp,add_comm]
  dsimp only [f] at hbound
  rw [hone,hzero,sub_zero,norm_one,mul_one] at hbound
  exact hbound.trans (by field_simp; exact le_rfl)

end Chain

end TwistBand
