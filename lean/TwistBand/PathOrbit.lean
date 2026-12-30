-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.CenterGauge
public import TwistBand.CenterAnalytic
public import TwistBand.CenterOffsets
public import TwistBand.PathPeriodic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem orbit_formula {W : ℂ → Vec} (h : Paths p Ω r u W)
    (hd : ∀ x ∈ openStrip r, Phase.delta p.t (correction p W) x = W x 0)
    (hi : ∀ x ∈ openStrip r, ∀ n < p.q, W (x+n*(p.t:ℂ)) 0 = W x n)
    (hy : y ∈ openStrip r) (j : ℕ) (hj : j ≤ p.q) :
    p.nodes y (W y) j =
      p.V ((y+j*(p.t:ℂ)) + correction p W (y+j*(p.t:ℂ))) := by
  have horbit : ∀ n : ℕ, n ≤ p.q →
      correction p W (y+n*(p.t:ℂ)) =
        correction p W y + integrate (W y) n := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [integrate]
    | succ k ih =>
        intro hk
        have hlt : k < p.q := hk
        have hstrip : y + k*(p.t:ℂ) ∈ openStrip r := by
          change |(y + k*(p.t:ℂ)).im| < r
          simpa [Complex.mul_im] using (show |y.im| < r from hy)
        have hstep := hd (y + k*(p.t:ℂ)) hstrip
        rw [hi y hy k hlt] at hstep
        change correction p W (y + k*(p.t:ℂ) + (p.t:ℂ)) -
          correction p W (y + k*(p.t:ℂ)) = W y k at hstep
        have hphase : y + (k.succ : ℂ)*(p.t:ℂ) =
            y + k*(p.t:ℂ) + (p.t:ℂ) := by
          rw [Nat.cast_succ]
          ring
        have hsum : integrate (W y) k.succ =
            integrate (W y) k + W y k := by
          exact Finset.sum_range_succ (W y) k
        rw [hphase, sub_eq_iff_eq_add.mp hstep, ih hlt.le, hsum]
        ring
  rw [horbit j hj]
  unfold Problem.nodes Problem.val Problem.arg Problem.phase correction
  apply congrArg p.V
  ring

end Node

end TwistBand
