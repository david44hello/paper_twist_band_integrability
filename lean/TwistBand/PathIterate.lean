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
theorem rotate_component {q : ℕ} (hq : 0 < q) {W : ℂ → Vec} {t : ℝ}
    (hw : ∀ y ∈ openStrip r, W (y+t) = rotate q (W y)) (hy : y ∈ openStrip r)
    {n j : ℕ} (hj : n+j < q) : W (y+n*(t:ℂ)) j = W y (n+j) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have hjq : j < q := by omega
    have hj' : j + 1 < q := by omega
    have hstrip : y + n * (t : ℂ) ∈ openStrip r := by
      simpa [openStrip, Complex.mul_im] using hy
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hw _ hstrip,
      rotate, if_pos hjq, Nat.mod_eq_of_lt hj']
    rw [show n.succ + j = n + (j + 1) by omega]
    exact ih (j := j + 1) (by omega)

end Node

end TwistBand
