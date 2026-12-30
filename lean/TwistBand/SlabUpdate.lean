-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SlabRows
public import TwistBand.SlabD
public import TwistBand.SlabAj
public import TwistBand.SlabSlope
public import TwistBand.SlabLift
public import TwistBand.SlabTaylorF
public import TwistBand.SlabTaylorB

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step}
  {r a s e M k v : ℝ}

theorem scaled_row (h : Data p Ω r a s e M k) (gen : Generating F U Ω p.L)
    (hv : |v| ≤ r) : Phase.Step.RowInputs p (horizontalRow v) s e (cost M k s a) := by
  refine row_inputs h hv (diff_row h hv) (aj_row h hv) (slope_row h hv) ?_
  intro y hy
  obtain ⟨_,hg,_,_,_,hd,hd'⟩ := distances h y hy
  exact ⟨forward h gen y hy hg hd,backward_bound h gen y hy hg hd'⟩

/-- Finite phase-change estimate, including the two different error norms
and the derivative and value bounds for the change of lift. -/
theorem quadratic (h : Data p Ω r a s e M k) (gen : Generating F U Ω p.L) :
    let C := cost M k s a
    EqOn (Phase.euler p.L p.t p.W)
      (nabla p.t (p.A + p.a * p.D + p.X) + p.R + p.Y) (strip r) ∧
    (∀ y ∈ strip r, ‖p.W y-p.V y‖ ≤ M*k*s*e ∧
      ‖deriv p.W y-deriv p.V y‖ ≤ (2*M*k*s/a)*e) ∧
    ∀ v : ℝ, |v| ≤ r →
      LTwo (horizontalRow v) p.X ((2*C^2+C)*s^2*e^2) ∧
      LOne (horizontalRow v) p.Y ((3*C^4+C^3+3*C^2)*s^3*e^2) := by
  refine ⟨p.quadratic_on _ (input h),?_,?_⟩
  · intro y hy
    exact changes h y hy (distances h y hy).2.1 (dg h y hy).2
  · intro v hv
    have row := scaled_row h gen hv
    exact ⟨Phase.Step.X_bound row,Phase.Step.Y_bound row⟩

theorem update (h : Data p Ω r a s e M k) (gen : Generating F U Ω p.L)
    {H : Fn} (ha : ∀ y ∈ strip (r+a), p.a y ≠ 0)
    (hd : ∀ v : ℝ, |v| ≤ r →
      Phase.Step.DivisionBounds p H (horizontalRow v) s e (cost M k s a)) :
    EqOn (Phase.euler p.L p.t p.W) (nabla p.t (p.newA H) + p.newR H) (strip r) ∧
    ∀ v : ℝ, |v| ≤ r →
      LTwo (horizontalRow v) (p.newA H) (s^2*(Phase.Step.loss (cost M k s a)*e^2)) ∧
      LOne (horizontalRow v) (p.newR H) (s^3*(Phase.Step.loss (cost M k s a)*e^2)) := by
  exact ⟨p.update_on H _ (input h) (fun y hy => ha y (le_trans hy (le_add_of_nonneg_right h.ha.le)))
    (fun y hy => ha _ (distances h y hy).1),
    fun v hv => Phase.Step.updated_pair_bounds (scaled_row h gen hv) (hd v hv)⟩

end Slab

end TwistBand
