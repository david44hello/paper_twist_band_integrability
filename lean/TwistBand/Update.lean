-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Fixed Division

theorem exact_pair_update {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {V A R w : Fn} {α r s e k M η : ℝ}
    (h : Prepared L Ω α r s η M k e V A R w) :
    let p := make L α V A R w
    ∀ y ∈ strip (r+η*s), euler L p.W α y = backward p.X α y + p.Y y := by
  intro p y hy
  have hd := mul_pos h.hη h.hs
  have lt2 : r+η*s ≤ r+2*(η*s) := by linarith
  have hsm := mul_le_mul_of_nonneg_right h.small h.hs.le
  have hsmall : ‖w y‖ ≤ η*s/8 := by
    refine (h.hw.size y (le_trans hy lt2)).trans ?_
    linarith only [hsm]
  have hmy : y - α ∈ strip (r+η*s) := by simpa [strip] using hy
  have hgy : p.g y ∈ strip (r+4*(η*s)) := by
    change |(y + w y).im| ≤ _
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans ((add_le_add (show |y.im| ≤ _ from hy)
      ((Complex.abs_im_le_norm _).trans hsmall)).trans (by linarith))
  have hinput : p.InputAt y := by
    refine ⟨(h.hw.regular.1 _ (le_trans hy lt2)).differentiableAt,
      (h.hw.regular.1 _ (le_trans hmy lt2)).differentiableAt,
      (h.hp.lift.an _ hgy).differentiableAt,h.hp.eqn _ hgy⟩
  have eq := p.quadratic_same_at y hinput rfl
  change Phase.euler p.L p.t p.W y = Phase.nabla p.t p.X y + p.Y y
  rw [eq, Phase.nabla_add]
  have hbal : Phase.nabla p.t (p.A + p.a * Phase.delta p.t p.w) y + p.R y = 0 :=
    h.hw.balance y (le_trans hy lt2)
  linear_combination hbal

end TwistBand
