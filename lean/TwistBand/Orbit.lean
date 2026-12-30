-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Exceptional
public import TwistBand.ReturnMap
public import TwistBand.Commuting
public import TwistBand.TwistOrder
public import TwistBand.NormalizeInverse

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

def momentum (L : ComplexPlane → ℂ) (V : ℝ → ℝ) (α y : ℝ) :=
  (L₁ L (V y) (V (y+α))).re

def stationary (L : ComplexPlane → ℂ) (V : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ y, L₁ L (V y) (V (y+α)) + L₂ L (V (y-α)) (V y) = 0

/-- Evaluation of a stationary lift gives an orbit of the original map. -/
theorem orbit_of_stationary {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {V : ℝ → ℝ} {α : ℝ} (h : Generating F U Ω L)
    (pairs : ∀ y, ((V y : ℂ),(V (y+α) : ℂ)) ∈ Ω)
    (he : stationary L V α) (y : ℝ) :
    F (V y, momentum L V α y) = (V (y+α), momentum L V α (y+α)) := by
  have ht := he (y+α)
  rw [add_sub_cancel_right] at ht
  have ht' := congrArg Complex.re (eq_neg_of_add_eq_zero_left ht)
  rw [Complex.neg_re] at ht'
  exact (h.real _ _ (pairs y)).2.2.trans (Prod.ext rfl ht'.symm)

/-- A positive-speed stationary lift determines an analytic invariant graph. -/
theorem circle_of_stationary {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {V : ℝ → ℝ} {α : ℝ} (h : Generating F U Ω L)
    (pairs : ∀ y, ((V y : ℂ),(V (y+α) : ℂ)) ∈ Ω)
    (he : stationary L V α) (ha : AnalyticOnNhd ℝ V univ)
    (hs : ∀ y, 0 < deriv V y) (hl : Lift V)
    (hp : AnalyticOnNhd ℝ (momentum L V α) univ)
    (hp' : Function.Periodic (momentum L V α) period) :
    ∃ δ, InvariantGraph F δ ∧ BaseConjugacy (successor F δ) α V ∧
      AnalyticOnNhd ℝ δ univ ∧ ∀ y, δ (V y) = momentum L V α y := by
  have hb := base_lift_bilipschitz V ha hs hl
  obtain ⟨e,eq,_,_,_⟩ := slope_lift_homeomorph hb hl
  have onto : Function.Surjective V := eq ▸ e.surjective
  obtain ⟨δ,hd, hper,heq⟩ := analytic_circle_graph ha hp hs hl onto hp'
  have horb (y : ℝ) : F (V y,δ (V y)) = (V (y+α),δ (V (y+α))) := by
    rw [heq,heq]
    exact orbit_of_stationary h pairs he y
  refine ⟨δ,⟨continuousOn_univ.mp hd.continuousOn,hper,?_⟩,⟨hl,hb,onto,?_⟩,hd,heq⟩
  · intro x
    obtain ⟨y,rfl⟩ := onto x
    unfold successor
    rw [horb]
  · intro y
    exact congrArg Prod.fst (horb y)

end TwistBand
