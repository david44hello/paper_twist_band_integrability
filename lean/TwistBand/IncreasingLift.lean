-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Region
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem strictMono_of_injective_lift {f : ℝ → ℝ}
    (hc : Continuous f) (hl : Lift f) (hinj : Function.Injective f) :
    StrictMono f := by
  intro x y hxy
  have hp : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  have hxp : x < x + period := by linarith
  have hfx : f x ≤ f (x + period) := by
    rw [hl x]
    linarith
  by_contra! hy
  have hmem : f x ∈ Icc (f y) (f (x + period)) := ⟨hy, hfx⟩
  rcases le_total y (x + period) with hle | hle
  · obtain ⟨z, hz, he⟩ := intermediate_value_Icc hle hc.continuousOn hmem
    exact (lt_of_lt_of_le hxy hz.1).ne (hinj he).symm
  · obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hle hc.continuousOn hmem
    exact (lt_of_lt_of_le hxp hz.1).ne (hinj he).symm

theorem increasing_successor {F : Plane → Plane} {U : Set Plane} {γ : ℝ → ℝ}
    (h : Twist F U) (hi : graphIn U γ) (hg : InvariantGraph F γ) :
    Continuous (successor F γ) ∧ Lift (successor F γ) ∧ StrictMono (successor F γ) := by
  have hc : Continuous (successor F γ) := by
    have hgraph : Continuous (fun x : ℝ => (x, γ x)) :=
      continuous_id.prodMk hg.1
    have hcomp : Continuous (fun x : ℝ => F (x, γ x)) :=
      h.analytic.continuousOn.comp_continuous hgraph hi
    exact hcomp.fst
  have hl : Lift (successor F γ) := by
    intro x
    change (F (x + period, γ (x + period))).1 = (F (x, γ x)).1 + period
    rw [hg.2.1 x]
    exact congrArg Prod.fst (h.equivariant (x, γ x) (hi x))
  have hinj : Function.Injective (successor F γ) := by
    obtain ⟨G, _, hG⟩ := h.inverse
    intro x y hxy
    have he : F (x, γ x) = F (y, γ y) := by
      apply Prod.ext
      · exact hxy
      · rw [hg.2.2 x, hg.2.2 y, hxy]
    have hpair : (x, γ x) = (y, γ y) := by
      calc
        (x, γ x) = G (F (x, γ x)) := (hG (hi x)).symm
        _ = G (F (y, γ y)) := congrArg G he
        _ = (y, γ y) := hG (hi y)
    exact congrArg Prod.fst hpair
  exact ⟨hc, hl, strictMono_of_injective_lift hc hl hinj⟩

end TwistBand
