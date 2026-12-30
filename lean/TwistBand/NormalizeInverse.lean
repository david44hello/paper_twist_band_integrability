-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem analyticAt_invFun_of_local {V g : ℝ → ℝ} {x : ℝ}
    (hi : Function.Injective V)
    (hr : ∀ᶠ z in 𝓝 x, V (g z) = z)
    (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (Function.invFun V) x := by
  apply hg.congr
  filter_upwards [hr] with z hz
  exact (Function.leftInverse_invFun hi (g z)).symm.trans
    (congrArg (Function.invFun V) hz)

private theorem analyticAt_invFun_of_pos {V : ℝ → ℝ} {y : ℝ}
    (ha : AnalyticAt ℝ V y) (hs : 0 < deriv V y)
    (hi : Function.Injective V) :
    AnalyticAt ℝ (Function.invFun V) (V y) := by
  have hd : HasStrictDerivAt V (deriv V y) y := by
    first
    | exact ha.hasStrictDerivAt
    | exact ha.hasStrictFDerivAt.hasStrictDerivAt
    | have hc : ContDiffAt ℝ 1 V y := ha.contDiffAt
      exact hc.hasStrictDerivAt le_rfl
  have hne : deriv V y ≠ 0 := ne_of_gt hs
  refine analyticAt_invFun_of_local hi (hd.eventually_right_inverse hne) ?_
  first
  | exact ha.analyticAt_localInverse (hd.hasStrictFDerivAt_equiv hne)
  | exact ha.analyticAt_localInverse hd hne
  | apply ha.analyticAt_localInverse <;>
      first
      | assumption
      | exact hd.hasStrictFDerivAt_equiv hne
      | exact (hd.hasStrictFDerivAt_equiv hne).hasFDerivAt
      | convert hd.hasStrictFDerivAt using 1
        ext z
        simp [mul_comm]

theorem analytic_circle_graph {V P : ℝ → ℝ} (ha : AnalyticOnNhd ℝ V univ)
    (hp : AnalyticOnNhd ℝ P univ) (hs : ∀ y, 0 < deriv V y)
    (hl : Lift V) (hu : Function.Surjective V)
    (hper : Function.Periodic P period) :
    ∃ γ : ℝ → ℝ, AnalyticOnNhd ℝ γ univ ∧ Function.Periodic γ period ∧
      ∀ y : ℝ, γ (V y) = P y := by
  have hm : StrictMono V := strictMono_of_deriv_pos hs
  have hb : Function.Bijective V := ⟨hm.injective, hu⟩
  have hleft : Function.LeftInverse (Function.invFun V) V :=
    Function.leftInverse_invFun hb.1
  let γ : ℝ → ℝ := P ∘ Function.invFun V
  have hγ (y : ℝ) : γ (V y) = P y := by
    change P (Function.invFun V (V y)) = P y
    rw [hleft y]
  refine ⟨γ, ?_, ?_, hγ⟩
  · intro x _
    obtain ⟨y, rfl⟩ := hb.2 x
    have hinv : AnalyticAt ℝ (Function.invFun V) (V y) :=
      analyticAt_invFun_of_pos (ha y (mem_univ y)) (hs y) hb.1
    exact (hp (Function.invFun V (V y)) (mem_univ _)).comp hinv
  · intro x
    obtain ⟨y, rfl⟩ := hb.2 x
    rw [← hl y, hγ (y + period), hγ y]
    exact hper y

end TwistBand
