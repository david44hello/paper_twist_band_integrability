-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Completion
public import TwistBand.NoVertical

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- A regular analytic parametrization of invariant graphs automatically
has positive horizontal speed. -/
theorem LeafChart.regular {F Φ : Plane → Plane} {D J T : Set ℝ}
    {γ : ℝ → ℝ → ℝ} {U : Set Plane}
    (chart : LeafChart F J γ T Φ) (tw : Twist F U) (b : Band F U D γ)
    (sub : J ⊆ D) : FrequencyChart F J γ T Φ := by
  obtain ⟨ρ,hρ,he⟩ := chart.leaves
  have hi : MapsTo Φ (cylinder T) U := by
    rintro ⟨y,t⟩ ht
    change t ∈ T at ht
    have hin := b.inside (ρ t) (sub (hρ.mapsTo ht)) (chartBase Φ t y)
    rw [← he t ht y] at hin
    exact hin
  refine ⟨chart.interval,chart.analytic,chart.inverse,chart.leaves,chart.degree,
    chart.onto,?_,chart.dynamics⟩
  apply no_vertical tw chart.interval.op chart.analytic hi chart.inverse chart.dynamics
  intro t ht
  have hc : Continuous (chartBase Φ t) :=
    (chart.analytic.continuousOn.comp_continuous
      (show Continuous (fun y : ℝ => (y,t)) from continuous_id.prodMk continuous_const)
      (fun _ => ht)).fst
  apply strictMono_of_injective_lift hc (chart.degree t ht)
  intro x y hxy
  have hpair : Φ (x,t) = Φ (y,t) := by
    refine Prod.ext hxy ?_
    rw [he t ht x, he t ht y, hxy]
  obtain ⟨Ψ,_,hinv⟩ := chart.inverse
  have heq : (x,t) = (y,t) := (hinv (show (x,t) ∈ cylinder T from ht)).symm.trans
    ((congrArg Ψ hpair).trans (hinv (show (y,t) ∈ cylinder T from ht)))
  exact congrArg Prod.fst heq

/-- Corollary 1.2, deduced from Theorem 1.1 and Chen's rational-leaf theorem. -/
theorem corollary_1_2 (main : Theorem11) (chen : ChenRational) : Corollary12 := by
  apply corollary_of_charts main
  intro F U D γ tw b c hc α V ha hV
  obtain ⟨J,sub,hJ,hc',T,Φ,chart⟩ := chen F U D γ tw b c hc α V ha hV
  exact ⟨J, sub, hJ, hc', frequency_to_action tw b sub (chart.regular tw b sub)⟩

end TwistBand
