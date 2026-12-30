-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Canonical
public import TwistBand.JacAnalytic
public import TwistBand.JacInvariant
public import TwistBand.PositiveMean
public import TwistBand.TwistJacobian

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- Area preservation makes the Jacobian independent of phase. At the minimum
of the periodic ratio of the two horizontal partials, twist fixes its sign. -/
theorem canonical_of_equivariant {F Φ : Plane → Plane} {T : Set ℝ} {U : Set Plane}
    (tw : Twist F U) (hT : Interval T) (han : AnalyticOnNhd ℝ Φ (cylinder T))
    (hi : MapsTo Φ (cylinder T) U)
    (hp : ∀ t ∈ T, ∀ y : ℝ, Φ (y+period,t) = ((Φ (y,t)).1+period,(Φ (y,t)).2))
    (hdyn : ∀ t ∈ T, ∀ y : ℝ, F (Φ (y,t)) = Φ (y+t,t))
    (hspd : ∀ t ∈ T, ∀ y, 0 < deriv (chartBase Φ t) y) : Action T Φ := by
  have ho := hT.op
  have ha := jacobian_analytic ho han
  have hj := invariant_jacobian_constant ho (jac Φ) ha.continuousOn
    (jacobian_period ho hp) (jacobian_invariant tw ho han hi hdyn)
  refine action_of_jacobian T Φ hT (fun t => jac Φ (0,t)) ?_ ?_ hj
  · intro t ht
    exact AnalyticAt.comp (f := fun r : ℝ => ((0:ℝ),r)) (ha (0,t) ht)
      (analyticAt_const.prod analyticAt_id)
  intro t ht
  let X := Prod.fst ∘ Φ
  have hx : ∀ s ∈ T, ∀ y, 0 < dx X (y,s) := hspd
  let z := fun y => dp X (y,t) / dx X (y,t)
  let a := fun y => dx X (y,t) * dx X (y+t,t) / dp (Prod.fst ∘ F) (Φ (y,t))
  have hX : AnalyticOnNhd ℝ X (cylinder T) := fun v hv =>
    AnalyticAt.comp (f := Φ) analyticAt_fst (han v hv)
  obtain ⟨hxd,hxp⟩ := partials_analytic (show IsOpen (cylinder T) from
      ho.preimage continuous_snd) hX
  have hz : Continuous z := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have he : AnalyticAt ℝ (fun u : ℝ => (u,t)) y := analyticAt_id.prod analyticAt_const
    have H₁ := AnalyticAt.comp (f := fun u : ℝ => (u,t)) (hxp (y,t) ht) he
    have H₂ := AnalyticAt.comp (f := fun u : ℝ => (u,t)) (hxd (y,t) ht) he
    exact H₁.continuousAt.div H₂.continuousAt (hx t ht y).ne'
  have hzper : Function.Periodic z period := by
    intro y
    obtain ⟨e1,e2⟩ := partials_period (f := X) ho period (fun s hs u => congrArg Prod.fst (hp s hs u)) ht y
    unfold z
    rw [e1,e2]
  apply positive_constant_jacobian a z t (jac Φ (0,t)) _ hz hzper
  · intro y
    rw [← hj t ht y]
    exact jac_twist_identity tw ho han hi hdyn hx t ht y
  · intro y
    exact div_pos (mul_pos (hx t ht y) (hx t ht (y+t))) (tw.positive _ (hi (show (y,t) ∈ cylinder T from ht)))

theorem FrequencyChart.action {F Φ : Plane → Plane} {D T : Set ℝ}
    {γ : ℝ → ℝ → ℝ} {U : Set Plane} (h : FrequencyChart F D γ T Φ)
    (tw : Twist F U) (inside : ∀ c ∈ D, graphIn U (γ c))
    (leaves : ∀ c ∈ D, InvariantGraph F (γ c)) :
    Action T Φ := by
  obtain ⟨ρ,hr,hρ⟩ := h.leaves
  have hi : MapsTo Φ (cylinder T) U := by
    rintro ⟨y,t⟩ ht
    change t ∈ T at ht
    have hin := inside (ρ t) (hr.mapsTo ht) (chartBase Φ t y)
    rw [← hρ t ht y] at hin
    exact hin
  have hp : ∀ t ∈ T, ∀ y : ℝ, Φ (y+period,t) = ((Φ (y,t)).1+period,(Φ (y,t)).2) := by
    intro t ht y
    refine Prod.ext (h.degree t ht y) ?_
    change (Φ (y+period,t)).2 = (Φ (y,t)).2
    rw [hρ t ht (y+period), h.degree t ht y, hρ t ht y]
    exact (leaves (ρ t) (hr.mapsTo ht)).2.1 _
  exact canonical_of_equivariant tw h.interval h.analytic hi hp h.dynamics h.speed

/-- Canonical completion for a chart on a subband. -/
theorem frequency_to_action {F Φ : Plane → Plane} {D J T : Set ℝ}
    {γ : ℝ → ℝ → ℝ} {U : Set Plane} (tw : Twist F U) (b : Band F U D γ)
    (sub : J ⊆ D) (chart : FrequencyChart F J γ T Φ) :
    Integrable F J γ :=
  ⟨T, Φ, chart, chart.action tw (fun c hc => b.inside c (sub hc)) (fun c hc => b.leaf c (sub hc))⟩

end TwistBand
