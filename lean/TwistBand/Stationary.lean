-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Orbit
public import TwistBand.MomentumAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- Each orbit is constructed on the generating branch contained in W.
The branch can be chosen inside a tube of monotonicity for the twist. -/
theorem identify_stationary {F : Plane → Plane} {W : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ V v : ℝ → ℝ} {α : ℝ}
    (tw : IsVerticalTwist F W) (hu : graphIn W γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) (ha : Irrational (α / period))
    (gen : Generating F W Ω L) (pairs : ∀ y, ((v y : ℂ),(v (y+α) : ℂ)) ∈ Ω)
    (he : stationary L v α) (hana : AnalyticOnNhd ℝ v univ) (hl : Lift v)
    (hs : ∀ y, 0 < deriv v y) : AnalyticOnNhd ℝ γ univ ∧ AnalyticOnNhd ℝ V univ := by
  obtain ⟨hP,hper⟩ := analytic_momentum gen pairs hana hl
  obtain ⟨δ,hd,hb,had,hδ⟩ := circle_of_stationary gen pairs he hana hs hl hP hper
  have hin : graphIn W δ := by
    intro x
    obtain ⟨y,rfl⟩ := hb.2.2.1 x
    rw [hδ]
    exact (gen.real _ _ (pairs y)).2.1
  have e := ReturnMap.GraphMatch tw hg hd hu hin hv hb ha
  subst δ
  exact ⟨had, Commuting.analytic_transfer hv hb ha hana⟩

/-- Local generating functions for exact positive twists, on a branch over the given graph. -/
def LocalGenerator : Prop :=
  ∀ (F : Plane → Plane) (U : Set Plane) (γ : ℝ → ℝ),
    Twist F U → graphIn U γ → InvariantGraph F γ →
    ∃ (W : Set Plane) (Ω : Set ComplexPlane) (L : ComplexPlane → ℂ),
      W ⊆ U ∧ graphIn W γ ∧ IsVerticalTwist F W ∧ Generating F W Ω L ∧ GeneratesGraph F γ Ω L

theorem Generating.enlarge {F : Plane → Plane} {W U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} (h : Generating F W Ω L) (hsub : W ⊆ U) :
    Generating F U Ω L := by
  refine ⟨h.op,h.holomorphic,h.periodic,h.symmetric,?_⟩
  intro x X hx
  obtain ⟨hpos,hin,heq⟩ := h.real x X hx
  exact ⟨hpos, hsub hin, heq⟩

def StationaryLift (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane) (α : ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ y, ((v y : ℂ),(v (y+α) : ℂ)) ∈ Ω) ∧ stationary L v α ∧
    AnalyticOnNhd ℝ v univ ∧ Lift v ∧ ∀ y, 0 < deriv v y

/-- The fixed-frequency iteration is the remaining step between smoothing and identification. -/
def FixedIteration : Prop :=
  ∀ (α : ℝ), Admissible α → ∀ (F : Plane → Plane) (U : Set Plane) (γ V : ℝ → ℝ)
      (Ω : Set ComplexPlane) (L : ComplexPlane → ℂ),
    Twist F U → graphIn U γ → InvariantGraph F γ →
    BaseConjugacy (successor F γ) α V → Generating F U Ω L → GeneratesGraph F γ Ω L →
    Smoothing L V α → StationaryLift L Ω α

theorem single_reduction (generator : LocalGenerator) (smooth : Lemma31)
    (iteration : FixedIteration) : Theorem13 := by
  refine ⟨fun _ => admissible_irrational, exceptional_dimension, ?_⟩
  intro α had F U γ V tw hu hg hv
  have ha := admissible_irrational had
  obtain ⟨W,Ω,L,sub,hi,hvert,gen,edge⟩ := generator F U γ tw hu hg
  have h := gen.enlarge sub
  have hs := smooth F U γ V α Ω L tw hu hg ha hv h edge
  obtain ⟨v,pairs,he,hana,hl,hpos⟩ := iteration α had F U γ V Ω L tw hu hg hv h edge hs
  exact identify_stationary hvert hi hg hv ha gen pairs he hana hl hpos

end TwistBand
