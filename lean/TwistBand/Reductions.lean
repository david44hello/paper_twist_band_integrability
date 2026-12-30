-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Finish
public import TwistBand.FamilyInverse

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- Open implication of Section 4. It includes the change to a parameter disk,
the rational first jets, and the iteration giving a polynomially small defect. -/
def ScaledIteration : Prop :=
  ∀ (F : Plane → Plane) (U : Set Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ) (c : ℝ)
    (u : ℝ → ℝ) (α : ℝ) (Ω : Set ComplexPlane) (L : ComplexPlane → ℂ),
    Twist F U → Band F U D γ → c ∈ D → Irrational (α / period) →
    BaseConjugacy (successor F (γ c)) α u → Generating F U Ω L →
    GeneratesGraph F (γ c) Ω L → Smoothing L u α → Scaled L Ω γ D α

/-- Open implication of Section 5. The output is the real stationary family,
before recognition of the original leaves and passage to canonical action. -/
def InteriorIteration : Prop :=
  ∀ (F : Plane → Plane) (U : Set Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ) (c : ℝ)
    (u : ℝ → ℝ) (α : ℝ) (Ω : Set ComplexPlane) (L : ComplexPlane → ℂ),
    Twist F U → Band F U D γ → c ∈ D → Irrational (α / period) →
    BaseConjugacy (successor F (γ c)) α u → Generating F U Ω L →
    GeneratesGraph F (γ c) Ω L → Scaled L Ω γ D α → StationaryFamily L Ω γ D α

theorem scaled_reduction (iterate : ScaledIteration) : Proposition41 := by
  intro F U D γ c u α Ω L tw b hc hi hv gen he
  exact iterate F U D γ c u α Ω L tw b hc hi hv gen he
    (lemma_3_1 F U (γ c) u α Ω L tw (b.inside _ hc) (b.leaf _ hc) hi hv gen he)

theorem chart_reduction (generator : LocalGenerator) (seed : Proposition41)
    (iterate : InteriorIteration) : Theorem11 := by
  intro F U D γ tw b c hc
  refine ⟨?_,theorem_1_1_converse⟩
  intro α u hi hv
  obtain ⟨_,Ω,L,sub,_,_,hw,he⟩ := generator F U (γ c) tw (b.inside c hc) (b.leaf c hc)
  have gen := hw.enlarge sub
  have hseed := seed F U D γ c u α Ω L tw b hc hi hv gen he
  have hsol := iterate F U D γ c u α Ω L tw b hc hi hv gen he hseed
  exact exact_to_chart analytic_inverse_positive tw b hc hv gen hsol

theorem fixed_reduction (generator : LocalGenerator) (step : FixedIteration) :
    Theorem13 := single_reduction generator lemma_3_1 step

end TwistBand
