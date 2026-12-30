-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Local
public import TwistBand.AtlasInverse

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- Local canonical charts on all leaves give one canonical chart on the entire band. -/
theorem global_of_local {F : Plane → Plane} {U : Set Plane} {D : Set ℝ}
    {γ : ℝ → ℝ → ℝ} (tw : Twist F U) (b : Band F U D γ)
    (h : ∀ c ∈ D, IntegrableNear F D γ c) : Integrable F D γ := by
  obtain ⟨a⟩ := normalized_atlas h
  obtain ⟨hi,ρ,hρ⟩ := atlas_compatibility b (twist_on_band tw b) a
  obtain ⟨Φ, ha, he⟩ := a.normalized_gluing ρ hρ
  have chart := atlas_chart b a ρ hρ hi Φ ha he
  exact frequency_to_action tw b Subset.rfl chart

/-- At rational and irrational rotations the source of the local chart differs.
The thin-sequence and gluing arguments apply to both. -/
theorem corollary_of_charts (irrational : Theorem11)
    (rational : ∀ (F : Plane → Plane) (U : Set Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ),
      Twist F U → Band F U D γ → ∀ c ∈ D, ∀ (α : ℝ) (V : ℝ → ℝ),
      ¬Irrational (α / period) → BaseConjugacy (successor F (γ c)) α V →
      IntegrableNear F D γ c) : Corollary12 := by
  intro F U D γ tw b
  have loc (c : ℝ) (hc : c ∈ D) (ht : Thin D γ c) : IntegrableNear F D γ c := by
    obtain ⟨α,V,hV⟩ := thin_rotation tw b hc ht
    by_cases hi : Irrational (α/period)
    · exact (irrational F U D γ tw b c hc).1 α V hi hV
    · exact rational F U D γ tw b c hc α V hi hV
  refine ⟨?_,loc⟩
  intro hl
  apply global_of_local tw b
  exact fun c hc => loc c hc (thin_of_localBiLip b.interval.op
    (fun i hi => (b.leaf i hi).2.1) hl c hc)

end TwistBand
