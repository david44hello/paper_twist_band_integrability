-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ScaleOutput
public import TwistBand.ParameterStart
public import TwistBand.InteriorLimit
public import TwistBand.SingleGraph

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint

/-- The data available before either correction is constructed. -/
structure Leaf (F : Plane → Plane) (U : Set Plane) (D : Set ℝ)
    (γ : ℝ → ℝ → ℝ) (c α : ℝ) (u : ℝ → ℝ) (Ω : Set ComplexPlane)
    (L : ComplexPlane → ℂ) : Prop where
  twist : Twist F U
  band : Band F U D γ
  inside : c ∈ D
  rotation : Irrational (α/period)
  conjugacy : BaseConjugacy (successor F (γ c)) α u
  generates : Generating F U Ω L
  edge : GeneratesGraph F (γ c) Ω L

/-- A correction property at a leaf, with schedules specified in Ladders. -/
def CorrectionRule (step : (ComplexPlane → ℂ) → (ℝ → ℝ) → ℝ → ℝ → Prop) : Prop :=
  ∀ {F U D γ c α u Ω L}, Leaf F U D γ c α u Ω L →
    ∀ᶠ δ in 𝓝[>] (0:ℝ), step L u α δ

variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {γ : ℝ → ℝ → ℝ} {D : Set ℝ} {c α : ℝ} {u : ℝ → ℝ}

theorem start_at_leaf (h : Leaf F U D γ c α u Ω L) :
    Seed L u α ∧ ∃ (K : Set ℝ) (M ρ : ℝ),
      IsCompact K ∧ OrdConnected K ∧ K ⊆ D ∧ Reference L Ω γ K u α M ρ ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ ρ/2 ∧ δ ≤ 1 ∧
        ∀ x y : ℝ, |x-y| ≤ δ → |u x-u y| ≤ ρ/2 ∧ |deriv u x-deriv u y| ≤ ρ/2 := by
  have hi := h.band.inside c h.inside
  have hg := h.band.leaf c h.inside
  have hv := h.conjugacy
  have hr := lemma_2_1 F U (γ c) u α h.twist hi hg h.rotation hv
  have hu := hr.2.2
  have hs := lemma_3_1 F U (γ c) u α Ω L h.twist hi hg h.rotation hv h.generates h.edge
  obtain ⟨hc,hl,_⟩ := increasing_successor h.twist hi hg
  obtain ⟨K,hk,ho,hsub,ε,he,hmem⟩ := subband h.band h.inside
  obtain ⟨M,ρ,href⟩ := reference_tube h.generates h.edge hc hl hg hu hv he hmem
  refine ⟨parameter_start h.generates h.edge hc hl hu hv h.rotation hs,K,M,ρ,hk,ho,hsub,href,?_⟩
  obtain ⟨d,hd,hs',hd1,hctrl⟩ := uniform_shift hv.1 hu href.slack
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with δ hδ hd'
  have hle : δ ≤ d := (show δ < d from hd').le
  exact ⟨hδ,hle.trans hs',hle.trans hd1,fun x y hx => hctrl x y (hx.trans hle)⟩

theorem scaled_of_step (scaled : CorrectionRule ScaledStep) : Proposition41 := by
  intro F U D γ c u α Ω L tw band hc hi hv gen he
  have leaf : Leaf F U D γ c α u Ω L := ⟨tw,band,hc,hi,hv,gen,he⟩
  obtain ⟨init,K,M,ρ,hk,ho,hsub,href,hδ⟩ := start_at_leaf leaf
  obtain ⟨δ,⟨hd0,hd,hd1,shift⟩,step⟩ := (hδ.and (scaled leaf)).exists
  exact scale_output href hd0 hd hd1 shift hk ho hsub (scale_iteration hi hd0 init step)

theorem chart_of_steps (scaled : CorrectionRule ScaledStep)
    (interior : CorrectionRule InteriorStep) : Theorem11 := by
  intro F U D γ tw band c hc
  refine ⟨?_,theorem_1_1_converse⟩
  intro α u hi hv
  obtain ⟨W,Ω,L,sub,_,_,hw,he⟩ := local_generator F U (γ c) tw
    (band.inside c hc) (band.leaf c hc)
  have gen := hw.enlarge sub
  have leaf : Leaf F U D γ c α u Ω L := ⟨tw,band,hc,hi,hv,gen,he⟩
  obtain ⟨init,K,M,ρ,_,_,hsub,href,hδ⟩ := start_at_leaf leaf
  obtain ⟨δ,⟨hd0,hd,_,shift⟩,first,last⟩ :=
    (hδ.and ((scaled leaf).and (interior leaf))).exists
  have seeds := scale_iteration hi hd0 init first
  exact exact_to_chart analytic_inverse_positive tw band hc hv gen
    (interior_limit gen href hsub hd0 hd shift seeds last)

theorem band_of_steps (scaled : CorrectionRule ScaledStep)
    (interior : CorrectionRule InteriorStep) (chen : ChenRational) : Corollary12 :=
  corollary_1_2 (chart_of_steps scaled interior) chen

end Joint

end TwistBand
