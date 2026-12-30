-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PatchAlgebra
public import TwistBand.Charges
public import TwistBand.SlabUpdate
public import TwistBand.MoveMultiply

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
variable {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {ρ δ : ℝ}
theorem frozen_field {f : Fn} (h : StripFunction r f) :
    Field α r d (fun y _ => f y) := by
  rcases h with ⟨h₁, h₂, h₃⟩
  have hreg : AnalyticOnNhd ℂ (fun z : ComplexPlane => f z.1)
      (closedBox α r d) := by
    intro z hz
    have hfst : AnalyticAt ℂ (fun p : ComplexPlane => p.1) z := by
      apply analyticAt_fst
    exact (h₁ z.1 hz.1).comp hfst
  constructor
  case per =>
    intro t ht
    exact h₂
  case real =>
    intro z hz
    exact h₃ z.1 hz.1
  exact hreg

end Joint

end TwistBand
