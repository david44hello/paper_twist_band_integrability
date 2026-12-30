-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Patch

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
theorem raw_ops (h : Raw α r d V) (k : Raw α r d W) :
    Raw α r d (fun y t => V y t + W y t) ∧ Raw α r d (fun y t => V y t - W y t) ∧
    Raw α r d (fun y t => V y t * W y t) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro z hz
    exact (h.an z hz).add (k.an z hz)
  · intro z hz
    simp only [h.period_eq z hz, k.period_eq z hz]
  · intro z hz
    simp only [h.real z hz, k.real z hz, map_add]
  · intro z hz
    exact (h.an z hz).sub (k.an z hz)
  · intro z hz
    simp only [h.period_eq z hz, k.period_eq z hz]
  · intro z hz
    simp only [h.real z hz, k.real z hz, map_sub]
  · intro z hz
    exact (h.an z hz).mul (k.an z hz)
  · intro z hz
    simp only [h.period_eq z hz, k.period_eq z hz]
  · intro z hz
    simp only [h.real z hz, k.real z hz, map_mul]

end Joint

end TwistBand
