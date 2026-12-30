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
theorem cut_good (h : Normalize.good α r d M w) (hr : r' ≤ r) :
    Normalize.good α r' d M (cut r w) := by
  have hs : strip r' ⊆ strip r := by
    intro y hy
    exact (show |y.im| ≤ r' from hy).trans hr
  have hc (y t : ℂ) (hy : y ∈ strip r') : cut r w y t = w y t := by
    have hy' := hs hy
    unfold cut
    first
    | rw [localize_eq] <;> first | exact hy' | rfl
    | apply localize_eq <;> exact hy'
  unfold Normalize.good at h ⊢
  first
  | intro z hz
    have hz' : z ∈ closedBox α r d := ⟨hs hz.1, hz.2⟩
    simpa only [sectionAt, hc z.1 z.2 hz.1] using h z hz'
  | intro t ht y hy
    simpa only [sectionAt, hc y t hy] using h t ht y (hs hy)
  | intro y hy t ht
    simpa only [sectionAt, hc y t hy] using h y (hs hy) t ht
  | simp only [closedBox, strip, Set.mem_setOf_eq, sectionAt] at h hc ⊢
    grind

end Joint

end TwistBand
