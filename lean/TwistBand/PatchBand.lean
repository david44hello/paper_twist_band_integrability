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
theorem node_band {f : Fn} (h : Patch L Ω γ K V α r d a M)
    (hr : a ≤ r) (hd : 0 ≤ d) (hf : EqOn f (sectionAt V α) (strip r)) :
    ∀ x : ℝ, ∀ p P : ℂ, ‖p‖ ≤ a → ‖P‖ ≤ a →
      inBand γ K (f (x+p)).re (L₁ L (f (x+p)) (f (x+α+P))).re := by
  intro x p P hp hP
  have hx : (x : ℂ) + p ∈ strip r := by
    change |((x : ℂ) + p).im| ≤ r
    simp only [Complex.add_im, Complex.ofReal_im, zero_add]
    exact (Complex.abs_im_le_norm p).trans (hp.trans hr)
  have hX : (x : ℂ) + (α : ℂ) + P ∈ strip r := by
    change |((x : ℂ) + (α : ℂ) + P).im| ≤ r
    simp only [Complex.add_im, Complex.ofReal_im, zero_add]
    exact (Complex.abs_im_le_norm P).trans (hP.trans hr)
  have hz : ((x : ℂ) + p, (α : ℂ)) ∈ closedBox α r d := by
    refine ⟨hx, ?_⟩
    change ‖(α : ℂ) - (α : ℂ)‖ ≤ d
    rwa [sub_self, norm_zero]
  have hdist :
      ‖(x : ℂ) + (α : ℂ) + P - ((x : ℂ) + p + (α : ℂ))‖ ≤ 2*a := by
    rw [show (x : ℂ) + (α : ℂ) + P - ((x : ℂ) + p + (α : ℂ)) = P - p by
      abel, two_mul]
    exact (norm_sub_le P p).trans (add_le_add hP hp)
  have hb := (h.edge ((x : ℂ) + p, (α : ℂ)) hz
    ((x : ℂ) + (α : ℂ) + P) hX hdist).2.2.1
  simp only [Complex.ofReal_add, hf hx, hf hX]
  exact hb

end Joint

end TwistBand
