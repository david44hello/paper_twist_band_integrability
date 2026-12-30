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
theorem coeff_good (h : Patch L Ω γ K V α r d a M)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : r'+d ≤ r) :
    fits Ω α r' d V ∧ Normalize.good α r' d M (coeffAt L V) := by
  have hr' : r' ≤ r := (le_add_of_nonneg_right hd).trans hr
  have hedge : ∀ z ∈ closedBox α r' d,
      (V z.1 z.2, V (z.1 + z.2) z.2) ∈ Ω ∧
      GoodValue M⁻¹ M (coeffAt L V z.1 z.2) := by
    intro z hz
    change |z.1.im| ≤ r' ∧ ‖z.2 - (α : ℂ)‖ ≤ d at hz
    have hz' : z ∈ closedBox α r d := ⟨hz.1.trans hr', hz.2⟩
    have ht : |z.2.im| ≤ d := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z.2 - (α : ℂ))).trans hz.2
    have hx : z.1 + z.2 ∈ strip r := by
      change |(z.1 + z.2).im| ≤ r
      rw [Complex.add_im]
      exact (abs_add_le _ _).trans ((add_le_add hz.1 ht).trans hr)
    have hdist : ‖z.1 + z.2 - (z.1 + z.2)‖ ≤ 2 * a := by
      rw [sub_self, norm_zero]
      exact mul_nonneg (by norm_num) ha
    have he := h.edge z hz' (z.1 + z.2) hx hdist
    exact ⟨he.1, he.2.2.2⟩
  exact ⟨fun z hz => (hedge z hz).1, fun z hz => (hedge z hz).2⟩

end Joint

end TwistBand
