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
theorem patched_fits (h : Patch L Ω γ K V α r d a M)
    (hw : ∀ z ∈ closedBox α (r'+d) d, ‖w z.1 z.2‖ ≤ a)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : r'+d+a ≤ r) :
    fits Ω α r' d (reparam V w) := by
  intro z hz
  have hy : |z.1.im| ≤ r' := hz.1
  have ht : ‖z.2 - (α : ℂ)‖ ≤ d := hz.2
  have him : |z.2.im| ≤ d := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (z.2 - (α : ℂ))).trans ht
  have hshift : |(z.1 + z.2).im| ≤ r' + d := by
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add hy him)
  have hmove (y : ℂ) (hy' : |y.im| ≤ r' + d) :
      y + w y z.2 ∈ strip r ∧ ‖w y z.2‖ ≤ a := by
    have hb : ‖w y z.2‖ ≤ a := hw (y, z.2) ⟨hy', ht⟩
    refine ⟨?_, hb⟩
    change |(y + w y z.2).im| ≤ r
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans
      ((add_le_add hy' ((Complex.abs_im_le_norm (w y z.2)).trans hb)).trans hr)
  obtain ⟨hx, hw₁⟩ :=
    hmove z.1 (hy.trans (le_add_of_nonneg_right hd))
  obtain ⟨hX, hw₂⟩ := hmove (z.1 + z.2) hshift
  have hdist :
      ‖(z.1 + z.2 + w (z.1 + z.2) z.2) -
        (z.1 + w z.1 z.2 + z.2)‖ ≤ 2 * a := by
    rw [show (z.1 + z.2 + w (z.1 + z.2) z.2) -
        (z.1 + w z.1 z.2 + z.2) =
        w (z.1 + z.2) z.2 - w z.1 z.2 by abel, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hw₂ hw₁)
  exact (h.edge (z.1 + w z.1 z.2, z.2) ⟨hx, ht⟩
    (z.1 + z.2 + w (z.1 + z.2) z.2) hX hdist).1

end Joint

end TwistBand
