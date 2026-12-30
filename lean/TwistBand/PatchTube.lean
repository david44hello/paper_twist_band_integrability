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
theorem patch_tube (h : Patch L Ω γ K V α r d a M)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : r'+d+a ≤ r) :
    Jet.tube Ω V α r' d a := by
  intro z hz x X hx hX
  have hy : |z.1.im| ≤ r' := hz.1
  have ht : ‖z.2 - (α : ℂ)‖ ≤ d := hz.2
  have htim : |z.2.im| ≤ d := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (z.2 - (α : ℂ))).trans ht
  have hshift (y u : ℂ) (hy' : |y.im| ≤ r' + d) (hu : ‖u‖ ≤ a) :
      y + u ∈ strip r := by
    change |(y + u).im| ≤ r
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans
      ((add_le_add hy' ((Complex.abs_im_le_norm u).trans hu)).trans hr)
  have hbase : (z.1 + x, z.2) ∈ closedBox α r d :=
    ⟨hshift z.1 x (hy.trans (le_add_of_nonneg_right hd)) hx, ht⟩
  have hyt : |(z.1 + z.2).im| ≤ r' + d := by
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add hy htim)
  have hnext : z.1 + z.2 + X ∈ strip r :=
    hshift (z.1 + z.2) X hyt hX
  have hgap : ‖z.1 + z.2 + X - (z.1 + x + z.2)‖ ≤ 2 * a := by
    rw [show z.1 + z.2 + X - (z.1 + x + z.2) = X - x by ring, two_mul]
    exact (norm_sub_le X x).trans (add_le_add hX hx)
  exact (h.edge (z.1 + x, z.2) hbase (z.1 + z.2 + X) hnext hgap).1

end Joint

end TwistBand
