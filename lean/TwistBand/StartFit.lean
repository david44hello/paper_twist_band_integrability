-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalField

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}
theorem transported_fits (h : Prepared L Ω V A R Z α M B S e)
    (hm : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ S^2*e/16 → Moves (step L V A R Z α t) S e B) :
    Joint.fits Ω α (S/4) (S^2*e/16) (lift V Z α) := by
  intro z hz
  rcases z with ⟨y, t⟩
  change |y.im| ≤ S/4 ∧ ‖t - (α : ℂ)‖ ≤ S^2*e/16 at hz
  let p := step L V A R Z α t
  have hmove : Moves p S e B := hm t hz.2
  have hsq : S^2 ≤ S := by
    linarith only [mul_le_mul_of_nonneg_left h.hs1 h.hs.le]
  have hscale : B*S^2*e ≤ S := by
    linarith only [mul_le_mul_of_nonneg_left h.fit (sq_nonneg S), hsq, h.hs]
  have hshift : S^2*e ≤ S := by
    linarith only [hscale,
      mul_le_mul_of_nonneg_right h.hb (mul_nonneg (sq_nonneg S) h.he.le)]
  have him : |t.im| ≤ S^2*e/16 := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (t - (α : ℂ))).trans hz.2
  have hy : y ∈ strip (S/2) := by
    change |y.im| ≤ S/2
    linarith only [hz.1, h.hs]
  have hyt : y + t ∈ strip (S/2) := by
    change |(y + t).im| ≤ S/2
    rw [Complex.add_im]
    exact (abs_add_le y.im t.im).trans (by
      linarith only [hz.1, him, hshift, h.hs])
  have hg : ∀ x ∈ strip (S/2), p.g x ∈ strip S := by
    intro x hx
    have hxg : |(p.g x).im| ≤ 3*S/4 := hmove.g x hx
    change |(p.g x).im| ≤ S
    linarith only [hxg, h.hs]
  have hd : ‖p.g (y + p.t) - (p.g y + p.b)‖ ≤ M⁻¹ := by
    rw [p.forward_neighbor, add_sub_cancel_left]
    exact (hmove.diff y hy).1.trans (hscale.trans h.margin)
  change (V (p.g y), V (p.g (y + t))) ∈ Ω
  exact (h.bounds.neighbor (p.g y) (hg y hy)
    (p.g (y + t)) (hg (y + t) hyt) hd).1

end Origin

end TwistBand
