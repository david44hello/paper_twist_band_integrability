-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SlabDistances
public import TwistBand.SlabBack
public import TwistBand.SlabEnvelopes
public import TwistBand.StartAj
public import TwistBand.StartSlope

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}
theorem slope_row (h : Data p Ω r a s e M k) (hv : |v| ≤ r) :
    ∃ H : PhaseFn, LTwo (horizontalRow v) H ((4*s/a)*s*e) ∧
      ∀ᵐ y ∂(horizontalRow v), ‖p.mismatch p.A y‖ ≤ ‖H y‖*‖back p.t p.D y‖ := by
  have ha := h.ha
  have hwidth : r + 5*a + a = r + 6*a := by ring
  obtain ⟨hc, hp, hb, hpt⟩ :=
    envelopes (f := p.A) (r := r + 5*a) (a := a) (n := 2) (b := s^2*e)
      (Or.inr rfl) ha
      (by rw [hwidth]; exact h.flux.1)
      h.flux.2
      (by rw [hwidth]; exact h.sizeA)
  have hle : r + a ≤ r + 5*a := by linarith
  have hsub : strip (r+a) ⊆ strip (r+5*a) := by
    intro z hz
    exact le_trans (show |z.im| ≤ r+a from hz) hle
  have ht : |p.t.im| ≤ a := by linarith [h.shift]
  have hpos : 0 < s^2*e := mul_pos (pow_pos h.hs 2) h.he
  have hback : LTwo (horizontalRow v) (back p.t (envelopeC p.A a)) (s^2*e) :=
    back_row (r := r) (a := a) (t := p.t)
      (hc.mono hsub) hp ha ht hv hpos
      (fun u hu => hb u (hu.trans hle))
  have hscale : 0 ≤ 4 / a := by positivity
  let C : PhaseFn := fun _ => ((4 / a : ℝ) : ℂ)
  have hC : ∀ y : ℂ, ‖C y‖ = 4 / a := by
    intro y
    change ‖((4 / a : ℝ) : ℂ)‖ = 4 / a
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale]
  refine ⟨C * back p.t (envelopeC p.A a), ?_, ?_⟩
  · have hmul := hback.mul_left (u := C) hscale
      (Filter.Eventually.of_forall fun y => (hC y).le)
    exact hmul.change_bound (by ring)
  · filter_upwards [horizontal_support hv] with y hy
    obtain ⟨hz, _, _, hw, hu, _, _⟩ := distances h y hy
    have hcenter : y - p.b ∈ strip (r+5*a) := by
      rw [h.same]
      exact hsub hz
    obtain ⟨hn, _, hlip⟩ := hpt (y-p.b) hcenter
    have henv : ‖back p.t (envelopeC p.A a) y‖ =
        envelope p.A a (y-p.b) := by
      unfold back envelopeC
      rw [← h.same, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    have hd : ‖p.g (y-p.t) - (p.g y-p.b)‖ = ‖back p.t p.D y‖ := by
      change ‖p.g (y-p.t) - (p.g y-p.b)‖ = ‖p.D (y-p.t)‖
      rw [norm_sub_rev, p.backward_argument y, add_sub_cancel_left]
    rw [Pi.mul_apply, norm_mul, hC y, henv, ← hd]
    exact hlip _ hw _ hu

end Slab

end TwistBand
