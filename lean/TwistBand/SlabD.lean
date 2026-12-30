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

private lemma diff_strip_mono {u w : ℝ} (huw : u ≤ w) :
    strip u ⊆ strip w := by
  intro z hz
  exact le_trans (show |z.im| ≤ u from hz) huw

theorem diff_row (h : Data p Ω r a s e M k) (hv : |v| ≤ r) :
    LTwo (horizontalRow v) p.D (k*s^2*e) ∧
    LTwo (horizontalRow v) (back p.t p.D) (k*s^2*e) ∧
    LTwo (horizontalRow v) (back p.t (deriv p.D)) ((4*k*s/a)*s*e) := by
  have ha := h.ha
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.hk
  have hb : 0 < k*s^2*e :=
    mul_pos (mul_pos hk (pow_pos h.hs 2)) h.he
  have ht : |p.t.im| ≤ a := by linarith [h.shift]
  have h14 : r+a ≤ r+4*a := by linarith
  have h13 : r+a ≤ r+3*a := by linarith
  have hv' : |v| ≤ r+a := by linarith
  have hc : ContinuousOn p.D (strip (r+a)) := by
    intro z hz
    exact (h.diff.1 z (diff_strip_mono h14 hz)).continuousAt.continuousWithinAt
  have hsD : rowBound 2 p.D (r+a) (k*s^2*e) := by
    intro w hw
    exact h.sizeD w (hw.trans h14)
  refine ⟨row_two_of_bound hc hv' hb hsD,
    back_row hc h.diff.2 ha ht hv hb hsD, ?_⟩
  have hD := h.diff.1
  have hsize := h.sizeD
  rw [show r+4*a = r+3*a+a by ring] at hD hsize
  obtain ⟨hEc, hEp, hEb, hpoint⟩ :=
    envelopes (r := r+3*a) (a := a) (f := p.D) (n := 2)
      (b := k*s^2*e) (Or.inr rfl) ha hD h.diff.2 hsize
  have hEc' : ContinuousOn (envelopeC p.D a) (strip (r+a)) :=
    hEc.mono (diff_strip_mono h13)
  have hEb' : rowBound 2 (envelopeC p.D a) (r+a) (k*s^2*e) := by
    intro w hw
    exact hEb w (hw.trans h13)
  have hE : LTwo (horizontalRow v) (back p.t (envelopeC p.D a)) (k*s^2*e) :=
    back_row hEc' hEp ha ht hv hb hEb'
  have h4 : 0 ≤ 4/a := by positivity
  have hconst : ‖((4/a : ℝ) : ℂ)‖ = 4/a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h4]
  have hscaled := hE.mul_left (u := fun _ => ((4/a : ℝ) : ℂ)) h4
    (Filter.Eventually.of_forall fun _ => hconst.le)
  have heq : 4/a * (k*s^2*e) = (4*k*s/a)*s*e := by
    simp only [div_eq_mul_inv]
    ring
  apply (hscaled.change_bound heq).mono
  filter_upwards [horizontal_support hv] with y hy
  have hz : y-p.t ∈ strip (r+3*a) :=
    diff_strip_mono h13 (distances h y hy).1
  obtain ⟨hpos, hder, _⟩ := hpoint (y-p.t) hz
  change ‖deriv p.D (y-p.t)‖ ≤
    ‖((4/a : ℝ) : ℂ) * (envelope p.D a (y-p.t) : ℂ)‖
  rw [norm_mul, hconst, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  exact hder

end Slab

end TwistBand
