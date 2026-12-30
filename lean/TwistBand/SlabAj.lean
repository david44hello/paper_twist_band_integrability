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

private lemma aj_both_rows {f : Fn} {t : ℂ} {R b : ℝ}
    (hc : ContinuousOn f (strip R))
    (hp : Function.Periodic f (period : ℂ))
    (hb : 0 < b) (hs : rowBound 2 f R b)
    (ha : 0 < a) (ht : |t.im| ≤ a) (hv : |v| ≤ r)
    (hr : r+a ≤ R) :
    LTwo (horizontalRow v) f b ∧
    LTwo (horizontalRow v) (back t f) b := by
  have hsub : strip (r+a) ⊆ strip R := by
    intro z hz
    exact (show |z.im| ≤ r+a from hz).trans hr
  have hc' : ContinuousOn f (strip (r+a)) := hc.mono hsub
  have hs' : rowBound 2 f (r+a) b := by
    intro u hu
    exact hs u (hu.trans hr)
  have hv' : |v| ≤ r+a := hv.trans (le_add_of_nonneg_right ha.le)
  exact ⟨row_two_of_bound hc' hv' hb hs',
    back_row hc' hp ha ht hv hb hs'⟩

private lemma aj_local_bound (h : Data p Ω r a s e M k)
    (hp : pointwise p.A (r+5*a) a)
    (z : ℂ) (hz : z ∈ strip (r+a)) :
    ‖p.A (p.g z) - p.A z‖ ≤ ‖envelopeC p.A a z‖ := by
  have ha := h.ha
  change |z.im| ≤ r+a at hz
  have hz₅ : z ∈ strip (r+5*a) := by
    change |z.im| ≤ r+5*a
    linarith only [hz, ha]
  have hz₆ : z ∈ strip (r+6*a) := by
    change |z.im| ≤ r+6*a
    linarith only [hz, ha]
  have hd : ‖p.g z - z‖ ≤ a/16 := by
    rw [Phase.Step.g, add_sub_cancel_left]
    exact (h.w.2 z hz₆).trans h.tiny
  have hg : p.g z ∈ Metric.closedBall z (a/2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith only [hd, ha]
  have hc : z ∈ Metric.closedBall z (a/2) := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  obtain ⟨hE, _, hlip⟩ := hp z hz₅
  calc
    ‖p.A (p.g z) - p.A z‖
        ≤ (4/a * envelope p.A a z) * ‖p.g z - z‖ :=
      hlip (p.g z) hg z hc
    _ ≤ (4/a * envelope p.A a z) * (a/4) := by
      apply mul_le_mul_of_nonneg_left
      · linarith only [hd, ha]
      · positivity
    _ = envelope p.A a z := by
      field_simp <;> ring
    _ = ‖envelopeC p.A a z‖ := by
      rw [envelopeC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE]

private lemma aj_sum_bound {μ : Measure ℂ} {f g E : Fn}
    (hf : LTwo μ f (s^2*e))
    (hE : LTwo μ E (s^2*e))
    (hd : ∀ᵐ y ∂μ, ‖g y - f y‖ ≤ ‖E y‖) :
    LTwo μ g (4*s^2*e) := by
  have hd' : LTwo μ (g - f) (s^2*e) := hE.mono hd
  have hsum := hd'.add hf
  rw [sub_add_cancel] at hsum
  have hb : 0 ≤ s^2*e := hf.1
  exact hsum.weaken (by linarith only [hb])

theorem aj_row (h : Data p Ω r a s e M k) (hv : |v| ≤ r) :
    LTwo (horizontalRow v) (p.A ∘ p.g) (4*s^2*e) ∧
    LTwo (horizontalRow v) (back p.t (p.A ∘ p.g)) (4*s^2*e) := by
  have ha := h.ha
  have hb : 0 < s^2*e := mul_pos (pow_pos h.hs 2) h.he
  have ht : |p.t.im| ≤ a := h.shift.trans (by linarith only [ha])
  have hwidth : r+5*a+a = r+6*a := by ring
  obtain ⟨hcE, hpE, hbE, hpoint⟩ :=
    envelopes (f := p.A) (r := r+5*a) (a := a)
      (n := 2) (b := s^2*e) (Or.inr rfl) ha
      (by rw [hwidth]; exact h.flux.1)
      h.flux.2
      (by rw [hwidth]; exact h.sizeA)
  obtain ⟨hA, hAm⟩ :=
    aj_both_rows h.flux.1.continuousOn h.flux.2 hb h.sizeA
      ha ht hv (by linarith only [ha])
  obtain ⟨hE, hEm⟩ :=
    aj_both_rows hcE hpE hb hbE
      ha ht hv (by linarith only [ha])
  constructor
  · refine aj_sum_bound hA hE ?_
    have hv' : |v| ≤ r+a := hv.trans (le_add_of_nonneg_right ha.le)
    filter_upwards [horizontal_support hv'] with y hy
    exact aj_local_bound h hpoint y hy
  · refine aj_sum_bound hAm hEm ?_
    filter_upwards [horizontal_support hv] with y hy
    exact aj_local_bound h hpoint (y-p.t) (distances h y hy).1

end Slab

end TwistBand
