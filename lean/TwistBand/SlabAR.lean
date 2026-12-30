-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartAR

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}

private lemma slab_dominate_two {μ : Measure ℂ} {f g : Fn} {B c : ℝ}
    (hf : LTwo μ f B) (hc : 0 ≤ c)
    (hg : ∀ᵐ y ∂μ, ‖g y‖ ≤ c * ‖f y‖) :
    LTwo μ g (c * B) := by
  have hnorm : ‖(c : ℂ)‖ = c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hscaled : LTwo μ ((fun _ : ℂ => (c : ℂ)) * f) (c * B) :=
    hf.mul_left (u := fun _ : ℂ => (c : ℂ)) hc
      (Filter.Eventually.of_forall fun _ => hnorm.le)
  apply hscaled.mono
  filter_upwards [hg] with y hy
  change ‖g y‖ ≤ ‖(c : ℂ) * f y‖
  rw [norm_mul, hnorm]
  exact hy

private lemma slab_change_envelope {f : Fn} {n : ℕ} {B : ℝ}
    (h : Data p Ω r a s e M k) (hv : |v| ≤ r + 5*a)
    (hn : n = 1 ∨ n = 2)
    (hf : AnalyticOnNhd ℂ f (strip (r + 6*a)) ∧
      Function.Periodic f (period : ℂ))
    (hb : rowBound n f (r + 6*a) B) :
    ContinuousOn (envelopeC f a) (strip (r + 5*a)) ∧
    rowBound n (envelopeC f a) (r + 5*a) B ∧
    (∀ᵐ z ∂(horizontalRow v),
      ‖((f ∘ p.g) - f) z‖ ≤
        (4/a * (k*s*e)) * ‖envelopeC f a z‖) := by
  have hwidth : r + 6*a = r + 5*a + a := by ring
  rw [hwidth] at hf hb
  have hp : pointwise f (r + 5*a) a :=
    circle_pointwise (r := r + 5*a) (f := f) h.ha hf.1
  refine ⟨envelope_continuous (r := r + 5*a) h.ha hf.1.continuousOn,
    circle_rows_complex (r := r + 5*a) hn h.ha hf hb, ?_⟩
  filter_upwards [horizontal_support hv] with z hz
  have hz6 : z ∈ strip (r + 6*a) := by
    change |z.im| ≤ r + 5*a at hz
    change |z.im| ≤ r + 6*a
    linarith [h.ha]
  have hw : ‖p.g z - z‖ ≤ k*s*e := by
    have heq : p.g z - z = p.w z := by
      unfold Phase.Step.g
      ring
    rw [heq]
    exact h.w.2 z hz6
  have hgz : p.g z ∈ Metric.closedBall z (a/2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hw.trans (h.tiny.trans (by linarith [h.ha]))
  have hzz : z ∈ Metric.closedBall z (a/2) := by
    rw [Metric.mem_closedBall, dist_self]
    exact (half_pos h.ha).le
  obtain ⟨hen, _, hlip⟩ := hp z hz
  change ‖f (p.g z) - f z‖ ≤
    (4/a * (k*s*e)) * ‖envelopeC f a z‖
  calc
    ‖f (p.g z) - f z‖ ≤
        (4/a * envelope f a z) * ‖p.g z - z‖ :=
      hlip (p.g z) hgz z hzz
    _ ≤ (4/a * envelope f a z) * (k*s*e) :=
      mul_le_mul_of_nonneg_left hw
        (mul_nonneg (div_nonneg (by norm_num) h.ha.le) hen)
    _ = (4/a * (k*s*e)) * ‖envelopeC f a z‖ := by
      rw [envelopeC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hen]
      ring

theorem ar_change (h : Data p Ω r a s e M k) (hv : |v| ≤ r) :
    LTwo (horizontalRow v) ((p.A ∘ p.g)-p.A) ((4*k*s/a)*s^2*e^2) ∧
    LOne (horizontalRow v) ((p.R ∘ p.g)-p.R) ((4*k*s/a)*s^3*e^2) := by
  have ha := h.ha
  have hs := h.hs
  have he := h.he
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.hk
  have hv5 : |v| ≤ r + 5*a := by linarith
  have hc : 0 ≤ 4/a * (k*s*e) := by positivity
  obtain ⟨hAc, hAb, hAd⟩ :=
    slab_change_envelope (n := 2) h hv5 (Or.inr rfl) h.flux h.sizeA
  obtain ⟨hRc, hRb, hRd⟩ :=
    slab_change_envelope (n := 1) h hv5 (Or.inl rfl) h.rest h.sizeR
  have hA := row_two_of_bound hAc hv5 (show 0 < s^2*e by positivity) hAb
  have hR := row_one_of_bound hRc hv5 hRb
  constructor
  · apply (slab_dominate_two (g := (p.A ∘ p.g) - p.A) hA hc hAd).change_bound
    ring
  · apply (hR.dominate (g := (p.R ∘ p.g) - p.R) hc hRd).change_bound
    ring

end Slab

end TwistBand
