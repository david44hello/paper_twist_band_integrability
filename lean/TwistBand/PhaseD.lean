-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.EnvelopeRows
public import TwistBand.EnvelopeLocal
public import TwistBand.RowTranslate
public import TwistBand.PhaseNormBridge
public import TwistBand.Extension

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division Phase RowLoss
open scoped ComplexConjugate

private lemma d_delta_strip {f : Fn} {r : ℝ}
    (hf : StripFunction r f) (a : ℝ) :
    StripFunction r (delta a f) := by
  have hm (z : ℂ) (hz : z ∈ strip r) : z + (a : ℂ) ∈ strip r := by
    simpa [strip] using hz
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    let g : ℂ → ℂ := fun x => x + (a : ℂ)
    have ht : AnalyticAt ℂ g z := by
      unfold g
      exact analyticAt_id.add analyticAt_const
    have ha : AnalyticAt ℂ f (g z) := hf.1 _ (hm z hz)
    exact (ha.comp ht).sub (hf.1 z hz)
  · intro z
    unfold delta
    rw [add_right_comm z (period : ℂ) (a : ℂ),
      hf.2.1 (z + (a : ℂ)), hf.2.1 z]
  · intro z hz
    unfold delta
    rw [map_sub, ← hf.2.2 _ (hm z hz), ← hf.2.2 z hz,
      map_add, Complex.conj_ofReal]

private lemma d_back_two {f : Fn} {r B v : ℝ}
    (hc : ContinuousOn f (strip r))
    (hp : Function.Periodic f (period : ℂ))
    (hb : rowBound 2 f r B) (hB : 0 < B)
    (hv : |v| ≤ r) (a : ℝ) :
    LTwo (horizontalRow v) (back a f) B := by
  have ht : Continuous (fun z : ℂ => z - (a : ℂ)) :=
    continuous_id.sub continuous_const
  have hm : MapsTo (fun z : ℂ => z - (a : ℂ)) (strip r) (strip r) := by
    intro z hz
    simpa [strip] using hz
  have hc' : ContinuousOn (back a f) (strip r) :=
    hc.comp ht.continuousOn hm
  apply row_two_of_bound hc' hv hB
  intro u hu
  rw [row_translate hc hp hu 2 a]
  exact hb u hu

private lemma d_envelope_periodic {f : Fn}
    (hp : Function.Periodic f (period : ℂ)) (d : ℝ) :
    Function.Periodic (envelopeC f d) (period : ℂ) := by
  intro z
  have hshift (u : ℂ) :
      f (z + (period : ℂ) + u) = f (z + u) := by
    rw [add_right_comm]
    exact hp (z + u)
  simp only [envelopeC, envelope, hshift]

private lemma d_deriv_back_two {f : Fn} {r d B v : ℝ}
    (hd : 0 < d) (ha : StripFunction (r+d) f)
    (hb : rowBound 2 f (r+d) B) (hB : 0 < B)
    (hv : |v| ≤ r) (a : ℝ) :
    LTwo (horizontalRow v) (back a (deriv f)) ((4/d)*B) := by
  have henv : rowBound 2 (envelopeC f d) r B :=
    circle_rows (Or.inr rfl) hd ha hb
  have hc : ContinuousOn (envelopeC f d) (strip r) :=
    envelope_continuous hd ha.1.continuousOn
  have hp := d_envelope_periodic ha.2.1 d
  have hrow := d_back_two hc hp henv hB hv a
  have hfac : 0 ≤ 4 / d := by positivity
  have hn (x : ℝ) (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have hmul := hrow.mul_left
    (u := fun _ : ℂ => ((4 / d : ℝ) : ℂ)) hfac
    (Filter.Eventually.of_forall fun _ => (hn _ hfac).le)
  apply hmul.mono
  filter_upwards [horizontal_support hv] with z hz
  have hm : z - (a : ℂ) ∈ strip r := by
    simpa [strip] using hz
  have hw := circle_pointwise (f := f) (r := r) hd ha.1
    (z - (a : ℂ)) hm
  change ‖deriv f (z - (a : ℂ))‖ ≤
    ‖((4 / d : ℝ) : ℂ) * (envelope f d (z - (a : ℂ)) : ℂ)‖
  rw [norm_mul, hn _ hfac, hn _ hw.1]
  exact hw.2.1

theorem d_bounds {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e v : ℝ} {V A R w : Fn}
    (h : Prepared L Ω α r s η M k e V A R w)
    (hv : |v| ≤ r+η*s) :
    let p := make L α V A R w
    LTwo (horizontalRow v) p.D (k*s^2*e) ∧
    LTwo (horizontalRow v) (back p.t p.D) (k*s^2*e) ∧
    LTwo (horizontalRow v) (back p.t (deriv p.D)) ((4*k/η)*s*e) := by
  have hD : (make L α V A R w).D = delta α w :=
    (make L α V A R w).D_same rfl
  have ht : (make L α V A R w).t = (α : ℂ) := rfl
  simp only [hD, ht]
  have hs := h.hs
  have hη := h.hη
  have hd : 0 < η*s := mul_pos hη hs
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.hk
  have he := h.he
  have hB : 0 < k*s^2*e := by positivity
  have ha := d_delta_strip h.hw.regular α
  have hb := h.hw.diff
  have hwid : r+2*(η*s) = (r+η*s)+η*s := by ring
  rw [hwid] at ha hb
  have hv' : |v| ≤ (r+η*s)+η*s :=
    hv.trans (le_add_of_nonneg_right hd.le)
  refine ⟨row_two_of_bound ha.1.continuousOn hv' hB hb,
    d_back_two ha.1.continuousOn ha.2.1 hb hB hv' α, ?_⟩
  apply (d_deriv_back_two hd ha hb hB hv α).change_bound
  field_simp <;> ring

end TwistBand
