-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PhaseD
public import TwistBand.PhaseAR

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Fixed Phase

private lemma j_back_two {f : Fn} {r v B : ℝ}
    (hc : ContinuousOn f (strip r))
    (hp : Function.Periodic f (period : ℂ))
    (hv : |v| ≤ r) (hB : 0 < B)
    (hb : rowBound 2 f r B) (a : ℝ) :
    LTwo (horizontalRow v) (back a f) B := by
  have hs : Continuous (fun z : ℂ => z - (a : ℂ)) :=
    continuous_id.sub continuous_const
  have hm : MapsTo (fun z : ℂ => z - (a : ℂ)) (strip r) (strip r) := by
    intro z hz
    change |(z - (a : ℂ)).im| ≤ r
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hz
  have hc' : ContinuousOn (back a f) (strip r) :=
    hc.comp hs.continuousOn hm
  apply row_two_of_bound hc' hv hB
  intro u hu
  rw [row_translate hc hp hu 2 a]
  exact hb u hu

private lemma j_two_of_sub {μ : Measure ℂ} {f g : Fn} {B : ℝ}
    (hd : LTwo μ (f - g) B) (hg : LTwo μ g B) :
    LTwo μ f (B + B) := by
  simpa only [sub_add_cancel] using hd.add hg

theorem combined_flux_bound {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e v : ℝ} {V A R w : Fn}
    (h : Prepared L Ω α r s η M k e V A R w) (hv : |v| ≤ r+η*s)
    (ha : let p := make L α V A R w
          ∀ y ∈ strip (r+η*s), ‖(p.a ∘ p.g) y‖ ≤ M ∧
             ‖back p.t (p.a ∘ p.g) y‖ ≤ M) :
    let p := make L α V A R w
    LTwo (horizontalRow v) p.J ((2 + M*k)*s^2*e) ∧
    LTwo (horizontalRow v) (back p.t p.J) ((2 + M*k)*s^2*e) := by
  intro p
  obtain ⟨hchange, hchangeBack, _⟩ := ar_changes h hv
  obtain ⟨hD, hDBack, _⟩ := d_bounds h hv
  have hB : 0 < s^2*e := mul_pos (pow_pos h.hs 2) h.he
  have hsmall : 4*k*e / η ≤ 1 := by
    apply (div_le_iff₀ h.hη).2
    linarith only [h.small, h.hη]
  have hle : (4*k/η)*s^2*e^2 ≤ s^2*e := by
    calc
      (4*k/η)*s^2*e^2 = (4*k*e / η) * (s^2*e) := by ring
      _ ≤ 1 * (s^2*e) := mul_le_mul_of_nonneg_right hsmall hB.le
      _ = s^2*e := one_mul _
  have hv' : |v| ≤ r+4*(η*s) := by
    linarith only [hv, mul_pos h.hη h.hs]
  have hc : ContinuousOn A (strip (r+4*(η*s))) := by
    intro z hz
    exact (h.hp.flux.1 z hz).continuousAt.continuousWithinAt
  have hA : LTwo (horizontalRow v) p.A (s^2*e) :=
    row_two_of_bound hc hv' hB h.hp.boundA
  have hABack : LTwo (horizontalRow v) (back p.t p.A) (s^2*e) :=
    j_back_two hc h.hp.flux.2.1 hv' hB h.hp.boundA α
  have hAg : LTwo (horizontalRow v) (p.A ∘ p.g) (s^2*e + s^2*e) := by
    refine j_two_of_sub (g := p.A) ?_ hA
    exact hchange.weaken hle
  have hAgBack :
      LTwo (horizontalRow v) (back p.t (p.A ∘ p.g)) (s^2*e + s^2*e) := by
    refine j_two_of_sub (g := back p.t p.A) ?_ hABack
    exact hchangeBack.weaken hle
  have hM : 0 ≤ M := le_trans zero_le_one h.hM
  have hag : ∀ᵐ y ∂(horizontalRow v), ‖(p.a ∘ p.g) y‖ ≤ M := by
    filter_upwards [horizontal_support hv] with y hy
    exact (ha y hy).1
  have hagBack :
      ∀ᵐ y ∂(horizontalRow v), ‖back p.t (p.a ∘ p.g) y‖ ≤ M := by
    filter_upwards [horizontal_support hv] with y hy
    exact (ha y hy).2
  have hcost : s^2*e + s^2*e + M*(k*s^2*e) = (2 + M*k)*s^2*e := by
    ring
  constructor
  · exact (Phase.Step.J_bound (p := p) hAg hD hM hag).change_bound hcost
  · exact (Phase.Step.J_back_bound (p := p) hAgBack hDBack hM hagBack).change_bound hcost

end TwistBand
