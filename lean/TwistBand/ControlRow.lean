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

private theorem row_envelope_periodic {f : Fn}
    (hp : Function.Periodic f (period : ℂ)) (d : ℝ) :
    Function.Periodic (envelopeC f d) (period : ℂ) := by
  intro z
  have hshift (u : ℂ) :
      f (z + (period : ℂ) + u) = f (z + u) := by
    rw [add_right_comm z (period : ℂ) u]
    exact hp (z + u)
  simp only [envelopeC, envelope, hshift]

private theorem row_back_continuous {f : Fn} {r : ℝ}
    (hc : ContinuousOn f (strip r)) (α : ℝ) :
    ContinuousOn (back α f) (strip r) := by
  have hs : Continuous (fun z : ℂ => z - (α : ℂ)) :=
    continuous_id.sub continuous_const
  change ContinuousOn (f ∘ (fun z : ℂ => z - (α : ℂ))) (strip r)
  refine hc.comp hs.continuousOn ?_
  intro z hz
  change |(z - (α : ℂ)).im| ≤ r
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact hz

theorem row_envelope {f : Fn} {r d B v : ℝ} (hd : 0 < d) (hb : 0 < B)
    (hf : StripFunction (r+d) f) (hv : |v| ≤ r)
    (ha : rowBound 2 f (r+d) B) (α : ℝ) :
    LTwo (horizontalRow v) (envelopeC f d) B ∧
    LTwo (horizontalRow v) (back α (envelopeC f d)) B := by
  have hc : ContinuousOn (envelopeC f d) (strip r) :=
    envelope_continuous hd hf.1.continuousOn
  have hp : Function.Periodic (envelopeC f d) (period : ℂ) :=
    row_envelope_periodic hf.2.1 d
  have hrow : rowBound 2 (envelopeC f d) r B :=
    circle_rows (Or.inr rfl) hd hf ha
  refine ⟨row_two_of_bound hc hv hb hrow, ?_⟩
  apply row_two_of_bound (row_back_continuous hc α) hv hb
  intro t ht
  rw [row_translate hc hp ht 2 α]
  exact hrow t ht

theorem row_envelope_one {f : Fn} {r d B v : ℝ} (hd : 0 < d) (hb : 0 < B)
    (hf : StripFunction (r+d) f) (hv : |v| ≤ r)
    (ha : rowBound 1 f (r+d) B) :
    LOne (horizontalRow v) (envelopeC f d) B := by
  have hc : ContinuousOn (envelopeC f d) (strip r) :=
    envelope_continuous hd hf.1.continuousOn
  have hrow : rowBound 1 (envelopeC f d) r B :=
    circle_rows (Or.inl rfl) hd hf ha
  exact row_one_of_bound hc hv hrow

end TwistBand
