-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.EnvelopeLocal
public import TwistBand.EnvelopeRows
public import TwistBand.RowTranslate
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Sample
open Division RowLoss
theorem majorant {r d B v : ℝ} {f : Fn} {p : ℕ} (hp : p=1 ∨ p=2) (hd : 0 < d)
    (ha : AnalyticOnNhd ℂ f (strip (r+d))) (hper : Function.Periodic f (period:ℂ))
    (hb : rowBound p f (r+d) B) (hv : |v| ≤ r) :
    let G := fun x : ℝ => 10*(‖f (x+(v:ℂ)*Complex.I)‖^p + ‖envelopeC f d (x+(v:ℂ)*Complex.I)‖^p)
    Continuous G ∧ Function.Periodic G period ∧ (∀ x, 0 ≤ G x) ∧
      (∫ x in (0:ℝ)..period, G x) ≤ 20*period*B^p := by
  have hpos : 0 < period := by
    unfold period
    positivity
  have hv' : |v| ≤ r + d := hv.trans (le_add_of_nonneg_right hd.le)
  have hf : ContinuousOn f (strip (r+d)) := ha.continuousOn
  have he : ContinuousOn (envelopeC f d) (strip r) :=
    envelope_continuous hd hf
  have heb : rowBound p (envelopeC f d) r B :=
    circle_rows_complex hp hd ⟨ha, hper⟩ hb
  have heper : Function.Periodic (envelopeC f d) (period : ℂ) := by
    intro w
    have hshift (u : ℂ) : f (w + (period : ℂ) + u) = f (w + u) := by
      rw [add_right_comm w (period : ℂ) u]
      exact hper (w + u)
    unfold envelopeC envelope
    simp only [hshift]
  let z : ℝ → ℂ := fun x => (x : ℂ) + (v : ℂ) * Complex.I
  have hz : Continuous z := Complex.continuous_ofReal.add continuous_const
  have hzr : ∀ x : ℝ, z x ∈ strip r := by
    intro x
    change |(z x).im| ≤ r
    simpa [z] using hv
  have hzrd : ∀ x : ℝ, z x ∈ strip (r+d) := by
    intro x
    change |(z x).im| ≤ r + d
    simpa [z] using hv'
  have hzp (x : ℝ) : z (x + period) = z x + (period : ℂ) := by
    unfold z
    rw [Complex.ofReal_add, add_right_comm]
  let F : ℝ → ℝ := fun x => ‖f (z x)‖ ^ p
  let E : ℝ → ℝ := fun x => ‖envelopeC f d (z x)‖ ^ p
  have hF : Continuous F :=
    (hf.comp_continuous hz hzrd).norm.pow p
  have hE : Continuous E :=
    (he.comp_continuous hz hzr).norm.pow p
  have hFI : (∫ x in (0 : ℝ)..period, F x) ≤ B^p * period := by
    apply (div_le_iff₀ hpos).mp
    exact hb v hv'
  have hEI : (∫ x in (0 : ℝ)..period, E x) ≤ B^p * period := by
    apply (div_le_iff₀ hpos).mp
    exact heb v hv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun _ : ℝ => (10 : ℝ)) := continuous_const
    exact hc.mul (hF.add hE)
  · intro x
    change 10 * (F (x + period) + E (x + period)) = 10 * (F x + E x)
    unfold F E
    rw [hzp x, hper (z x), heper (z x)]
  · intro x
    positivity
  · change (∫ x in (0 : ℝ)..period, 10 * (F x + E x)) ≤ 20 * period * B^p
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (hF.intervalIntegrable _ _) (hE.intervalIntegrable _ _)]
    calc
      _ ≤ 10 * (B^p * period + B^p * period) :=
        mul_le_mul_of_nonneg_left (add_le_add hFI hEI) (by norm_num)
      _ = 20 * period * B^p := by ring

end Sample

end TwistBand
