-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalField
public import TwistBand.EulerStrip
public import TwistBand.EulerMean
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma difference_box {α r d a : ℝ} (hd : 0 < d) (ha : a+d ≤ r)
    {z : ComplexPlane} (hz : z ∈ closedBox α a d) :
    z ∈ closedBox α r d ∧ (z.1-z.2,z.2) ∈ closedBox α r d := by
  change |z.1.im| ≤ a ∧ ‖z.2 - (α : ℂ)‖ ≤ d at hz
  have ht : |z.2.im| ≤ d := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (z.2 - (α : ℂ))).trans hz.2
  refine ⟨⟨hz.1.trans (by linarith), hz.2⟩, ⟨?_, hz.2⟩⟩
  change |(z.1 - z.2).im| ≤ r
  rw [Complex.sub_im]
  have hy := abs_le.mp hz.1
  have ht' := abs_le.mp ht
  apply abs_le.mpr
  constructor <;> linarith only [hy.1, hy.2, ht'.1, ht'.2, ha]

private lemma difference_shift_analytic (z : ComplexPlane) :
    AnalyticAt ℂ (fun w : ComplexPlane => (w.1-w.2,w.2)) z := by
  let S : ComplexPlane →L[ℂ] ComplexPlane :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ)
  change AnalyticAt ℂ S z
  apply ContinuousLinearMap.analyticAt

theorem subtract_field {α r d a : ℝ} {E A : Trial} (hd : 0 < d) (ha : a+d ≤ r)
    (he : Raw α r d E) (hf : Raw α r d A) :
    Raw α a d (fun y t => E y t - backward (sectionAt A t) t y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzr, hm⟩ := difference_box hd ha hz
    have hshift : AnalyticAt ℂ
        (fun w : ComplexPlane => A (w.1-w.2) w.2) z := by
      exact (hf.an (z.1-z.2,z.2) hm).comp
        (f := fun w : ComplexPlane => (w.1-w.2,w.2))
        (difference_shift_analytic z)
    exact (he.an z hzr).sub ((hf.an z hzr).sub hshift)
  · intro z hz
    obtain ⟨hzr, hm⟩ := difference_box hd ha hz
    have hp : A (z.1 - z.2 + period) z.2 = A (z.1 - z.2) z.2 :=
      hf.period_eq (z.1-z.2,z.2) hm
    have hcomm : z.1 + period - z.2 = z.1 - z.2 + period := by
      abel
    change E (z.1 + period) z.2 -
        (A (z.1 + period) z.2 - A (z.1 + period - z.2) z.2) =
      E z.1 z.2 - (A z.1 z.2 - A (z.1 - z.2) z.2)
    rw [he.period_eq z hzr, hf.period_eq z hzr, hcomm, hp]
  · intro z hz
    obtain ⟨hzr, hm⟩ := difference_box hd ha hz
    have hc : A (conj z.1 - conj z.2) (conj z.2) =
        conj (A (z.1 - z.2) z.2) := by
      rw [← map_sub]
      exact hf.real (z.1-z.2,z.2) hm
    change E (conj z.1) (conj z.2) -
        (A (conj z.1) (conj z.2) -
          A (conj z.1 - conj z.2) (conj z.2)) =
      conj (E z.1 z.2 - (A z.1 z.2 - A (z.1 - z.2) z.2))
    rw [he.real z hzr, hf.real z hzr, hc, map_sub, map_sub]

end Joint

end TwistBand
