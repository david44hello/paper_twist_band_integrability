-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Division
open scoped ComplexConjugate

private theorem backward_integral_shift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hc : Continuous g) (hp : Function.Periodic g period)
    (α : ℝ) :
    (∫ x in (0 : ℝ)..period, g (x + α)) =
      ∫ x in (0 : ℝ)..period, g x := by
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    hc.intervalIntegrable a b
  have htail : (∫ x in period..α + period, g x) =
      ∫ x in (0 : ℝ)..α, g x := by
    calc
      _ = ∫ x in (0 : ℝ)..α, g (x + period) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
      _ = _ := by
        simp only [show ∀ x : ℝ, g (x + period) = g x from hp]
  have he := (intervalIntegral.integral_add_adjacent_intervals
    (hi 0 α) (hi α (α + period))).trans
    (intervalIntegral.integral_add_adjacent_intervals
      (hi 0 period) (hi period (α + period))).symm
  rw [htail, add_comm (∫ x in (0 : ℝ)..period, g x)] at he
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm period α]
  exact add_left_cancel he

private theorem backward_row_continuous
    {s : ℝ} {w : Fn} (hw : StripFunction s w)
    (v : ℝ) (hv : |v| ≤ s) :
    Continuous (row w v) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hz : (x : ℂ) + (v : ℂ) * Complex.I ∈ strip s := by
    simpa [strip] using hv
  have hx : ContinuousAt (fun t : ℝ => (t : ℂ) + (v : ℂ) * Complex.I) x :=
    Complex.continuous_ofReal.continuousAt.add continuousAt_const
  have hcomp (g : ℝ → ℂ) (hg : ContinuousAt g x)
      (hwg : ContinuousAt w (g x)) :
      ContinuousAt (fun t => w (g t)) x :=
    hwg.comp hg
  exact hcomp (fun t : ℝ => (t : ℂ) + (v : ℂ) * Complex.I) hx
    (hw.1 _ hz).continuousAt

private theorem backward_row_periodic
    {s : ℝ} {w : Fn} (hw : StripFunction s w) (v : ℝ) :
    Function.Periodic (row w v) period := by
  intro x
  unfold row
  rw [Complex.ofReal_add, add_right_comm]
  exact hw.2.1 _

private theorem backward_shift_strip
    {s : ℝ} {w : Fn} (hw : StripFunction s w) (α : ℝ) :
    StripFunction s (fun z => -w (z + α)) := by
  have hs (z : ℂ) (hz : z ∈ strip s) : z + (α : ℂ) ∈ strip s := by
    simpa [strip] using hz
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ (fun y : ℂ => y + (α : ℂ)) z :=
      analyticAt_id.add analyticAt_const
    have hcomp (g : ℂ → ℂ) (hg : AnalyticAt ℂ g z)
        (hwg : AnalyticAt ℂ w (g z)) :
        AnalyticAt ℂ (fun y => -w (g y)) z :=
      (hwg.comp hg).neg
    exact hcomp (fun y : ℂ => y + (α : ℂ)) ha (hw.1 _ (hs z hz))
  · intro z
    change -w (z + (period : ℂ) + (α : ℂ)) = -w (z + (α : ℂ))
    rw [add_right_comm, hw.2.1 (z + (α : ℂ))]
  · intro z hz
    change -w (conj z + (α : ℂ)) = conj (-w (z + (α : ℂ)))
    rw [map_neg, ← hw.2.2 _ (hs z hz), map_add, Complex.conj_ofReal]

private theorem backward_shift_mean
    {s : ℝ} {w : Fn} (hs : 0 ≤ s) (hw : StripFunction s w)
    (hm : MeanZero w) (α : ℝ) :
    MeanZero (fun z => -w (z + α)) := by
  have hv : |(0 : ℝ)| ≤ s := by simpa using hs
  have he := backward_integral_shift
    (backward_row_continuous hw 0 hv) (backward_row_periodic hw 0) α
  simp only [row, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.ofReal_add] at he
  unfold MeanZero at hm
  change (∫ x in (0 : ℝ)..period, -w ((x : ℂ) + (α : ℂ))) = 0
  rw [intervalIntegral.integral_neg, he, hm, neg_zero]

private theorem backward_shift_rowPower
    {s : ℝ} {w : Fn} (hw : StripFunction s w)
    (α v : ℝ) (hv : |v| ≤ s) :
    rowPower 2 (fun z => -w (z + α)) v = rowPower 2 w v := by
  have hc : Continuous (fun x : ℝ => ‖row w v x‖ ^ 2) :=
    (backward_row_continuous hw v hv).norm.pow 2
  have hp : Function.Periodic (fun x : ℝ => ‖row w v x‖ ^ 2) period := by
    intro x
    simp only [backward_row_periodic hw v x]
  have he := backward_integral_shift hc hp α
  have hnorm (x : ℝ) :
      ‖-w ((x : ℂ) + (v : ℂ) * Complex.I + (α : ℂ))‖ =
        ‖row w v (x + α)‖ := by
    simp only [norm_neg, row, Complex.ofReal_add]
    rw [add_right_comm]
  unfold rowPower
  simp only [hnorm]
  exact congrArg (fun t : ℝ => t / period) he

theorem backward_inverse {α r d M : ℝ} (hr : d < r) (hd : 0 < d)
    (h : rightInverse α r d M) (f : Fn) (hf : StripFunction r f) (hm : MeanZero f) :
    ∃ u : Fn, StripFunction (r-d) u ∧ MeanZero u ∧
      (∀ z ∈ strip (r-d), backward u α z = -f z) ∧
      ∀ B, 0 ≤ B → rowBound 1 f r B → rowBound 2 u (r-d) (M*B) := by
  obtain ⟨w, hw, hwm, hdiff, hbound, _⟩ := h f hf hm
  refine ⟨fun z => -w (z + α), backward_shift_strip hw α,
    backward_shift_mean (sub_nonneg.mpr hr.le) hw hwm α, ?_, ?_⟩
  · intro z hz
    change -w (z + (α : ℂ)) - -w (z - (α : ℂ) + (α : ℂ)) = -f z
    rw [sub_add_cancel, ← hdiff z hz]
    ring
  · intro B hB hfB v hv
    rw [backward_shift_rowPower hw α v hv]
    exact hbound B hB hfB v hv

end TwistBand
