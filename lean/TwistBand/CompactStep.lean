-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound
public import TwistBand.IrrationalShift
public import TwistBand.BandGlue

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma continuousOn_of_open_step_image {D : Set ℝ} (σ : ℝ → ℝ)
    (hs : StrictMonoOn σ D) (ho : IsOpen (σ '' D)) :
    ContinuousOn σ D := by
  intro c hc
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hmem : σ c ∈ σ '' D := ⟨c, hc, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hmem)
  obtain ⟨t, ht, htmin⟩ := exists_between (lt_min hε hr)
  have hte : t < ε := lt_of_lt_of_le htmin (min_le_left _ _)
  have htr : t < r := lt_of_lt_of_le htmin (min_le_right _ _)
  have hleft : σ c - t ∈ σ '' D := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hright : σ c + t ∈ σ '' D := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨a, ha, hea⟩ := hleft
  obtain ⟨b, hb, heb⟩ := hright
  have hac : a < c := by
    apply lt_of_not_ge
    intro h
    have hle := hs.monotoneOn hc ha h
    linarith
  have hcb : c < b := by
    apply lt_of_not_ge
    intro h
    have hle := hs.monotoneOn hb hc h
    linarith
  refine ⟨min (c - a) (b - c), lt_min (sub_pos.mpr hac) (sub_pos.mpr hcb), ?_⟩
  intro x hx hdist
  rw [Real.dist_eq, abs_lt] at hdist
  have hax : a < x := by
    linarith [hdist.1, min_le_left (c - a) (b - c)]
  have hxb : x < b := by
    linarith [hdist.2, min_le_right (c - a) (b - c)]
  have hlo := hs ha hx hax
  have hhi := hs hx hb hxb
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem open_step_image {D : Set ℝ} (hD : Interval D) (σ : ℝ → ℝ)
    (hs : StrictMonoOn σ D) (ho : IsOpen (σ '' D)) :
    Interval (σ '' D) := by
  have hcont := continuousOn_of_open_step_image σ hs ho
  refine ⟨ho, ?_, hD.nonempty.image σ⟩
  constructor
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hz
  have hab : a ≤ b := by
    apply le_of_not_gt
    intro hba
    exact (not_lt_of_ge (hz.1.trans hz.2)) (hs hb ha hba)
  have hsub : Icc a b ⊆ D := hD.connected.out ha hb
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc hab (hcont.mono hsub) hz
  exact ⟨w, hsub hw, he⟩

end TwistBand
