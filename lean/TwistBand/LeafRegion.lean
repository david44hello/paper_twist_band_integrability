-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Family
public import TwistBand.MomentumAnalytic
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
theorem label_interval {T : Set ℝ} (ht : Interval T) (ρ : ℝ → ℝ)
    (hc : ContinuousOn ρ T) (hi : InjOn ρ T) : Interval (ρ '' T) := by
  have segment {S : Set ℝ} (hs : OrdConnected S) {a b : ℝ}
      (ha : a ∈ S) (hb : b ∈ S) : Icc a b ⊆ S := by
    rcases hs with ⟨h⟩
    exact @h a ha b hb
  have hconn : OrdConnected (ρ '' T) := by
    constructor
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases le_total a b with hab | hba
    · have hs := segment ht.connected ha hb
      exact (intermediate_value_Icc hab (hc.mono hs)).trans (Set.image_mono hs)
    · have hs := segment ht.connected hb ha
      exact (intermediate_value_Icc' hba (hc.mono hs)).trans (Set.image_mono hs)
  refine ⟨?_, hconn, ht.nonempty.image ρ⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t, htT, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ht.op.mem_nhds htT)
  let a := t - ε / 2
  let b := t + ε / 2
  have hat : a < t := by
    dsimp [a]
    linarith
  have htb : t < b := by
    dsimp [b]
    linarith
  have ha : a ∈ T := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a]
    constructor <;> linarith
  have hb : b ∈ T := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [b]
    constructor <;> linarith
  have hL := segment ht.connected ha htT
  have hR := segment ht.connected htT hb
  have hleft : ρ a ∉ ρ '' Icc t b := by
    rintro ⟨x, hx, he⟩
    have hax : a = x := hi ha (hR hx) he.symm
    exact (lt_of_lt_of_le hat hx.1).ne hax
  have hright : ρ b ∉ ρ '' Icc a t := by
    rintro ⟨x, hx, he⟩
    have hxb : x = b := hi (hL hx) hb he
    exact (lt_of_le_of_lt hx.2 htb).ne hxb
  have ha' : ρ a ∈ ρ '' T := ⟨a, ha, rfl⟩
  have hb' : ρ b ∈ ρ '' T := ⟨b, hb, rfl⟩
  rcases le_total (ρ a) (ρ b) with hab | hba
  · have h₁ : ρ a < ρ t := by
      apply lt_of_not_ge
      intro h
      exact hleft (intermediate_value_Icc htb.le (hc.mono hR) ⟨h, hab⟩)
    have h₂ : ρ t < ρ b := by
      apply lt_of_not_ge
      intro h
      exact hright (intermediate_value_Icc hat.le (hc.mono hL) ⟨hab, h⟩)
    exact Filter.mem_of_superset (Icc_mem_nhds h₁ h₂) (segment hconn ha' hb')
  · have h₁ : ρ b < ρ t := by
      apply lt_of_not_ge
      intro h
      exact hright (intermediate_value_Icc' hat.le (hc.mono hL) ⟨h, hba⟩)
    have h₂ : ρ t < ρ a := by
      apply lt_of_not_ge
      intro h
      exact hleft (intermediate_value_Icc' htb.le (hc.mono hR) ⟨hba, h⟩)
    exact Filter.mem_of_superset (Icc_mem_nhds h₁ h₂) (segment hconn hb' ha')

end TwistBand
