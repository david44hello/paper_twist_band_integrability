-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Region
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Region

theorem fiber_between {F : Plane → Plane} {U : Set Plane} {D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    (b : Band F U D γ) {c d : ℝ} (hc : c ∈ D) (hd : d ∈ D)
    (x p : ℝ) (hp : p ∈ uIcc (γ c x) (γ d x)) :
    ∃ t ∈ uIcc c d, t ∈ D ∧ γ t x = p := by
  have hsub : uIcc c d ⊆ D := by
    rcases le_total c d with hcd | hdc
    · rw [uIcc_of_le hcd]
      exact b.interval.connected.out hc hd
    · rw [uIcc_of_ge hdc]
      exact b.interval.connected.out hd hc
  have hline : Continuous (fun t : ℝ => (x, t)) := by
    fun_prop
  have hcomp : ContinuousOn (leafMap γ ∘ (fun t : ℝ => (x, t))) (uIcc c d) :=
    b.joint.comp hline.continuousOn (fun _ ht => hsub ht)
  have hcont : ContinuousOn (fun t : ℝ => γ t x) (uIcc c d) :=
    hcomp.snd
  obtain ⟨t, ht, he⟩ := intermediate_value_uIcc hcont hp
  exact ⟨t, ht, hsub ht, he⟩

theorem twist_on_band {F : Plane → Plane} {U : Set Plane} {D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    (h : Twist F U) (b : Band F U D γ) : IsVerticalTwist F (bandSet D γ) := by
  have hmem : ∀ x p : ℝ, (x, p) ∈ bandSet D γ ↔ ∃ c ∈ D, γ c x = p := by
    intro x p
    constructor
    · rintro ⟨⟨y, c⟩, hc, he⟩
      change (y, γ c y) = (x, p) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(x, c), hc, rfl⟩
  apply vertical_twist_on_interval h (bandSet D γ)
  · rintro z ⟨⟨x, c⟩, hc, rfl⟩
    exact b.inside c hc x
  · intro x
    constructor
    intro p hp q hq r hr
    obtain ⟨c, hc, rfl⟩ := (hmem x p).mp hp
    obtain ⟨d, hd, rfl⟩ := (hmem x q).mp hq
    have hr' : r ∈ uIcc (γ c x) (γ d x) := by
      rw [uIcc_of_le (hr.1.trans hr.2)]
      exact hr
    obtain ⟨t, _, ht, he⟩ := fiber_between b hc hd x r hr'
    exact (hmem x r).mpr ⟨t, ht, he⟩

end TwistBand
