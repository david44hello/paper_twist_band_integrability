-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Atlas

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Function
namespace TwistBand

theorem atlas_compatibility {F : Plane → Plane} {D : Set ℝ} {U : Set Plane}
    {γ : ℝ → ℝ → ℝ} (b : Band F U D γ) (tw : IsVerticalTwist F (Region.bandSet D γ))
    (a : Atlas F D γ) : Interval a.steps ∧ ∃ ρ, a.Compatible ρ := by
  classical
  have hrot : ∀ c : ℝ, ∃ α : ℝ, c ∈ D →
      ∃ V : ℝ → ℝ, BaseConjugacy (successor F (γ c)) α V := by
    intro c
    by_cases hc : c ∈ D
    · obtain ⟨α, V, hV⟩ :=
        (a.chart ⟨c, hc⟩).rotational (a.center ⟨c, hc⟩)
      exact ⟨α, fun _ => ⟨V, hV⟩⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose σ hσ using hrot
  have hstrict : StrictMonoOn σ D := by
    intro c hc d hd hcd
    obtain ⟨V, hV⟩ := hσ c hc
    obtain ⟨W, hW⟩ := hσ d hd
    apply (rotation_order hV hW).2
    intro x
    exact tw x (γ c x) (γ d x)
      ⟨(x, c), hc, rfl⟩ ⟨(x, d), hd, rfl⟩ (b.order x hc hd hcd)
  have hcharts : ∀ i : D, ∃ r : ℝ → ℝ, BijOn r (a.T i) (a.J i) ∧
      ∀ t ∈ a.T i, σ (r t) = t ∧
        ∀ y, (a.Φ i (y,t)).2 = γ (r t) (chartBase (a.Φ i) t y) := by
    intro i
    obtain ⟨r, hr, hleaf⟩ := (a.chart i).leaves
    refine ⟨r, hr, ?_⟩
    intro t ht
    have hc : r t ∈ D := a.sub i (hr.mapsTo ht)
    obtain ⟨V, hV⟩ := hσ (r t) hc
    have hW := a.base_conjugacy i t ht (r t) (hleaf t ht)
    refine ⟨le_antisymm ?_ ?_, hleaf t ht⟩
    · exact (rotation_order hV hW).1 (fun _ => le_rfl)
    · exact (rotation_order hW hV).1 (fun _ => le_rfl)
  have himage : σ '' D = a.steps := by
    unfold Atlas.steps
    ext t
    constructor
    · rintro ⟨c, hc, rfl⟩
      let i : D := ⟨c, hc⟩
      obtain ⟨r, hr, hstep⟩ := hcharts i
      obtain ⟨s, hs, hrs⟩ := hr.surjOn (a.center i)
      have heq : r s = c := hrs
      have hsc : σ c = s := (congrArg σ heq).symm.trans (hstep s hs).1
      rw [hsc]
      exact mem_iUnion.mpr ⟨i, hs⟩
    · intro ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      obtain ⟨r, hr, hstep⟩ := hcharts i
      exact ⟨r t, a.sub i (hr.mapsTo hi), (hstep t hi).1⟩
  have hopen : IsOpen a.steps := by
    unfold Atlas.steps
    exact isOpen_iUnion fun i => (a.chart i).interval.op
  have hmaps : MapsTo σ D a.steps := by
    intro c hc
    rw [← himage]
    exact ⟨c, hc, rfl⟩
  let ρ : ℝ → ℝ := invFunOn σ D
  have hρ : ∀ t ∈ a.steps, ρ t ∈ D ∧ σ (ρ t) = t := by
    intro t ht
    rw [← himage] at ht
    apply invFunOn_pos
    exact ht
  have hleft : ∀ c ∈ D, ρ (σ c) = c := by
    intro c hc
    have hi := hρ (σ c) (hmaps hc)
    exact hstrict.injOn hi.1 hc hi.2
  constructor
  · rw [← himage]
    apply open_step_image b.interval σ hstrict
    rw [himage]
    exact hopen
  · refine ⟨ρ, ?_⟩
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · intro t ht
        exact (hρ t ht).1
      · intro t ht u hu he
        exact (hρ t ht).2.symm.trans ((congrArg σ he).trans (hρ u hu).2)
      · intro c hc
        exact ⟨σ c, hmaps hc, hleft c hc⟩
    · intro i t ht
      obtain ⟨r, hr, hstep⟩ := hcharts i
      have hj : r t ∈ a.J i := hr.mapsTo ht
      have he : ρ t = r t := by
        calc
          ρ t = ρ (σ (r t)) := congrArg ρ (hstep t ht).1.symm
          _ = r t := hleft (r t) (a.sub i hj)
      rw [he]
      exact ⟨hj, (hstep t ht).2⟩

end TwistBand
