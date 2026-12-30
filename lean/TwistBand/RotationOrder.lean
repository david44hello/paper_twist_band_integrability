-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound
public import TwistBand.IrrationalShift
public import TwistBand.BandGlue

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem exists_periodic_minimum (d : ℝ → ℝ)
    (hc : Continuous d) (hp : Function.Periodic d period) :
    ∃ y : ℝ, ∀ x : ℝ, d y ≤ d x := by
  have hpos : 0 < period := by
    unfold period
    positivity
  have hne : (Icc (0 : ℝ) period).Nonempty :=
    ⟨0, le_rfl, hpos.le⟩
  obtain ⟨y, _, hy⟩ :=
    isCompact_Icc.exists_isMinOn hne hc.continuousOn
  refine ⟨y, ?_⟩
  intro x
  let n : ℤ := ⌊x / period⌋
  have hlo : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hpos).mp (Int.floor_le (x / period))
  have hhi : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (x / period))
  rw [add_mul, one_mul] at hhi
  have hmem : x - (n : ℝ) * period ∈ Icc (0 : ℝ) period := by
    constructor <;> linarith
  have hper : Function.Periodic d ((n : ℝ) * period) := by
    simpa only [zsmul_eq_mul] using hp.zsmul n
  calc
    d y ≤ d (x - (n : ℝ) * period) := hy hmem
    _ = d x := by
      simpa only [sub_add_cancel] using
        (hper (x - (n : ℝ) * period)).symm

theorem rotation_order {f g V W : ℝ → ℝ} {α β : ℝ}
    (hV : BaseConjugacy f α V) (hW : BaseConjugacy g β W) :
    ((∀ x, f x ≤ g x) → α ≤ β) ∧ ((∀ x, f x < g x) → α < β) := by
  obtain ⟨v, hv, _, _, _⟩ :=
    slope_lift_homeomorph hV.2.1 hV.1
  obtain ⟨w, hw, hmono, _, hinv⟩ :=
    slope_lift_homeomorph hW.2.1 hW.1
  subst V
  subst W
  let H : ℝ → ℝ := fun y => w.symm (v y)
  have hH : Continuous H :=
    w.symm.continuous.comp v.continuous
  have hLift : Lift H := by
    intro x
    change w.symm (v (x + period)) = w.symm (v x) + period
    rw [hV.1 x, hinv (v x)]
  have hper : Function.Periodic (fun x => H x - x) period := by
    intro x
    change H (x + period) - (x + period) = H x - x
    rw [hLift x]
    ring
  obtain ⟨y, hmin⟩ :=
    exists_periodic_minimum (fun x => H x - x)
      (hH.sub continuous_id) hper
  have hstep : H y + α ≤ H (y + α) := by
    have h := hmin (y + α)
    change H y - y ≤ H (y + α) - (y + α) at h
    linarith
  have hcoord : ∀ x, w (H x) = v x := by
    intro x
    exact w.apply_symm_apply (v x)
  have hf : w (H (y + α)) = f (v y) := by
    rw [hcoord (y + α), hV.2.2.2 y]
  have hg : w (H y + β) = g (v y) := by
    rw [← hW.2.2.2 (H y), hcoord y]
  constructor
  · intro h
    have hcmp : H (y + α) ≤ H y + β := by
      apply hmono.le_iff_le.mp
      rw [hf, hg]
      exact h (v y)
    linarith
  · intro h
    have hcmp : H (y + α) < H y + β := by
      apply hmono.lt_iff_lt.mp
      rw [hf, hg]
      exact h (v y)
    linarith

end TwistBand
