-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Cocycle
public import TwistBand.IrrationalShift
public import TwistBand.SpeedBound
public import TwistBand.Tangents

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma displacement_reduce {g : ℝ → ℝ}
    (hp : Function.Periodic g period) (x : ℝ) :
    ∃ y ∈ Icc (0 : ℝ) period, g y = g x := by
  have hp0 : 0 < period := by
    unfold period
    positivity
  let n : ℤ := ⌊x / period⌋
  have h₁ : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hp0).mp (Int.floor_le (x / period))
  have h₂ : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hp0).mp (Int.lt_floor_add_one (x / period))
  refine ⟨x - (n : ℝ) * period, ⟨sub_nonneg.mpr h₁, by linarith⟩, ?_⟩
  have h := hp.zsmul n (x - (n : ℝ) * period)
  rw [zsmul_eq_mul, sub_add_cancel] at h
  exact h.symm

private lemma displacement_periodic_of_differences {g : ℝ → ℝ} {α : ℝ}
    (hc : Continuous g) (hp : Function.Periodic g period)
    (he : ∀ x y, g (x + α) - g (y + α) = g x - g y) :
    Function.Periodic g α := by
  have hp0 : 0 < period := by
    unfold period
    positivity
  have hne : (Icc (0 : ℝ) period).Nonempty :=
    ⟨0, le_rfl, hp0.le⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  have hmin (x : ℝ) : g a ≤ g x := by
    obtain ⟨y, hy, hxy⟩ := displacement_reduce hp x
    rw [← hxy]
    exact ha hy
  intro x
  have hback := he x (a - α)
  rw [sub_add_cancel] at hback
  linarith only [he x a, hback, hmin (a + α), hmin (a - α)]

private lemma positiveSpeed_of_translated_inverse {V H : ℝ → ℝ} {c : ℝ}
    (hv : Continuous V) (hs : PositiveSpeed H)
    (hcomp : ∀ y, H (V y) = y + c) :
    PositiveSpeed V := by
  obtain ⟨hdH, hcH⟩ := contDiff_one_iff_deriv.mp hs.1
  have hder (y : ℝ) : HasDerivAt V (deriv H (V y))⁻¹ y := by
    have hH : HasDerivAt H (deriv H (V y)) (V y) :=
      (hdH (V y)).hasDerivAt
    have hleft : (fun z => H z - c) ∘ V =ᶠ[𝓝 y] id := by
      apply Eventually.of_forall
      intro z
      change H (V z) - c = z
      rw [hcomp, add_sub_cancel_right]
    exact HasDerivAt.of_local_left_inverse hv.continuousAt
      (hH.sub_const c) (hs.2 (V y)).ne' hleft
  have hdV : deriv V = fun y => (deriv H (V y))⁻¹ :=
    funext fun y => (hder y).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun y => (hder y).differentiableAt, ?_⟩, ?_⟩
  · rw [hdV]
    exact (hcH.comp hv).inv₀ (fun y => (hs.2 (V y)).ne')
  · intro y
    rw [(hder y).deriv]
    exact inv_pos.mpr (hs.2 (V y))

theorem lift_speed {f V H : ℝ → ℝ} {α : ℝ}
    (hv : BaseConjugacy f α V) (hi : Irrational (α / period))
    (hl : Lift H) (hs : PositiveSpeed H) (hb : BoundedSlopes H)
    (he : ∀ x y, H (f x) - H (f y) = H x - H y) :
    PositiveSpeed V := by
  obtain ⟨hvLift, hvBound, _, hvEq⟩ := hv
  obtain ⟨e, heV, _, _, _⟩ := slope_lift_homeomorph hvBound hvLift
  have hV : Continuous V := by
    rw [← heV]
    exact e.continuous
  let d : ℝ → ℝ := fun y => H (V y) - y
  have hdc : Continuous d :=
    (hs.1.continuous.comp hV).sub continuous_id
  have hdp : Function.Periodic d period := by
    intro y
    dsimp [d]
    rw [hvLift y, hl (V y)]
    ring
  have hde : ∀ x y, d (x + α) - d (y + α) = d x - d y := by
    intro x y
    dsimp [d]
    rw [← hvEq x, ← hvEq y]
    linarith only [he (V x) (V y)]
  have hda : Function.Periodic d α :=
    displacement_periodic_of_differences hdc hdp hde
  have hdconst : ∀ y, d y = d 0 :=
    constant_displacement d α hdc hdp hda hi
  apply positiveSpeed_of_translated_inverse (c := d 0) hV hs
  intro y
  have h : H (V y) - y = d 0 := hdconst y
  linarith

end TwistBand
