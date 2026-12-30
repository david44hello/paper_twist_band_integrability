-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem analytic_linear_comp {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set Plane} {g : Plane → E}
    (hg : AnalyticOnNhd ℝ g U) (L : E →L[ℝ] ℝ) :
    AnalyticOnNhd ℝ (L ∘ g) U := by
  intro z hz
  apply AnalyticAt.comp
  · apply ContinuousLinearMap.analyticAt
  · exact hg z hz

theorem partials_analytic {U : Set Plane} (hU : IsOpen U)
    {f : Plane → ℝ} (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (dx f) U ∧ AnalyticOnNhd ℝ (dp f) U := by
  have hdf : AnalyticOnNhd ℝ (fderiv ℝ f) U := by
    intro z hz
    apply AnalyticAt.fderiv
    exact hf z hz
  have hev (v : Plane) :
      AnalyticOnNhd ℝ (fun w => fderiv ℝ f w v) U :=
    analytic_linear_comp hdf (ContinuousLinearMap.apply ℝ ℝ v)
  constructor
  · intro z hz
    refine (hev (1, 0) z hz).congr ?_
    filter_upwards [hU.mem_nhds hz] with w hw
    have hline : HasDerivAt (fun x : ℝ => (x, w.2)) ((1, 0) : Plane) w.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have hd := (hf w hw).differentiableAt.hasFDerivAt
    exact (hd.comp_hasDerivAt w.1 hline).deriv.symm
  · intro z hz
    refine (hev (0, 1) z hz).congr ?_
    filter_upwards [hU.mem_nhds hz] with w hw
    have hline : HasDerivAt (fun p : ℝ => (w.1, p)) ((0, 1) : Plane) w.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hd := (hf w hw).differentiableAt.hasFDerivAt
    exact (hd.comp_hasDerivAt w.2 hline).deriv.symm

theorem jacobian_analytic {Φ : Plane → Plane} {T : Set ℝ}
    (hT : IsOpen T) (hΦ : AnalyticOnNhd ℝ Φ (cylinder T)) :
    AnalyticOnNhd ℝ (jac Φ) (cylinder T) := by
  have hU : IsOpen (cylinder T) := hT.preimage continuous_snd
  have h₁ : AnalyticOnNhd ℝ (Prod.fst ∘ Φ) (cylinder T) :=
    analytic_linear_comp hΦ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h₂ : AnalyticOnNhd ℝ (Prod.snd ∘ Φ) (cylinder T) :=
    analytic_linear_comp hΦ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨hx₁, hp₁⟩ := partials_analytic hU h₁
  obtain ⟨hx₂, hp₂⟩ := partials_analytic hU h₂
  intro z hz
  exact ((hx₁ z hz).mul (hp₂ z hz)).sub ((hp₁ z hz).mul (hx₂ z hz))

theorem partials_period {f : Plane → ℝ} {T : Set ℝ} (hT : IsOpen T)
    (c : ℝ) (hf : ∀ t ∈ T, ∀ y : ℝ, f (y + period, t) = f (y, t) + c)
    {t : ℝ} (ht : t ∈ T) (y : ℝ) :
    dx f (y + period, t) = dx f (y, t) ∧
    dp f (y + period, t) = dp f (y, t) := by
  constructor
  · let g : ℝ → ℝ := fun x => f (x, t)
    have he : (fun x => g (x + period)) =ᶠ[𝓝 y] (fun x => g x + c) :=
      Filter.Eventually.of_forall (hf t ht)
    change deriv g (y + period) = deriv g y
    simpa only [deriv_comp_add_const, deriv_add_const] using he.deriv_eq
  · have he : (fun s => f (y + period, s)) =ᶠ[𝓝 t]
        (fun s => f (y, s) + c) := by
      filter_upwards [hT.mem_nhds ht] with s hs
      exact hf s hs y
    change deriv (fun s => f (y + period, s)) t = deriv (fun s => f (y, s)) t
    simpa only [deriv_add_const] using he.deriv_eq

theorem jacobian_period {Φ : Plane → Plane} {T : Set ℝ} (hT : IsOpen T)
    (hp : ∀ t ∈ T, ∀ y : ℝ, Φ (y+period,t) = ((Φ (y,t)).1 + period,(Φ (y,t)).2)) :
    ∀ t ∈ T, Function.Periodic (fun y : ℝ => jac Φ (y,t)) period := by
  intro t ht y
  obtain ⟨hx₁, hp₁⟩ := partials_period (f := Prod.fst ∘ Φ) hT period
    (fun s hs x => congrArg Prod.fst (hp s hs x)) ht y
  obtain ⟨hx₂, hp₂⟩ := partials_period (f := Prod.snd ∘ Φ) hT 0
    (by
      intro s hs x
      rw [add_zero]
      have h := congrArg Prod.snd (hp s hs x)
      exact h) ht y
  change jac Φ (y + period, t) = jac Φ (y, t)
  unfold jac
  rw [hx₁, hp₁, hx₂, hp₂]

end TwistBand
