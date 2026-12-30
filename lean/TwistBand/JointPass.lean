-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.LimitPassing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
theorem limit_residual {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ}
    {Ω : Set ComplexPlane} {α r d : ℝ} {V : ℕ → Trial} {W : Trial} {e : ℕ → ℝ}
    (h : Generating F U Ω L) (hr : 0 < r) (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ j, small L α r d (e j) (V j))
    (hc : ∀ z ∈ closedBox α r d, Tendsto (fun j => V j z.1 z.2) atTop (𝓝 (W z.1 z.2)) ∧
      Tendsto (fun j => slope (V j) z.1 z.2) atTop (𝓝 (slope W z.1 z.2)))
    (hp : ∀ t : ℝ, |t-α| < d → ∀ y : ℝ, (W y t, W (y+t:ℝ) t) ∈ Ω) :
    ∀ t : ℝ, |t-α| < d → ∀ y : ℝ, euler L (sectionAt W t) t y = 0 := by
  intro t ht y
  have hreg : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp' => (h.periodic p hp').2.2⟩
  have hbox (x : ℝ) : ((x : ℂ), (t : ℂ)) ∈ closedBox α r d := by
    change |(x : ℂ).im| ≤ r ∧ ‖(t : ℂ) - (α : ℂ)‖ ≤ d
    constructor
    · simpa only [Complex.ofReal_im, abs_zero] using hr.le
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact ht.le
  have hval (x : ℝ) :
      Tendsto (fun j => V j x t) atTop (𝓝 (W x t)) :=
    (hc ((x : ℂ), (t : ℂ)) (hbox x)).1
  have hder :
      Tendsto (fun j => slope (V j) y t) atTop (𝓝 (slope W y t)) :=
    (hc ((y : ℂ), (t : ℂ)) (hbox y)).2
  have hback : (W (y-t:ℝ) t, W y t) ∈ Ω := by
    simpa only [sub_add_cancel] using hp t ht (y-t)
  have h₁ := ((edge_reg_first h hreg).1 _ (hp t ht y)).continuousAt.tendsto.comp
    ((hval y).prodMk_nhds (hval (y+t)))
  have h₂ := ((edge_reg_second h hreg).1 _ hback).continuousAt.tendsto.comp
    ((hval (y-t)).prodMk_nhds (hval y))
  rw [Complex.ofReal_add] at h₁
  rw [Complex.ofReal_sub] at h₂
  have hlim :
      Tendsto (fun j => euler L (sectionAt (V j) t) t y) atTop
        (𝓝 (euler L (sectionAt W t) t y)) := by
    exact hder.mul (h₁.add h₂)
  have hshift : |(y : ℂ).im| + |(t : ℂ).im| ≤ r := by
    simpa only [Complex.ofReal_im, abs_zero, add_zero] using hr.le
  have hzero :
      Tendsto (fun j => euler L (sectionAt (V j) t) t y) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) he
    exact hs j ((y : ℂ), (t : ℂ)) (hbox y) hshift
  exact tendsto_nhds_unique hlim hzero

end Joint

end TwistBand
