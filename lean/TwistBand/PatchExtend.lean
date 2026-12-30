-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Patch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
variable {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {ρ δ : ℝ}

theorem periodic_extension (hv : Shape α r d V) (hd : 0 ≤ d) (hr : r' < r) :
    ∃ f : Fn, (∀ z : ℂ, f (z+period) = f z + period) ∧ (∀ z : ℂ, f (star z) = star (f z)) ∧
      EqOn f (sectionAt V α) (strip r) ∧ AnalyticOnNhd ℂ f (strip r') ∧
      EqOn (deriv f) (deriv (sectionAt V α)) (strip r') := by
  let f : Fn := fun z => if |z.im| ≤ r then V z α else z
  have ht : ‖(α : ℂ) - (α : ℂ)‖ ≤ d := by
    simpa only [sub_self, norm_zero] using hd
  have heq : EqOn f (sectionAt V α) (strip r) := by
    intro z hz
    change |z.im| ≤ r at hz
    simp only [f, sectionAt, if_pos hz]
  have hopen : IsOpen (openStrip r) := by
    exact isOpen_lt Complex.continuous_im.abs continuous_const
  have hnear : ∀ z ∈ strip r', f =ᶠ[𝓝 z] sectionAt V α := by
    intro z hz
    change |z.im| ≤ r' at hz
    have hz' : z ∈ openStrip r := lt_of_le_of_lt hz hr
    filter_upwards [hopen.mem_nhds hz'] with y hy
    change |y.im| < r at hy
    exact heq (show y ∈ strip r from hy.le)
  refine ⟨f, ?_, ?_, heq, ?_, ?_⟩
  · intro z
    have him : (z + (period : ℂ)).im = z.im := by simp
    by_cases hz : |z.im| ≤ r
    · simp only [f, him, if_pos hz]
      exact hv.degree (z, (α : ℂ)) ⟨hz, ht⟩
    · simp only [f, him, if_neg hz]
  · intro z
    have him : |(star z).im| = |z.im| := by
      change |(conj z).im| = |z.im|
      rw [Complex.conj_im, abs_neg]
    by_cases hz : |z.im| ≤ r
    · simp only [f, him, if_pos hz]
      have hreal : V (conj z) (conj (α : ℂ)) = conj (V z α) :=
        hv.real (z, (α : ℂ)) ⟨hz, ht⟩
      rw [Complex.conj_ofReal] at hreal
      exact hreal
    · simp only [f, him, if_neg hz]
  · intro z hz
    have hz' : |z.im| ≤ r' := hz
    have ha : AnalyticAt ℂ (Function.uncurry V) (z, (α : ℂ)) :=
      hv.analytic (z, (α : ℂ)) ⟨hz'.trans hr.le, ht⟩
    have hi : AnalyticAt ℂ (fun y : ℂ => (y, (α : ℂ))) z := by
      first
      | exact analyticAt_id.prodMk analyticAt_const
      | exact analyticAt_id.prod analyticAt_const
      | fun_prop
    have hcomp (i : ℂ → ComplexPlane) (hi' : AnalyticAt ℂ i z)
        (ha' : AnalyticAt ℂ (Function.uncurry V) (i z)) :
        AnalyticAt ℂ ((Function.uncurry V) ∘ i) z :=
      ha'.comp hi'
    have hs : AnalyticAt ℂ (sectionAt V α) z :=
      hcomp (fun y : ℂ => (y, (α : ℂ))) hi ha
    exact hs.congr (hnear z hz).symm
  · intro z hz
    exact (hnear z hz).deriv_eq

end Joint

end TwistBand
