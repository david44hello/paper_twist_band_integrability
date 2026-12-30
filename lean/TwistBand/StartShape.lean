-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Origin
public import TwistBand.FixedWidth

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}
theorem lift_shape (h : Prepared L Ω V A R Z α M B S e)
    (hm : ∀ t : ℂ, ‖t - (α:ℂ)‖ ≤ S^2*e/16 → Moves (step L V A R Z α t) S e B) :
    Joint.Shape α (S/2) (S^2*e/16) (lift V Z α) := by
  let g : ComplexPlane → ℂ := fun z => z.1 + (z.2 - (α : ℂ)) * Z z.1
  have hg : ∀ z ∈ Joint.closedBox α (S/2) (S^2*e/16), g z ∈ strip S := by
    intro z hz
    have hsmall : |(g z).im| ≤ 3*S/4 :=
      (hm z.2 hz.2).g z.1 hz.1
    change |(g z).im| ≤ S
    linarith [h.hs]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have h₁ : AnalyticAt ℂ (fun w : ComplexPlane => w.1) z := by
      change AnalyticAt ℂ (ContinuousLinearMap.fst ℂ ℂ ℂ) z
      apply ContinuousLinearMap.analyticAt
    have h₂ : AnalyticAt ℂ (fun w : ComplexPlane => w.2) z := by
      change AnalyticAt ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ) z
      apply ContinuousLinearMap.analyticAt
    have hc : AnalyticAt ℂ (fun _ : ComplexPlane => (α : ℂ)) z := by
      apply analyticAt_const
    have hZ : AnalyticAt ℂ (Z ∘ (fun w : ComplexPlane => w.1)) z := by
      apply AnalyticAt.comp
      · exact h.an z.1 (mem_univ _)
      · exact h₁
    have ha : AnalyticAt ℂ g z :=
      h₁.add ((h₂.sub hc).mul hZ)
    change AnalyticAt ℂ (V ∘ g) z
    apply AnalyticAt.comp
    · exact h.lift.lift.an (g z) (hg z hz)
    · exact ha
  · intro z _
    unfold lift
    rw [h.per z.1, add_right_comm z.1 (period : ℂ), h.lift.lift.period_eq]
  · intro z hz
    have hv := h.lift.lift.real (g z) (hg z hz)
    simpa only [lift, g, h.real, map_add, map_sub, map_mul,
      Complex.conj_ofReal] using hv

end Origin

end TwistBand
