-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Family
public import TwistBand.MomentumAnalytic
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
theorem smaller_twist {U : Set Plane} {F : Plane → Plane} {γ : ℝ → ℝ}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ) :
    ∃ W ⊆ U, Twist F W ∧ graphIn W γ ∧ IsVerticalTwist F W := by
  obtain ⟨δ, hδ, hvert, hsub⟩ :=
    vertical_twist_near_graph h γ hu hg.1 hg.2.1
  let W : Set Plane := {z : Plane | |z.2 - γ z.1| < δ}
  refine ⟨W, hsub, ?_, ?_, hvert⟩
  · refine
      { domain := ?_
        periodic := ?_
        analytic := fun z hz => h.analytic z (hsub hz)
        inverse := ?_
        equivariant := fun z hz => h.equivariant z (hsub hz)
        area := fun z hz => h.area z (hsub hz)
        exactness := ?_
        positive := fun z hz => h.positive z (hsub hz) }
    · have hc : Continuous (fun z : Plane => |z.2 - γ z.1|) :=
        (continuous_snd.sub (hg.1.comp continuous_fst)).abs
      exact isOpen_lt hc (show Continuous (fun _ : Plane => δ) from continuous_const)
    · intro z
      change |z.2 - γ (z.1 + period)| < δ ↔ |z.2 - γ z.1| < δ
      rw [hg.2.1 z.1]
    · obtain ⟨G, hG, hinv⟩ := h.inverse
      refine ⟨G, ?_, ?_⟩
      · intro y hy
        rcases hy with ⟨z, hz, rfl⟩
        exact hG (F z) ⟨z, hsub hz, rfl⟩
      · intro z hz
        exact @hinv z (hsub hz)
    · obtain ⟨S, hS, hprim⟩ := h.exactness
      exact ⟨S, fun z hz => hS z (hsub hz), fun z hz => hprim z (hsub hz)⟩
  · intro x
    change |γ x - γ x| < δ
    rw [sub_self, abs_zero]
    exact hδ

end TwistBand
