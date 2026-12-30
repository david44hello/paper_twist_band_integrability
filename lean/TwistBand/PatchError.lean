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
theorem errors_restrict (h : Errors L α r d s e V A R) (hr : r' ≤ r)
    (hd : τ+|β-α| ≤ d) :
    Errors L β r' τ s e V A R := by
  have hparam : ∀ t : ℂ, ‖t - (β : ℂ)‖ ≤ τ → ‖t - (α : ℂ)‖ ≤ d := by
    intro t ht
    calc
      ‖t - (α : ℂ)‖ ≤ ‖t - (β : ℂ)‖ + ‖(β : ℂ) - (α : ℂ)‖ := by
        simpa only [dist_eq_norm_sub] using dist_triangle t (β : ℂ) (α : ℂ)
      _ ≤ τ + |β - α| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add ht le_rfl
      _ ≤ d := hd
  have hbox : closedBox β r' τ ⊆ closedBox α r d := by
    intro z hz
    exact ⟨le_trans hz.1 hr, hparam z.2 hz.2⟩
  have hfield : ∀ {B : Trial}, Field α r d B → Field β r' τ B := by
    intro B hb
    exact {
      analytic := fun z hz => hb.analytic z (hbox hz)
      per := fun t ht => hb.per t (hparam t ht)
      real := fun z hz => hb.real z (hbox hz)
    }
  exact {
    lift := {
      analytic := fun z hz => h.lift.analytic z (hbox hz)
      degree := fun z hz => h.lift.degree z (hbox hz)
      real := fun z hz => h.lift.real z (hbox hz)
    }
    flux := hfield h.flux
    residue := hfield h.residue
    eqn := fun z hz hm => h.eqn z (hbox hz) (le_trans hm hr)
    zero := fun t ht => h.zero t (hparam t ht)
    sizeA := fun t ht v hv => h.sizeA t (hparam t ht) v (le_trans hv hr)
    sizeR := fun t ht v hv => h.sizeR t (hparam t ht) v (le_trans hv hr)
  }

end Joint

end TwistBand
