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
theorem patch_restrict (h : Patch L Ω γ K V α r d a M) (hr : r' ≤ r)
    (hd : τ+|β-α| ≤ d) (hb : b ≤ a) :
    Patch L Ω γ K V β r' τ b M := by
  have hβα : ‖(β : ℂ) - (α : ℂ)‖ = |β - α| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsub : closedBox β r' τ ⊆ closedBox α r d := by
    intro z hz
    refine ⟨le_trans hz.1 hr, ?_⟩
    calc
      ‖z.2 - (α : ℂ)‖ ≤
          ‖z.2 - (β : ℂ)‖ + ‖(β : ℂ) - (α : ℂ)‖ := by
        simpa only [dist_eq_norm_sub] using
          dist_triangle z.2 (β : ℂ) (α : ℂ)
      _ ≤ τ + |β - α| := add_le_add hz.2 hβα.le
      _ ≤ d := hd
  refine ⟨h.size, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact h.lift.analytic z (hsub hz)
  · intro z hz
    exact h.lift.degree z (hsub hz)
  · intro z hz
    exact h.lift.real z (hsub hz)
  · intro z hz
    exact h.speed z (hsub hz)
  · intro z hz x hx hdist
    have hx' : x ∈ strip r := by
      change |x.im| ≤ r
      exact le_trans hx hr
    have hdist' : ‖x - (z.1 + z.2)‖ ≤ 2 * a :=
      le_trans hdist (mul_le_mul_of_nonneg_left hb (by norm_num))
    exact h.edge z (hsub hz) x hx' hdist'

end Joint

end TwistBand
