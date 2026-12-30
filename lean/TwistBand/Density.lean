-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.GraphFirst
public import TwistBand.InvariantDensity
public import TwistBand.IncreasingLift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- A transfer function for the logarithmic derivative gives a positive continuous
invariant density on the base. Its primitive straightens the successor. -/
theorem speed_of_transfer {f V B : ℝ → ℝ} {α : ℝ}
    (hv : BaseConjugacy f α V) (hi : Irrational (α / period)) (hf : PositiveSpeed f)
    (hc : Continuous B) (hp : Function.Periodic B period)
    (he : ∀ y, B (y+α) = B y - Real.log (deriv f (V y))) :
    PositiveSpeed V := by
  obtain ⟨e,rfl,_,_,hl⟩ := slope_lift_homeomorph hv.2.1 hv.1
  let ρ := fun x => Real.exp (B (e.symm x))
  have hρ : Continuous ρ := (hc.comp e.symm.continuous).rexp
  have hper : Function.Periodic ρ period := by
    intro x
    dsimp [ρ]
    rw [hl, hp]
  have hinv (x : ℝ) : ρ (f x) * deriv f x = ρ x := by
    obtain ⟨y,rfl⟩ := e.surjective x
    dsimp [ρ]
    rw [hv.2.2.2, e.symm_apply_apply, e.symm_apply_apply, he,
      Real.exp_sub, Real.exp_log (hf.2 _), div_mul_cancel₀ _ (hf.2 _).ne']
  obtain ⟨H,hL,hS,hB,hE⟩ := length_primitive hρ hper (fun _ => Real.exp_pos _) hf.1 hinv
  exact lift_speed hv hi hL hS hB hE

theorem lift_deriv_periodic {f : ℝ → ℝ} (hl : Lift f) :
    Function.Periodic (deriv f) period := by
  intro x
  have h : (fun y => f (y+period)) =ᶠ[𝓝 x] (fun y => f y+period) :=
    Eventually.of_forall hl
  simpa only [deriv_comp_add_const, deriv_add_const] using h.deriv_eq

theorem log_deriv_data {f V : ℝ → ℝ} {α : ℝ} (hf : PositiveSpeed f) (hl : Lift f)
    (hv : BaseConjugacy f α V) :
    let φ := fun y => Real.log (deriv f (V y))
    Continuous φ ∧ Function.Periodic φ period ∧
    ∃ C : ℝ, ∀ (n : ℕ) (x : ℝ), |∑ j ∈ Finset.range n, φ (x+j*α)| ≤ C := by
  obtain ⟨m,M,hm,hM,ho⟩ := iterated_bounds hv
  obtain ⟨e,he,_,_,_⟩ := slope_lift_homeomorph hv.2.1 hv.1
  have hc : Continuous V := he ▸ e.continuous
  refine ⟨((contDiff_one_iff_deriv.mp hf.1).2.comp hc).log (fun x => (hf.2 (V x)).ne'),
    ?_,bounded_log_sums hv hf.1 hf.2 hm hM ho⟩
  intro x
  dsimp
  rw [hv.1, lift_deriv_periodic hl (V x)] <;> rfl

end TwistBand
