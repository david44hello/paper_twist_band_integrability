-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control
public import TwistBand.GraphSucc

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff Row WeightedEuler

private lemma flux_deriv_periodic {v : ℝ → ℝ}
    (hv : Lift v) (hd : ContDiff ℝ 1 v) :
    Function.Periodic (deriv v) period := by
  intro y
  have hdv : Differentiable ℝ v := hd.differentiable (by simp)
  have hs : HasDerivAt (fun x : ℝ => x + period) 1 y :=
    (hasDerivAt_id' y).add_const period
  have ht : HasDerivAt (fun x : ℝ => v (x + period))
      (deriv v (y + period) * 1) y :=
    (hdv (y + period)).hasDerivAt.comp y hs
  have he : (fun x : ℝ => v (x + period)) =
      (fun x : ℝ => v x + period) := funext hv
  rw [mul_one, he] at ht
  exact ht.unique ((hdv y).hasDerivAt.add_const period)

private lemma flux_residue_input {e a : ℝ → ℝ}
    (he : admissibleInput e) (ha : admissibleInput a) (α : ℝ) :
    admissibleInput (fun y => e y - nabla α a y) := by
  have hs : Continuous (fun y : ℝ => y - α) :=
    continuous_id.sub continuous_const
  constructor
  · exact he.1.sub (ha.1.sub (ha.1.comp hs))
  · intro y
    change e (y + period) - (a (y + period) - a (y + period - α)) =
      e y - (a y - a (y - α))
    have hshift : y + period - α = y - α + period := by ring
    rw [he.2 y, ha.2 y, hshift, ha.2 (y - α)]

theorem flux_residue_on_axis {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ : ℝ → ℝ} {v : ℝ → ℝ} {α : ℝ}
    (h : Generating F U Ω L) (hg : GeneratesGraph F γ Ω L)
    (hf : ContDiff ℝ 1 (successor F γ)) (hl : Lift (successor F γ))
    (hv : Lift v) (hd : ContDiff ℝ 1 v)
    (hE : admissibleInput (E (r₁ L) (r₂ L) v α)) :
    admissibleInput (flux L (successor F γ) v α) ∧
      admissibleInput (resid L (successor F γ) v α) := by
  have hL : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp => (h.periodic p hp).2.2⟩
  have h12 : edgeReg Ω (edgeD₂ (edgeD₁ L)) :=
    edge_reg_second h (edge_reg_first h hL)
  have hpair : Continuous (fun y : ℝ => (v y, successor F γ (v y))) :=
    hd.continuous.prodMk (hf.continuous.comp hd.continuous)
  have hmem : ∀ y : ℝ, (v y, successor F γ (v y)) ∈ edgeEmbed ⁻¹' Ω :=
    fun y => (hg (v y)).1
  have hmix : Continuous (fun y : ℝ => r₁₂ L (v y, successor F γ (v y))) := by
    exact (edge_real_continuous h12).comp_continuous hpair hmem
  have hmixper : ∀ y : ℝ,
      r₁₂ L (v (y + period), successor F γ (v (y + period))) =
        r₁₂ L (v y, successor F γ (v y)) := by
    intro y
    rw [hv y, hl (v y)]
    exact edge_real_periodic h12 (v y) (successor F γ (v y)) (hg (v y)).1
  have hvel : Continuous (deriv v) := hd.continuous_deriv le_rfl
  have hvelper : Function.Periodic (deriv v) period :=
    flux_deriv_periodic hv hd
  obtain ⟨hδper, _, hδcont, _⟩ :=
    real_euler_periodic (α := α) hv hl hd hf
  have hA : admissibleInput (flux L (successor F γ) v α) := by
    constructor
    · exact (hvel.mul hmix).mul hδcont
    · intro y
      unfold flux A₀
      rw [hvelper y, hmixper y, hδper y]
  exact ⟨hA, flux_residue_input hE hA α⟩

end TwistBand
