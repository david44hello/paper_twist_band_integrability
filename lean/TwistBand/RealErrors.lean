-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.EdgeBounds
public import TwistBand.LiftEdges
public import TwistBand.EnergyDecay
public import TwistBand.RemainderIntegral
public import TwistBand.Converse

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Row WeightedEuler

private theorem sq_pos (u : ℝ → ℝ) : 0 ≤ Row.sq u :=
  intervalIntegral.integral_nonneg period_pos.le (fun _ _ => sq_nonneg _)

private theorem mass_pos (u : ℝ → ℝ) : 0 ≤ mass u :=
  intervalIntegral.integral_nonneg period_pos.le (fun _ _ => abs_nonneg _)

/-- Exact cancellation of the momenta leaves a quadratic error and a mixed
product. Only the derivative of the successor error needs a big-O bound. -/
theorem real_axis_decay {L : ComplexPlane → ℂ} {γ f : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    {α B : ℝ} (hb : 1 ≤ B) (hγ : ContDiff ℝ 1 γ) (hf : ContDiff ℝ 1 f)
    (hfl : Lift f) (hl : EdgeLaw L γ f)
    (hh : ∀ z t : ℝ, |deriv γ t - deriv γ z| ≤ B * |t-z| ^ (1/2 : ℝ))
    (hdata : ∀ᶠ s in 𝓝[>] (0:ℝ), Lift (V s) ∧ ContDiff ℝ 1 (V s) ∧
      EdgeBounds L γ f (V s) α B ∧ Continuous (flux L f (V s) α) ∧
      Continuous (resid L f (V s) α))
    (hδ : Tendsto (fun s => Row.sq (δ f (V s) α) / s^4) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ s in 𝓝[>] (0:ℝ), Row.sq (deriv (δ f (V s) α)) ≤ B*s^2) :
    smallRealPair L f V α := by
  have hB := zero_lt_one.trans_le hb
  have bound := pow_le_pow_right₀ hb (show (2:ℕ) ≤ 4 by decide)
  have bound' : B ≤ B^4 := by simpa using pow_le_pow_right₀ hb (show (1:ℕ) ≤ 4 by decide)
  have hbounds := hdata.mono fun s hs => by
    obtain ⟨hvl,hv,hedge,hA,hR⟩ := hs
    obtain ⟨hp,hp',hc,hc'⟩ := real_euler_periodic hvl hfl hv hf
    obtain ⟨h₁,h₂⟩ := error_coefficients hl hedge hb (hγ.differentiable one_ne_zero)
      (hf.differentiable one_ne_zero) (hv.differentiable one_ne_zero) hh
    have h₃ := tame_integral hc hc' hR (α := α) hp hp' (by exact pow_pos hB 2) h₂
    have h₄ : Row.sq (flux L f (V s) α) ≤ B^4 * Row.sq (δ f (V s) α) := by
      unfold Row.sq
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on period_pos.le
        ((hA.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul (hc.pow 2)).intervalIntegrable _ _) (fun y _ => h₁ y)
    exact And.intro h₄ h₃
  unfold smallRealPair
  apply tame_decay (C := B^4) (D := fun s => Row.sq (deriv (δ f (V s) α)))
    (pow_pos hB 4) _ hδ _ (hbounds.mono fun _ h => h.1)
  · filter_upwards [hbounds] with s hs
    intro t ht
    refine (hs.2 t ht).trans (mul_le_mul_of_nonneg_right bound ?_)
    have h1 := sq_pos (δ f (V s) α)
    have h2 := sq_pos (deriv (δ f (V s) α))
    have h3 := period_pos
    unfold Row.sq at h1 h2
    positivity
  · exact Eventually.of_forall fun _ => ⟨sq_pos _,sq_pos _,sq_pos _,mass_pos _⟩
  · exact hd.mono fun _ he => he.trans (mul_le_mul_of_nonneg_right bound' (sq_nonneg _))

end TwistBand
