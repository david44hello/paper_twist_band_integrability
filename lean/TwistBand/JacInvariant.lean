-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem dx_of_hasFDerivAt {f : Plane → ℝ} {L : Plane →L[ℝ] ℝ}
    {z : Plane} (hf : HasFDerivAt f L z) :
    dx f z = L (1, 0) := by
  rcases z with ⟨x, p⟩
  have hx : HasDerivAt (fun u : ℝ => (u, p)) ((1, 0) : Plane) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x p)
  exact (hf.comp_hasDerivAt x hx).deriv

private theorem dp_of_hasFDerivAt {f : Plane → ℝ} {L : Plane →L[ℝ] ℝ}
    {z : Plane} (hf : HasFDerivAt f L z) :
    dp f z = L (0, 1) := by
  rcases z with ⟨x, p⟩
  have hp : HasDerivAt (fun u : ℝ => (x, u)) ((0, 1) : Plane) p :=
    (hasDerivAt_const p x).prodMk (hasDerivAt_id' p)
  exact (hf.comp_hasDerivAt p hp).deriv

private def jacLin (A : Plane →L[ℝ] Plane) : ℝ :=
  (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2

private theorem jac_of_hasFDerivAt {F : Plane → Plane} {A : Plane →L[ℝ] Plane}
    {z : Plane} (hF : HasFDerivAt F A z) :
    jac F z = jacLin A := by
  have h₁ : HasFDerivAt (Prod.fst ∘ F)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp A) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hF
  have h₂ : HasFDerivAt (Prod.snd ∘ F)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp A) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hF
  rw [jac, dx_of_hasFDerivAt h₁, dp_of_hasFDerivAt h₂,
    dp_of_hasFDerivAt h₁, dx_of_hasFDerivAt h₂] <;> rfl

private theorem jacLin_comp (A B : Plane →L[ℝ] Plane) :
    jacLin (A.comp B) = jacLin A * jacLin B := by
  have hA (v : Plane) :
      A v = v.1 • A (1, 0) + v.2 • A (0, 1) := by
    have hv : v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) = v := by
      apply Prod.ext
      · change v.1 * 1 + v.2 * 0 = v.1
        ring
      · change v.1 * 0 + v.2 * 1 = v.2
        ring
    rw [← map_smul, ← map_smul, ← map_add, hv]
  have h₁ (v : Plane) :
      (A v).1 = v.1 * (A (1, 0)).1 + v.2 * (A (0, 1)).1 :=
    congrArg Prod.fst (hA v)
  have h₂ (v : Plane) :
      (A v).2 = v.1 * (A (1, 0)).2 + v.2 * (A (0, 1)).2 :=
    congrArg Prod.snd (hA v)
  simp only [jacLin, ContinuousLinearMap.comp_apply]
  rw [h₁ (B (1, 0)), h₂ (B (0, 1)), h₁ (B (0, 1)), h₂ (B (1, 0))]
  ring

private theorem jac_comp {F G : Plane → Plane} {z : Plane}
    (hF : DifferentiableAt ℝ F (G z)) (hG : DifferentiableAt ℝ G z) :
    jac (F ∘ G) z = jac F (G z) * jac G z := by
  rw [jac_of_hasFDerivAt (hF.hasFDerivAt.comp z hG.hasFDerivAt),
    jacLin_comp, jac_of_hasFDerivAt hF.hasFDerivAt,
    jac_of_hasFDerivAt hG.hasFDerivAt]

private theorem jac_congr_of_eventuallyEq {F G : Plane → Plane} {z : Plane}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z)
    (heq : F =ᶠ[𝓝 z] G) :
    jac F z = jac G z := by
  rw [jac_of_hasFDerivAt hF.hasFDerivAt,
    jac_of_hasFDerivAt hG.hasFDerivAt, heq.fderiv_eq]

private def parameterShear : Plane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem jac_parameterShear (z : Plane) :
    jac parameterShear z = 1 := by
  have hs : HasFDerivAt parameterShear parameterShear z :=
    parameterShear.hasFDerivAt
  rw [jac_of_hasFDerivAt hs]
  change ((1 : ℝ) + 0) * 1 - (0 + 1) * 0 = 1
  norm_num

theorem jacobian_invariant {F Φ : Plane → Plane} {U : Set Plane} {T : Set ℝ}
    (h : Twist F U) (hT : IsOpen T) (hΦ : AnalyticOnNhd ℝ Φ (cylinder T))
    (hi : MapsTo Φ (cylinder T) U)
    (hd : ∀ t ∈ T, ∀ y, F (Φ (y,t)) = Φ (y+t,t)) :
    ∀ t ∈ T, ∀ y : ℝ, jac Φ (y+t,t) = jac Φ (y,t) := by
  intro t ht y
  let z : Plane := (y, t)
  have hz : z ∈ cylinder T := ht
  have hsz : parameterShear z ∈ cylinder T := ht
  have hop : IsOpen (cylinder T) := hT.preimage continuous_snd
  have heq : F ∘ Φ =ᶠ[𝓝 z] Φ ∘ parameterShear := by
    filter_upwards [hop.mem_nhds hz] with w hw
    exact hd w.2 hw w.1
  have hΦz : DifferentiableAt ℝ Φ z :=
    (hΦ z hz).differentiableAt
  have hΦs : DifferentiableAt ℝ Φ (parameterShear z) :=
    (hΦ (parameterShear z) hsz).differentiableAt
  have hF : DifferentiableAt ℝ F (Φ z) :=
    (h.analytic (Φ z) (hi hz)).differentiableAt
  have hs : DifferentiableAt ℝ parameterShear z :=
    parameterShear.hasFDerivAt.differentiableAt
  have hj : jac (F ∘ Φ) z = jac (Φ ∘ parameterShear) z :=
    jac_congr_of_eventuallyEq (hF.comp z hΦz) (hΦs.comp z hs) heq
  rw [jac_comp hF hΦz, jac_comp hΦs hs, h.area (Φ z) (hi hz),
    jac_parameterShear, one_mul, mul_one] at hj
  exact hj.symm

end TwistBand
