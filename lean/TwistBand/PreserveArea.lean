-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Measure
public import TwistBand.Region
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private def planeBasis : Module.Basis (Fin 2) ℝ Plane :=
  Module.Basis.ofEquivFun
    { toFun := fun z => ![z.1, z.2]
      invFun := fun v => (v 0, v 1)
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro v
        funext i
        fin_cases i <;> rfl
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> rfl
      map_smul' := by
        intro c x
        funext i
        fin_cases i <;> rfl }

private theorem planeBasis_zero : planeBasis 0 = (1, 0) := by
  apply Prod.ext
  · change planeBasis.repr (planeBasis 0) 0 = (1 : ℝ)
    simp
  · change planeBasis.repr (planeBasis 0) 1 = (0 : ℝ)
    simp

private theorem planeBasis_one : planeBasis 1 = (0, 1) := by
  apply Prod.ext
  · change planeBasis.repr (planeBasis 1) 0 = (0 : ℝ)
    simp
  · change planeBasis.repr (planeBasis 1) 1 = (1 : ℝ)
    simp

private theorem plane_det (L : Plane →L[ℝ] Plane) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 -
      (L (0, 1)).1 * (L (1, 0)).2 := by
  have hrow₀ (i : Fin 2) :
      LinearMap.toMatrix planeBasis planeBasis L.toLinearMap 0 i =
        (L (planeBasis i)).1 := by
    rw [LinearMap.toMatrix_apply] <;> rfl
  have hrow₁ (i : Fin 2) :
      LinearMap.toMatrix planeBasis planeBasis L.toLinearMap 1 i =
        (L (planeBasis i)).2 := by
    rw [LinearMap.toMatrix_apply] <;> rfl
  calc
    L.det = (LinearMap.toMatrix planeBasis planeBasis L.toLinearMap).det := by
      rw [LinearMap.det_toMatrix] <;> rfl
    _ = _ := by
      simp only [Matrix.det_fin_two, hrow₀, hrow₁, planeBasis_zero,
        planeBasis_one] <;> ring

private theorem fderiv_det_eq_jac {F : Plane → Plane} {z : Plane}
    (hf : DifferentiableAt ℝ F z) :
    (fderiv ℝ F z).det = jac F z := by
  let L := fderiv ℝ F z
  have hx : HasDerivAt (fun x : ℝ => (x, z.2)) ((1, 0) : Plane) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hp : HasDerivAt (fun p : ℝ => (z.1, p)) ((0, 1) : Plane) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  have hFx : HasDerivAt (fun x : ℝ => F (x, z.2)) (L (1, 0)) z.1 :=
    hf.hasFDerivAt.comp_hasDerivAt z.1 hx
  have hFp : HasDerivAt (fun p : ℝ => F (z.1, p)) (L (0, 1)) z.2 :=
    hf.hasFDerivAt.comp_hasDerivAt z.2 hp
  have hdx₁ : dx (Prod.fst ∘ F) z = (L (1, 0)).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.1 hFx).deriv
  have hdx₂ : dx (Prod.snd ∘ F) z = (L (1, 0)).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.1 hFx).deriv
  have hdp₁ : dp (Prod.fst ∘ F) z = (L (0, 1)).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.2 hFp).deriv
  have hdp₂ : dp (Prod.snd ∘ F) z = (L (0, 1)).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.2 hFp).deriv
  rw [jac, hdx₁, hdp₂, hdp₁, hdx₂]
  exact plane_det L

theorem twist_volume {F : Plane → Plane} {U : Set Plane} (h : Twist F U)
    (A : Set Plane) (hA : MeasurableSet A) (hsub : A ⊆ U) :
    volume (F '' A) = volume A := by
  obtain ⟨G, _, hleft⟩ := h.inverse
  have hinj : InjOn F A := hleft.injOn.mono hsub
  have hdiff (z : Plane) (hz : z ∈ A) : DifferentiableAt ℝ F z :=
    (h.analytic z (hsub hz)).differentiableAt
  have hd : ∀ z ∈ A, HasFDerivWithinAt F (fderiv ℝ F z) A z :=
    fun z hz => (hdiff z hz).hasFDerivAt.hasFDerivWithinAt
  have hdet (z : Plane) (hz : z ∈ A) : (fderiv ℝ F z).det = 1 :=
    (fderiv_det_eq_jac (hdiff z hz)).trans (h.area z (hsub hz))
  have hchange :
      (∫⁻ z in A, ENNReal.ofReal |(fderiv ℝ F z).det|) =
        volume (F '' A) := by
    apply MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
    all_goals assumption
  rw [← hchange]
  calc
    (∫⁻ z in A, ENNReal.ofReal |(fderiv ℝ F z).det|) =
        ∫⁻ _ in A, (1 : ENNReal) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hA] with z hz
      change ENNReal.ofReal |(fderiv ℝ F z).det| = 1
      rw [hdet z hz, abs_one, ENNReal.ofReal_one]
    _ = volume A := by simp

end TwistBand
