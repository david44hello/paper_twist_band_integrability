-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Family
public import TwistBand.MomentumAnalytic
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma plane_partials {f : Plane → ℝ} {z : Plane}
    {L : Plane →L[ℝ] ℝ} (hf : HasFDerivAt f L z) :
    dx f z = L (1, 0) ∧ dp f z = L (0, 1) := by
  rcases z with ⟨x, y⟩
  have hx : HasDerivAt (fun t : ℝ => (t, y)) ((1, 0) : Plane) x := by
    exact (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  have hy : HasDerivAt (fun t : ℝ => (x, t)) ((0, 1) : Plane) y := by
    exact (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact ⟨(hf.comp_hasDerivAt x hx).deriv,
    (hf.comp_hasDerivAt y hy).deriv⟩

private lemma jac_eq_fderiv {Φ : Plane → Plane} {z : Plane}
    (hd : DifferentiableAt ℝ Φ z) :
    jac Φ z =
      (fderiv ℝ Φ z (1, 0)).1 * (fderiv ℝ Φ z (0, 1)).2 -
      (fderiv ℝ Φ z (0, 1)).1 * (fderiv ℝ Φ z (1, 0)).2 := by
  have h₁ := plane_partials (f := Prod.fst ∘ Φ) hd.hasFDerivAt.fst
  have h₂ := plane_partials (f := Prod.snd ∘ Φ) hd.hasFDerivAt.snd
  unfold jac
  rw [h₁.1, h₂.2, h₁.2, h₂.1]
  rfl

private lemma plane_linear_injective (A : Plane →L[ℝ] Plane)
    (hdet : (A (1, 0)).1 * (A (0, 1)).2 -
      (A (0, 1)).1 * (A (1, 0)).2 ≠ 0) :
    Function.Injective A := by
  have hker : ∀ v : Plane, A v = 0 → v = 0 := by
    rintro ⟨x, y⟩ hxy
    have hdecomp : (x, y) =
        x • ((1, 0) : Plane) + y • ((0, 1) : Plane) := by
      apply Prod.ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul] at hxy
    have h₁ : x * (A (1, 0)).1 + y * (A (0, 1)).1 = 0 := by
      exact congrArg Prod.fst hxy
    have h₂ : x * (A (1, 0)).2 + y * (A (0, 1)).2 = 0 := by
      exact congrArg Prod.snd hxy
    apply Prod.ext
    · change x = 0
      apply mul_left_cancel₀ hdet
      linear_combination (A (0, 1)).2 * h₁ - (A (0, 1)).1 * h₂
    · change y = 0
      apply mul_left_cancel₀ hdet
      linear_combination (A (1, 0)).1 * h₂ - (A (1, 0)).2 * h₁
  intro u v huv
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, huv, sub_self]

private lemma plane_fderiv_equiv {Φ : Plane → Plane} {z : Plane}
    (ha : AnalyticAt ℝ Φ z) (hp : 0 < jac Φ z) :
    ∃ A : Plane ≃L[ℝ] Plane, HasStrictFDerivAt Φ (A : Plane →L[ℝ] Plane) z := by
  have hd := ha.differentiableAt
  rw [jac_eq_fderiv hd] at hp
  let L := fderiv ℝ Φ z
  have hinj : Function.Injective L := plane_linear_injective L (ne_of_gt hp)
  have hiff : Function.Injective L.toLinearMap ↔ Function.Surjective L.toLinearMap :=
    LinearMap.injective_iff_surjective
  have hsurj : Function.Surjective L := hiff.mp hinj
  let A : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨A, ?_⟩
  change HasStrictFDerivAt Φ (fderiv ℝ Φ z) z
  first
  | exact ha.hasStrictFDerivAt
  | have hc : ContDiffAt ℝ 1 Φ z := ha.contDiffAt
    exact hc.hasStrictFDerivAt le_rfl

private lemma plane_analytic_symm (e : OpenPartialHomeomorph Plane Plane)
    {z : Plane} (hz : z ∈ e.source) (ha : AnalyticAt ℝ e z)
    (A : Plane ≃L[ℝ] Plane)
    (hd : HasFDerivAt e (A : Plane →L[ℝ] Plane) z) :
    AnalyticAt ℝ e.symm (e z) := by
  have hy : e z ∈ e.target := e.map_source hz
  have ha' : AnalyticAt ℝ e (e.symm (e z)) := by
    rw [e.left_inv hz]
    exact ha
  have hd' : HasFDerivAt e (A : Plane →L[ℝ] Plane) (e.symm (e z)) := by
    rw [e.left_inv hz]
    exact hd
  have heq : fderiv ℝ e (e.symm (e z)) = (A : Plane →L[ℝ] Plane) :=
    hd'.fderiv
  first
  | exact e.analyticAt_symm' hz ha hd.fderiv
  | exact e.analyticAt_symm' hz hd.fderiv ha
  | exact e.analyticAt_symm hy ha' heq
  | exact e.analyticAt_symm hy heq ha'
  | apply e.analyticAt_symm (h' := heq) <;> assumption
  | apply e.analyticAt_symm <;> assumption

private lemma plane_analytic_left_inverse
    (e : OpenPartialHomeomorph Plane Plane) {s : Set Plane}
    {g : Plane → Plane} {z : Plane} (hz : z ∈ e.source)
    (hs : s ∈ 𝓝 z) (hg : LeftInvOn g e s)
    (ha : AnalyticAt ℝ e.symm (e z)) :
    AnalyticAt ℝ g (e z) := by
  have hy : e z ∈ e.target := e.map_source hz
  have hs' : s ∈ 𝓝 (e.symm (e z)) := by
    rw [e.left_inv hz]
    exact hs
  have hnear : ∀ᶠ y in 𝓝 (e z), e.symm y ∈ s :=
    (e.symm.continuousAt hy) hs'
  apply ha.congr
  filter_upwards [hnear, e.open_target.mem_nhds hy] with y hys hyt
  calc
    e.symm y = g (e (e.symm y)) := (hg hys).symm
    _ = g y := congrArg g (e.right_inv hyt)

private lemma plane_analytic_inverse_at {Φ Ψ : Plane → Plane}
    {s : Set Plane} {z : Plane} (hs : s ∈ 𝓝 z)
    (ha : AnalyticAt ℝ Φ z) (hp : 0 < jac Φ z)
    (hl : LeftInvOn Ψ Φ s) :
    AnalyticAt ℝ Ψ (Φ z) := by
  obtain ⟨A, hd⟩ := plane_fderiv_equiv ha hp
  let e : OpenPartialHomeomorph Plane Plane := hd.toOpenPartialHomeomorph Φ
  have hz : z ∈ e.source := by
    exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hd
  have hinv : AnalyticAt ℝ e.symm (e z) :=
    plane_analytic_symm e hz ha A hd.hasFDerivAt
  exact plane_analytic_left_inverse e hz hs hl hinv

theorem analytic_inverse_positive {T : Set ℝ} {Φ : Plane → Plane}
    (ho : IsOpen T) (ha : AnalyticOnNhd ℝ Φ (cylinder T)) (hp : ∀ z ∈ cylinder T, 0 < jac Φ z)
    (hi : InjOn Φ (cylinder T)) :
    ∃ Ψ : Plane → Plane, AnalyticOnNhd ℝ Ψ (Φ '' cylinder T) ∧ LeftInvOn Ψ Φ (cylinder T) := by
  classical
  let Ψ := Function.invFunOn Φ (cylinder T)
  have hl : LeftInvOn Ψ Φ (cylinder T) := hi.leftInvOn_invFunOn
  have hopen : IsOpen (cylinder T) :=
    ho.preimage (continuous_snd : Continuous (Prod.snd : Plane → ℝ))
  refine ⟨Ψ, ?_, hl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact plane_analytic_inverse_at (hopen.mem_nhds hz) (ha z hz) (hp z hz) hl

end TwistBand
