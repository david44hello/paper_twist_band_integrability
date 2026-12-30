-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Family
public import TwistBand.MomentumAnalytic
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem twist_projection_injective {U : Set Plane} {F : Plane → Plane}
    (ht : IsVerticalTwist F U) :
    InjOn (fun p : Plane => (p.1, (F p).1)) U := by
  rintro ⟨x, p⟩ hp ⟨y, q⟩ hq he
  change (x, (F (x, p)).1) = (y, (F (y, q)).1) at he
  obtain ⟨rfl, heq⟩ := Prod.mk.inj he
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact ((ht _ _ _ hp hq hlt).ne heq).elim
  · rfl
  · exact ((ht _ _ _ hq hp hgt).ne heq.symm).elim

private theorem twist_projection_derivative {U : Set Plane} {F : Plane → Plane}
    (h : Twist F U) (z : Plane) (hz : z ∈ U) :
    ∃ e : Plane ≃L[ℝ] Plane,
      HasFDerivAt (fun p : Plane => (p.1, (F p).1))
        (e : Plane →L[ℝ] Plane) z := by
  let f : Plane → ℝ := Prod.fst ∘ F
  let D : Plane →L[ℝ] ℝ := fderiv ℝ f z
  have hf : DifferentiableAt ℝ f z :=
    (h.analytic z hz).differentiableAt.fst
  have hD : HasFDerivAt f D z := hf.hasFDerivAt
  have hpos : 0 < D (0, 1) := by
    have hc : HasDerivAt (fun p : ℝ => (z.1, p)) ((0, 1) : Plane) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
    have hcomp := hD.comp_hasDerivAt z.2 hc
    have hd : HasDerivAt (fun p : ℝ => f (z.1, p)) (D (0, 1)) z.2 :=
      hcomp
    rw [← hd.deriv]
    exact h.positive z hz
  let A : Plane →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  have hA : HasFDerivAt (fun p : Plane => (p.1, (F p).1)) A z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hD
  have hi : Function.Injective A.toLinearMap := by
    intro u v huv
    change (u.1, D u) = (v.1, D v) at huv
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj huv
    refine Prod.ext h₁ ?_
    have hzero : D (u - v) = 0 := by
      rw [map_sub, h₂, sub_self]
    have hsub : u - v = (u.2 - v.2) • ((0, 1) : Plane) := by
      apply Prod.ext
      · change u.1 - v.1 = (u.2 - v.2) * 0
        rw [h₁, sub_self, mul_zero]
      · change u.2 - v.2 = (u.2 - v.2) * 1
        rw [mul_one]
    rw [hsub, map_smul, smul_eq_mul] at hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hpos.ne')
  have hb : Function.Bijective A.toLinearMap :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv
  exact ⟨e, hA⟩

private theorem twist_projection_local_inverse {U : Set Plane}
    {H G : Plane → Plane} {z : Plane} {e : Plane ≃L[ℝ] Plane}
    (hu : U ∈ 𝓝 z) (hl : LeftInvOn G H U)
    (hc : ContDiffAt ℝ ⊤ H z)
    (hd : HasFDerivAt H (e : Plane →L[ℝ] Plane) z) :
    H '' U ∈ 𝓝 (H z) ∧ AnalyticAt ℝ G (H z) := by
  have hn := ENat.one_le_iff_ne_zero_withTop.mp le_top
  have hs : HasStrictFDerivAt H (e : Plane →L[ℝ] Plane) z :=
    hc.hasStrictFDerivAt' hd hn
  let φ := hs.toOpenPartialHomeomorph H
  have hzφ : z ∈ φ.source := hs.mem_toOpenPartialHomeomorph_source
  have hm : Filter.map H (𝓝 z) = 𝓝 (H z) := by
    first
    | exact hs.map_nhds_eq_of_equiv
    | exact φ.map_nhds_eq hzφ
  constructor
  · rw [← hm]
    change H ⁻¹' (H '' U) ∈ 𝓝 z
    exact mem_of_superset hu (fun x hx => ⟨x, hx, rfl⟩)
  · have hi : ContDiffAt ℝ ⊤ φ.symm (H z) :=
      hc.to_localInverse hd hn
    have heq : G =ᶠ[𝓝 (H z)] φ.symm := by
      rw [← hm]
      change ∀ᶠ x in 𝓝 z, G (H x) = φ.symm (H x)
      filter_upwards [hu, φ.open_source.mem_nhds hzφ] with x hx hxφ
      exact (hl hx).trans (φ.left_inv hxφ).symm
    have hg : ContDiffAt ℝ ⊤ G (H z) :=
      hi.congr_of_eventuallyEq heq
    exact hg.analyticAt

theorem analytic_twist_projection {U : Set Plane} {F : Plane → Plane} (h : Twist F U)
    (ht : IsVerticalTwist F U) :
    let H : Plane → Plane := fun p => (p.1, (F p).1)
    IsOpen (H '' U) ∧ InjOn H U ∧
      ∃ G : Plane → Plane, AnalyticOnNhd ℝ G (H '' U) ∧ LeftInvOn G H U ∧ RightInvOn G H (H '' U) := by
  intro H
  have hinj : InjOn H U := twist_projection_injective ht
  let G : Plane → Plane := Function.invFunOn H U
  have hleft : LeftInvOn G H U := hinj.leftInvOn_invFunOn
  have hright : RightInvOn G H (H '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    exact congrArg H (hleft hz)
  have hlocal : ∀ z ∈ U, H '' U ∈ 𝓝 (H z) ∧ AnalyticAt ℝ G (H z) := by
    intro z hz
    obtain ⟨e, hd⟩ := twist_projection_derivative h z hz
    have hc : ContDiffAt ℝ ⊤ H z := by
      have hF : ContDiffAt ℝ ⊤ F z := by
        apply (h.analytic z hz).contDiffAt
      change ContDiffAt ℝ ⊤ (fun p : Plane => (p.1, (F p).1)) z
      fun_prop
    exact twist_projection_local_inverse (h.domain.mem_nhds hz) hleft hc hd
  refine ⟨?_, hinj, G, ?_, hleft, hright⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact (hlocal z hz).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hlocal z hz).2

end TwistBand
