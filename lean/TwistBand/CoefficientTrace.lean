-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Row Cutoff
open scoped ComplexConjugate

private lemma coeff_deriv_im {f : ℂ → ℂ} {x : ℝ}
    (hd : DifferentiableAt ℂ f (x : ℂ))
    (hr : ∀ᶠ t : ℝ in 𝓝 x, (f t).im = 0) :
    (deriv f (x : ℂ)).im = 0 := by
  have hder : HasDerivAt (fun t : ℝ => (f t * Complex.I).re)
      (deriv f (x : ℂ) * Complex.I).re x :=
    (hd.hasDerivAt.mul_const Complex.I).real_of_complex
  have hz : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x]
      (fun t : ℝ => (f t * Complex.I).re) := by
    filter_upwards [hr] with t ht
    simp [Complex.mul_re, ht]
  have he := (hder.congr_of_eventuallyEq hz).unique (hasDerivAt_const x (0 : ℝ))
  simpa [Complex.mul_re] using he

private lemma coeff_first_im {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (h : Generating F U Ω L) (x y : ℝ)
    (hp : ((x : ℂ), (y : ℂ)) ∈ Ω) :
    (L₁ L x y).im = 0 := by
  refine coeff_deriv_im (f := fun z : ℂ => L (z, (y : ℂ))) (x := x) ?_ ?_
  · have hpair : DifferentiableAt ℂ
        (fun z : ℂ => (z, (y : ℂ))) (x : ℂ) := by
      fun_prop
    exact (h.holomorphic _ hp).differentiableAt.comp (x : ℂ) hpair
  · have hc : ContinuousAt (fun t : ℝ => ((t : ℂ), (y : ℂ))) x := by
      fun_prop
    have hnear : ∀ᶠ t : ℝ in 𝓝 x, ((t : ℂ), (y : ℂ)) ∈ Ω :=
      hc (h.op.mem_nhds hp)
    filter_upwards [hnear] with t ht
    have he : (L ((t : ℂ), (y : ℂ))).im = -(L ((t : ℂ), (y : ℂ))).im := by
      simpa only [Complex.conj_ofReal, Complex.conj_im] using
        congrArg Complex.im (h.symmetric ((t : ℂ), (y : ℂ)) ht).2
    change (L ((t : ℂ), (y : ℂ))).im = 0
    linarith

private lemma coeff_mixed_real {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (h : Generating F U Ω L) (h₁ : edgeReg Ω (edgeD₁ L))
    (x y : ℝ) (hp : ((x : ℂ), (y : ℂ)) ∈ Ω) :
    L₁₂ L x y = Complex.ofReal (r₁₂ L (x, y)) := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    refine coeff_deriv_im (f := L₁ L (x : ℂ)) (x := y) ?_ ?_
    · have hpair : DifferentiableAt ℂ
          (fun z : ℂ => ((x : ℂ), z)) (y : ℂ) := by
        fun_prop
      exact (h₁.1 _ hp).differentiableAt.comp (y : ℂ) hpair
    · have hc : ContinuousAt (fun t : ℝ => ((x : ℂ), (t : ℂ))) y := by
        fun_prop
      have hnear : ∀ᶠ t : ℝ in 𝓝 y, ((x : ℂ), (t : ℂ)) ∈ Ω :=
        hc (h.op.mem_nhds hp)
      filter_upwards [hnear] with t ht
      exact coeff_first_im h x t ht

private lemma coeff_speed_periodic {u : ℝ → ℝ}
    (hl : Lift u) (hu : PositiveSpeed u) :
    Function.Periodic (deriv u) period := by
  intro x
  have hd : Differentiable ℝ u := hu.1.differentiable (by simp)
  have hlin : HasDerivAt (fun y : ℝ => y + period) 1 x :=
    (hasDerivAt_id x).add_const period
  have hh : HasDerivAt (fun y => u (y + period)) (deriv u (x + period)) x := by
    simpa only [Function.comp_def, mul_one, one_mul] using
      (hd (x + period)).hasDerivAt.comp x hlin
  have he : (fun y => u (y + period)) = (fun y => u y + period) :=
    funext hl
  rw [he] at hh
  exact hh.unique ((hd x).hasDerivAt.add_const period)

private lemma coeff_periodic_bound {f : ℝ → ℝ}
    (hc : Continuous f) (hp : Function.Periodic f period) :
    ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  obtain ⟨z, _, hz⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) period)).exists_isMaxOn
      ⟨0, le_rfl, period_pos.le⟩ hc.abs.continuousOn
  refine ⟨|f z|, fun x => ?_⟩
  let n : ℤ := ⌊x / period⌋
  have hn : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ period_pos).mp (Int.floor_le (x / period))
  have hn' : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ period_pos).mp (Int.lt_floor_add_one (x / period))
  rw [add_mul, one_mul] at hn'
  have ht : x - n • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    exact ⟨sub_nonneg.mpr hn, by linarith⟩
  have he := (hp.zsmul n) (x - n • period)
  rw [sub_add_cancel] at he
  rw [he]
  exact hz ht

theorem coeff_trace_laws {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ u : ℝ → ℝ} {α : ℝ} (h : Generating F U Ω L)
    (hg : GeneratesGraph F γ Ω L) (hv : BaseConjugacy (successor F γ) α u)
    (hu : PositiveSpeed u) :
    let A := fun y => r₁₂ L (u y,u (y+α))
    let a := fun y => deriv u y * deriv u (y+α) * A y
    Continuous a ∧ Function.Periodic a period ∧ (∀ y, 0 < a y) ∧
      (∀ y, L₁₂ L (u y) (u (y+α)) = Complex.ofReal (A y)) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ x, |deriv u x| ≤ M ∧ |A x| ≤ M := by
  intro A a
  have hL : edgeReg Ω L :=
    ⟨h.holomorphic, fun z hz => (h.periodic z hz).2.2⟩
  have h₁ : edgeReg Ω (edgeD₁ L) := edge_reg_first h hL
  have h₁₂ : edgeReg Ω (edgeD₂ (edgeD₁ L)) := edge_reg_second h h₁
  have hp (y : ℝ) : ((u y : ℂ), (u (y + α) : ℂ)) ∈ Ω := by
    rw [← hv.2.2.2 y]
    exact (hg (u y)).1
  have huc : Continuous u := hu.1.continuous
  have hdc : Continuous (deriv u) := hu.1.continuous_deriv le_rfl
  have hdp : Function.Periodic (deriv u) period :=
    coeff_speed_periodic hv.1 hu
  have hshift : Continuous (fun y : ℝ => y + α) := by
    fun_prop
  have hpath : Continuous (fun y : ℝ => (u y, u (y + α))) := by
    fun_prop
  have hAc : Continuous A := by
    change Continuous (edgeReal (edgeD₂ (edgeD₁ L)) ∘
      (fun y : ℝ => (u y, u (y + α))))
    apply continuousOn_univ.mp
    refine (edge_real_continuous h₁₂).comp hpath.continuousOn ?_
    intro y _
    exact hp y
  have hAp : Function.Periodic A period := by
    intro y
    change r₁₂ L (u (y + period), u (y + period + α)) =
      r₁₂ L (u y, u (y + α))
    rw [add_right_comm y period α, hv.1 y, hv.1 (y + α)]
    exact edge_real_periodic h₁₂ (u y) (u (y + α)) (hp y)
  have hac : Continuous a :=
    (hdc.mul (hdc.comp hshift)).mul hAc
  have hap : Function.Periodic a period := by
    intro y
    change deriv u (y + period) * deriv u (y + period + α) * A (y + period) =
      deriv u y * deriv u (y + α) * A y
    rw [add_right_comm y period α, hdp y, hdp (y + α), hAp y]
  refine ⟨hac, hap, ?_, ?_, ?_⟩
  · intro y
    exact mul_pos (mul_pos (hu.2 y) (hu.2 (y + α)))
      (h.real (u y) (u (y + α)) (hp y)).1
  · intro y
    exact coeff_mixed_real h h₁ (u y) (u (y + α)) (hp y)
  · obtain ⟨D, hD⟩ := coeff_periodic_bound hdc hdp
    obtain ⟨B, hB⟩ := coeff_periodic_bound hAc hAp
    refine ⟨max 1 (max D B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro x
    exact ⟨(hD x).trans ((le_max_left D B).trans (le_max_right _ _)),
      (hB x).trans ((le_max_right D B).trans (le_max_right _ _))⟩

end TwistBand
