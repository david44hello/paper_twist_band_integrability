-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma holder_period_pos : 0 < period := by
  unfold period
  positivity

private lemma holder_integral_sub {g : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval g 0 period)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ period) :
    (∫ u in Ioc x y, deriv g u) = g y - g x := by
  have hs : uIcc x y ⊆ uIcc 0 period := by
    rw [uIcc_of_le hxy, uIcc_of_le holder_period_pos.le]
    exact Icc_subset_Icc hx hy
  have hac' : AbsolutelyContinuousOnInterval g x y := by
    first
    | exact hac.mono hs
    | exact hac.mono hx hxy hy
    | exact hac.mono hx hy
    | exact hac.mono (hs left_mem_uIcc) (hs right_mem_uIcc)
  rw [← intervalIntegral.integral_of_le hxy]
  exact hac'.integral_deriv_eq_sub

private lemma holder_square_integrable {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc 0 period))) :
    IntegrableOn (fun u => f u ^ 2) (Icc 0 period) := by
  exact hf.integrable_sq

private lemma holder_local {g : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval g 0 period)
    (hL : MemLp (deriv g) 2 (volume.restrict (Icc 0 period))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ period →
      |g y - g x| ≤ C * Real.sqrt (y - x) := by
  let E : ℝ := ∫ u in Icc 0 period, deriv g u ^ 2
  have hE : 0 ≤ E := by
    exact integral_nonneg fun u => sq_nonneg (deriv g u)
  have hsq : IntegrableOn (fun u => deriv g u ^ 2) (Icc 0 period) :=
    holder_square_integrable hL
  have hdi : IntegrableOn (deriv g) (Icc 0 period) :=
    hL.integrable (by norm_num)
  refine ⟨(E + 1) / 2, by positivity, ?_⟩
  intro x y hx hxy hy
  rcases hxy.eq_or_lt with heq | hlt
  · subst y
    simp
  have hs : Ioc x y ⊆ Icc 0 period := by
    intro u hu
    exact ⟨hx.trans hu.1.le, hu.2.trans hy⟩
  have hd : MeasureTheory.Integrable (deriv g) (volume.restrict (Ioc x y)) :=
    hdi.mono_set hs
  have hd2 : MeasureTheory.Integrable (fun u => deriv g u ^ 2)
      (volume.restrict (Ioc x y)) :=
    hsq.mono_set hs
  have hone : MeasureTheory.Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Ioc x y)) := by
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 period) :=
      integrable_const _
    exact hc.mono_set hs
  have hsmall : (∫ u in Ioc x y, deriv g u ^ 2) ≤ E := by
    apply setIntegral_mono_set hsq
    · exact Filter.Eventually.of_forall fun u => sq_nonneg (deriv g u)
    · exact Filter.Eventually.of_forall fun u hu => hs hu
  have hlen : (∫ _ in Ioc x y, (1 : ℝ)) = y - x := by
    rw [← intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hdiff : |g y - g x| ≤ ∫ u in Ioc x y, |deriv g u| := by
    rw [← holder_integral_sub hac hx hlt.le hy]
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm
        (μ := volume.restrict (Ioc x y)) (deriv g))
  let r := Real.sqrt (y - x)
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr hlt)
  have hr2 : r ^ 2 = y - x := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
  have hineq :
      (∫ u in Ioc x y, 2 * r * |deriv g u|) ≤
        ∫ u in Ioc x y, r ^ 2 * deriv g u ^ 2 + 1 := by
    apply integral_mono (hd.abs.const_mul (2 * r))
      ((hd2.const_mul (r ^ 2)).add hone)
    intro u
    change 2 * r * |deriv g u| ≤ r ^ 2 * deriv g u ^ 2 + 1
    rw [← sq_abs (deriv g u)]
    nlinarith [sq_nonneg (r * |deriv g u| - 1)]
  rw [integral_const_mul, integral_add (hd2.const_mul (r ^ 2)) hone,
    integral_const_mul, hlen] at hineq
  change |g y - g x| ≤ (E + 1) / 2 * r
  apply le_of_mul_le_mul_left _ (show 0 < 2 * r by positivity)
  calc
    2 * r * |g y - g x| ≤ 2 * r * (∫ u in Ioc x y, |deriv g u|) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ r ^ 2 * (∫ u in Ioc x y, deriv g u ^ 2) + (y - x) := hineq
    _ ≤ r ^ 2 * E + (y - x) :=
      add_le_add (mul_le_mul_of_nonneg_left hsmall (sq_nonneg r)) le_rfl
    _ = 2 * r * ((E + 1) / 2 * r) := by
      rw [← hr2]
      ring

private lemma holder_deriv_periodic {γ : ℝ → ℝ}
    (hg : W22 γ) (hp : Function.Periodic γ period) :
    Function.Periodic (deriv γ) period := by
  have hd : Differentiable ℝ γ := hg.1.differentiable (by norm_num)
  intro x
  have hshift : HasDerivAt (fun u : ℝ => u + period) 1 x :=
    (hasDerivAt_id' x).add_const period
  have heq : γ ∘ (fun u : ℝ => u + period) = γ :=
    funext fun u => hp u
  have hcomp : HasDerivAt (γ ∘ (fun u : ℝ => u + period))
      (deriv γ (x + period) * 1) x :=
    (hd (x + period)).hasDerivAt.comp x hshift
  rw [heq, mul_one] at hcomp
  exact hcomp.deriv.symm

private lemma holder_reduce {g : ℝ → ℝ}
    (hp : Function.Periodic g period) (x : ℝ) :
    ∃ a ∈ Icc 0 period, ∀ d : ℝ, g (x + d) = g (a + d) := by
  let n : ℤ := ⌊x / period⌋
  let a := x - (n : ℝ) * period
  have hn : (n : ℝ) ≤ x / period := Int.floor_le _
  have hn' : x / period < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hlow := (le_div_iff₀ holder_period_pos).mp hn
  have hupp := (div_lt_iff₀ holder_period_pos).mp hn'
  have ha : a ∈ Icc 0 period := by
    dsimp only [a]
    constructor
    · exact sub_nonneg.mpr hlow
    · linarith
  have hnper : Function.Periodic g ((n : ℝ) * period) := by
    simpa only [zsmul_eq_mul] using hp.zsmul n
  refine ⟨a, ha, ?_⟩
  intro d
  have heq : a + d + (n : ℝ) * period = x + d := by
    dsimp only [a]
    ring
  rw [← heq]
  exact hnper (a + d)

private lemma holder_ordered {g : ℝ → ℝ} {C : ℝ}
    (hp : Function.Periodic g period) (hC : 0 < C)
    (hloc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ period →
      |g y - g x| ≤ C * Real.sqrt (y - x))
    (x y : ℝ) (hxy : x ≤ y) :
    |g y - g x| ≤ 2 * C * Real.sqrt (y - x) := by
  have hpart : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ period → v - u ≤ y - x →
      |g v - g u| ≤ C * Real.sqrt (y - x) := by
    intro u v hu huv hv hlen
    exact (hloc u v hu huv hv).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen) hC.le)
  obtain ⟨a, ⟨ha, ha'⟩, ea⟩ := holder_reduce hp x
  have hx : g x = g a := by simpa using ea 0
  have hy : g y = g (a + (y - x)) := by
    have h := ea (y - x)
    rw [show x + (y - x) = y by ring] at h
    exact h
  by_cases h : a + (y - x) ≤ period
  · rw [hy, hx]
    have hstep := hpart a (a + (y - x)) ha (by linarith) h (by linarith)
    exact hstep.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hp0 : g period = g 0 := by simpa using hp 0
  have hy0 : |g y - g 0| ≤ C * Real.sqrt (y - x) := by
    by_cases hd : y - x ≤ period
    · have heq : g (a + (y - x)) = g (a + (y - x) - period) := by
        simpa only [sub_add_cancel] using hp (a + (y - x) - period)
      rw [hy, heq]
      exact hpart 0 (a + (y - x) - period) le_rfl
        (by linarith) (by linarith) (by linarith)
    · obtain ⟨b, ⟨hb, hb'⟩, eb⟩ := holder_reduce hp y
      have hyb : g y = g b := by simpa using eb 0
      rw [hyb]
      exact hpart 0 b le_rfl hb hb' (by linarith)
  have hx0 : |g 0 - g x| ≤ C * Real.sqrt (y - x) := by
    rw [← hp0, hx]
    exact hpart a period ha ha' le_rfl (by linarith)
  calc
    |g y - g x| ≤ |g y - g 0| + |g 0 - g x| := abs_sub_le _ _ _
    _ ≤ C * Real.sqrt (y - x) + C * Real.sqrt (y - x) :=
      add_le_add hy0 hx0
    _ = 2 * C * Real.sqrt (y - x) := by ring

theorem slope_holder {γ : ℝ → ℝ} (hg : W22 γ) (hp : Function.Periodic γ period) :
    ∃ H : ℝ, 0 < H ∧ ∀ z t : ℝ,
      |deriv γ t - deriv γ z| ≤ H * |t-z| ^ (1/2 : ℝ) := by
  obtain ⟨C, hC, hloc⟩ := holder_local hg.2.1 hg.2.2
  have hdper := holder_deriv_periodic hg hp
  refine ⟨2 * C, by positivity, ?_⟩
  intro z t
  rw [← Real.sqrt_eq_rpow]
  rcases le_total z t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact holder_ordered hdper hC hloc z t h
  · rw [abs_sub_comm (deriv γ t) (deriv γ z), abs_sub_comm t z,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact holder_ordered hdper hC hloc t z h

end TwistBand
