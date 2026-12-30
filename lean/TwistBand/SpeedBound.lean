-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem strictMono_and_lipschitz_of_bounds {V : ℝ → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M)
    (hs : ∀ x y : ℝ, x ≤ y →
      m * (y - x) ≤ V y - V x ∧ V y - V x ≤ M * (y - x)) :
    StrictMono V ∧ LipschitzWith ⟨M, hM.le⟩ V := by
  have hmono : StrictMono V := by
    intro x y hxy
    exact sub_pos.mp
      ((mul_pos hm (sub_pos.mpr hxy)).trans_le (hs x y hxy.le).1)
  refine ⟨hmono, ?_⟩
  have hdist : ∀ x y : ℝ, x ≤ y → dist (V x) (V y) ≤ M * dist x y := by
    intro x y hxy
    rw [dist_comm (V x) (V y), dist_comm x y, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (hs x y hxy).2
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total x y with hxy | hyx
  · exact hdist x y hxy
  · rw [dist_comm (V x) (V y), dist_comm x y]
    exact hdist y x hyx

private theorem surjective_of_slope_lower_bound {V : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hmono : StrictMono V) (hc : Continuous V)
    (hs : ∀ x y : ℝ, x ≤ y → m * (y - x) ≤ V y - V x) :
    Function.Surjective V := by
  have htop : Tendsto V atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (max (0 : ℝ) ((b - V 0) / m))] with x hx
    have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
    have hxb : b - V 0 ≤ x * m :=
      (div_le_iff₀ hm).mp ((le_max_right _ _).trans hx)
    rw [mul_comm x m] at hxb
    have h := hs 0 x hx0
    rw [sub_zero] at h
    linarith only [hxb, h]
  have hbot : Tendsto V atBot atBot := by
    refine tendsto_atBot.2 ?_
    intro b
    filter_upwards [eventually_le_atBot (min (0 : ℝ) ((b - V 0) / m))] with x hx
    have hx0 : x ≤ 0 := hx.trans (min_le_left _ _)
    have hxb : x * m ≤ b - V 0 :=
      (le_div_iff₀ hm).mp (hx.trans (min_le_right _ _))
    rw [mul_comm x m] at hxb
    have h := hs x 0 hx0
    rw [zero_sub, mul_neg] at h
    linarith only [hxb, h]
  intro b
  obtain ⟨x, hx⟩ := (hbot.eventually (eventually_le_atBot b)).exists
  obtain ⟨y, hy⟩ := (htop.eventually (eventually_ge_atTop b)).exists
  have hxy : x ≤ y := hmono.le_iff_le.mp (le_trans hx hy)
  have hb : b ∈ Icc (V x) (V y) := ⟨hx, hy⟩
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hxy hc.continuousOn hb
  exact ⟨z, hz⟩

theorem slope_lift_homeomorph {V : ℝ → ℝ} (hb : BoundedSlopes V) (hl : Lift V) :
    ∃ e : ℝ ≃ₜ ℝ, (⇑e) = V ∧ StrictMono e ∧ BoundedSlopes e.symm ∧ Lift e.symm := by
  obtain ⟨m, M, hm, hM, hs⟩ := hb
  obtain ⟨hmono, hLip⟩ := strictMono_and_lipschitz_of_bounds hm hM hs
  have hsurj : Function.Surjective V :=
    surjective_of_slope_lower_bound hm hmono hLip.continuous
      (fun x y hxy => (hs x y hxy).1)
  let e : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective V ⟨hmono.injective, hsurj⟩
      map_rel_iff' := by
        intro x y
        exact hmono.le_iff_le }
  have he : ∀ x : ℝ, V (e.symm x) = x := fun x => e.apply_symm_apply x
  refine ⟨e.toHomeomorph, rfl, hmono, ?_, ?_⟩
  · change BoundedSlopes (⇑e.symm)
    refine ⟨M⁻¹, m⁻¹, inv_pos.mpr hM, inv_pos.mpr hm, ?_⟩
    intro x y hxy
    have h := hs (e.symm x) (e.symm y) (e.symm.monotone hxy)
    rw [he y, he x] at h
    constructor
    · rw [mul_comm (M⁻¹), ← div_eq_mul_inv, div_le_iff₀ hM, mul_comm _ M]
      exact h.2
    · rw [mul_comm (m⁻¹), ← div_eq_mul_inv, le_div_iff₀ hm, mul_comm _ m]
      exact h.1
  · change Lift (⇑e.symm)
    intro y
    apply hmono.injective
    rw [he (y + period), hl (e.symm y), he y]

private theorem deriv_mem_Icc_of_slope_bounds {V : ℝ → ℝ} {m M : ℝ}
    (hs : ∀ x y : ℝ, x ≤ y →
      m * (y - x) ≤ V y - V x ∧ V y - V x ≤ M * (y - x))
    {y : ℝ} (hy : DifferentiableAt ℝ V y) :
    deriv V y ∈ Icc m M := by
  have ht : Tendsto (slope V y) (𝓝[>] y) (𝓝 (deriv V y)) := by
    apply (hasDerivAt_iff_tendsto_slope.mp hy.hasDerivAt).mono_left
    apply nhdsWithin_mono
    intro x hx
    exact ne_of_gt (show y < x from hx)
  have hev : ∀ᶠ x in 𝓝[>] y, slope V y x ∈ Icc m M := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxy : y < x := hx
    have hpos : 0 < x - y := sub_pos.mpr hxy
    have h := hs y x hxy.le
    rw [slope_def_field]
    exact ⟨(le_div_iff₀ hpos).mpr h.1, (div_le_iff₀ hpos).mpr h.2⟩
  exact isClosed_Icc.mem_of_tendsto ht hev

theorem derivative_bounds {V : ℝ → ℝ} (hb : BoundedSlopes V) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ᵐ y ∂(volume : Measure ℝ), DifferentiableAt ℝ V y ∧ m ≤ deriv V y ∧ deriv V y ≤ M := by
  obtain ⟨m, M, hm, hM, hs⟩ := hb
  obtain ⟨_, hLip⟩ := strictMono_and_lipschitz_of_bounds hm hM hs
  refine ⟨m, M, hm, hM, ?_⟩
  have hd : ∀ᵐ y ∂(volume : Measure ℝ), DifferentiableAt ℝ V y := by
    apply hLip.ae_differentiableAt_real
  filter_upwards [hd] with y hy
  exact ⟨hy, deriv_mem_Icc_of_slope_bounds hs hy⟩

end TwistBand
