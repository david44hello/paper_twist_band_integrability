-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control
public import TwistBand.GraphSucc

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff Row WeightedEuler

private lemma real_uniform_lipschitz {f : ℝ → ℝ} (hs : BoundedSlopes f) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, |f x - f y| ≤ K * |x - y| := by
  obtain ⟨m, K, hm, hK, h⟩ := hs
  have ordered : ∀ x y : ℝ, y ≤ x → |f x - f y| ≤ K * |x - y| := by
    intro x y hxy
    obtain ⟨hlo, hhi⟩ := h y x hxy
    have hn : 0 ≤ f x - f y :=
      (mul_nonneg hm.le (sub_nonneg.mpr hxy)).trans hlo
    rw [abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hhi
  refine ⟨K, hK, ?_⟩
  intro x y
  rcases le_total y x with hxy | hxy
  · exact ordered x y hxy
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]
    exact ordered y x hxy

private lemma real_uniform_trace_bounds {L : ComplexPlane → ℂ}
    {u : ℝ → ℝ} {V : ℂ → ℂ} {α b M s : ℝ}
    (hs : 0 < s) (hg : GeometryAt L u α b M s V) :
    (∀ y : ℝ, |trace V y - u y| ≤ M * s) ∧
    (∀ y : ℝ, |deriv (trace V) y| ≤ M) := by
  obtain ⟨_, _, _, _, hreal, hd, _⟩ := cutoff_lift_laws hg.cutoff
  have hstrip (y : ℝ) : (y : ℂ) ∈ strip s := by
    change |(y : ℂ).im| ≤ s
    simpa only [Complex.ofReal_im, abs_zero] using hs.le
  have hnorm (x : ℝ) : ‖(x : ℂ)‖ = |x| := by
    simp [Real.norm_eq_abs]
  constructor
  · intro y
    have hy := hg.near (y : ℂ) (hstrip y)
    rw [hreal y, Complex.ofReal_re, ← Complex.ofReal_sub, hnorm] at hy
    exact hy
  · intro y
    have hy := (hg.good (y : ℂ) (hstrip y)).1.2.1
    rw [hd y, hnorm] at hy
    exact hy

private lemma real_uniform_delta {f u W : ℝ → ℝ} {α K M s : ℝ}
    (hv : BaseConjugacy f α u) (hK : 0 < K)
    (hLip : ∀ x y : ℝ, |f x - f y| ≤ K * |x - y|)
    (hnear : ∀ y : ℝ, |W y - u y| ≤ M * s) (t : ℝ) :
    |W (t + α) - f (W t)| ≤ M * (1 + K) * s := by
  have hdiff : |u t - W t| ≤ M * s := by
    rw [abs_sub_comm]
    exact hnear t
  calc
    |W (t + α) - f (W t)| ≤
        |W (t + α) - u (t + α)| + |u (t + α) - f (W t)| :=
      abs_sub_le _ _ _
    _ ≤ M * s + K * (M * s) := by
      refine add_le_add (hnear (t + α)) ?_
      rw [← hv.2.2.2 t]
      exact (hLip (u t) (W t)).trans (mul_le_mul_of_nonneg_left hdiff hK.le)
    _ = M * (1 + K) * s := by ring

theorem initial_edge_controls {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ u : ℝ → ℝ} {α : ℝ} {V : ℝ → ℂ → ℂ}
    (h : Generating F U Ω L) (hg : GeneratesGraph F γ Ω L)
    (hi : InvariantGraph F γ) (hc : ContDiff ℝ 1 γ)
    (hf : Continuous (successor F γ)) (hl : Lift (successor F γ))
    (hv : BaseConjugacy (successor F γ) α u) (he : stripGeometry L u V α) :
    boundsOnEdges L γ (successor F γ) V α := by
  obtain ⟨B, r, hB, hr, hedge⟩ :=
    uniform_edge_estimates h hi hg hc hf hl
  obtain ⟨b, M, _, hM, hgeom⟩ := he
  obtain ⟨K, hK, hLip⟩ := real_uniform_lipschitz (successor_slopes hv)
  have hC : 0 < M * (1 + K) := by positivity
  have hsmall : Iio (r / (M * (1 + K))) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hr hC))
  have hBM : B ≤ max B M := le_max_left _ _
  refine ⟨max B M, hB.trans hBM, ?_⟩
  filter_upwards [hgeom, self_mem_nhdsWithin, hsmall] with s hs hspos hsr
  change 0 < s at hspos
  change s < r / (M * (1 + K)) at hsr
  obtain ⟨hnear, hspeed⟩ := real_uniform_trace_bounds hspos hs
  have hradius : M * (1 + K) * s ≤ r := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hC).mp hsr).le
  have hδ (t : ℝ) :
      |trace (V s) (t + α) - successor F γ (trace (V s) t)| ≤ r :=
    (real_uniform_delta hv hK hLip hnear t).trans hradius
  have htaylor (t : ℝ) :=
    (hedge (trace (V s) t)).2.2 (trace (V s) (t + α)) (hδ t)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (hspeed t).trans (le_max_right _ _)
  · intro t
    exact (hedge (trace (V s) t)).1.trans hBM
  · intro t
    exact (hedge (trace (V s) t)).2.1.trans hBM
  · intro t
    unfold edgeTaylor δ
    exact (htaylor t).1.trans (mul_le_mul_of_nonneg_right hBM (sq_nonneg _))
  · intro t
    unfold edgeTaylor δ
    exact (htaylor t).2.trans (mul_le_mul_of_nonneg_right hBM (sq_nonneg _))

end TwistBand
