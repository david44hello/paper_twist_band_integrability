-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Contour

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Contour
open Metric Real
theorem transfer {a b : ℂ} {r : ℝ} (hr : 0 < r)
    {T : C(RimPair a b r, ℂ) →L[ℂ] ℂ} (ht : evaluation a b r T)
    {F : ℕ → ComplexPlane → ℂ} {f : ComplexPlane → ℂ}
    (hF : ∀ j, AnalyticOnNhd ℂ (F j) (closedBall (a,b) r))
    (hf : ContinuousOn f (closedBall (a,b) r))
    (hu : TendstoUniformlyOn F f atTop (closedBall (a,b) r))
    (z : ComplexPlane) (hz : z ∈ ball (a,b) r)
    (K : C(RimPair a b r, ℂ)) (hk : ∀ p, K p = (p.1.val-z.1)⁻¹ * (p.2.val-z.2)⁻¹)
    (g : C(RimPair a b r, ℂ)) (hg : ∀ p, g p = f (p.1.val,p.2.val)) :
    T (K*g) = f z := by
  letI : CompactSpace (Rim a r) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere a r)
  letI : CompactSpace (Rim b r) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere b r)
  let e : RimPair a b r → ComplexPlane := fun p => (p.1.val, p.2.val)
  have he : Continuous e := by
    unfold e
    fun_prop
  have hmem (p : RimPair a b r) : e p ∈ closedBall (a,b) r := by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (Metric.mem_sphere.mp p.1.property).le
      (Metric.mem_sphere.mp p.2.property).le
  have hcont (j : ℕ) : Continuous (F j ∘ e) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (hF j (e p) (hmem p)).continuousAt.comp
      (show ContinuousAt e p from he.continuousAt)
  let G : ℕ → C(RimPair a b r, ℂ) :=
    fun j => ⟨F j ∘ e, hcont j⟩
  have hG : Tendsto G atTop (𝓝 g) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (half_pos hε)]
      with j hj
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_
    intro p
    change ‖F j (e p) - g p‖ ≤ ε / 2
    rw [hg p, ← dist_eq_norm]
    change dist (F j (e p)) (f (e p)) ≤ ε / 2
    have hp := (hj (e p) (hmem p)).le
    first
    | exact hp
    | rw [dist_comm]
      exact hp
  have hKG : Tendsto (fun j => K * G j) atTop (𝓝 (K * g)) :=
    tendsto_const_nhds.mul hG
  have hT : Tendsto (fun j => T (K * G j)) atTop (𝓝 (T (K * g))) :=
    (T.continuous.tendsto (K * g)).comp hKG
  have heq : (fun j => T (K * G j)) = (fun j => F j z) := by
    funext j
    apply ht (F j) (hF j) z hz (K * G j)
    intro p
    change K p * F j (e p) = _
    rw [hk p]
  rw [heq] at hT
  exact tendsto_nhds_unique hT (hu.tendsto_at (ball_subset_closedBall hz))

end Contour

end TwistBand
