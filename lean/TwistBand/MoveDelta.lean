-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestL2Add
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}

private lemma movement_row_of_sup {f : Fn} {B : ℝ}
    (h : supBound f r B) : rowBound 2 f r B := by
  intro v hv
  have hp : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  have hm (x : ℝ) : (x : ℂ) + (v : ℂ) * Complex.I ∈ strip r := by
    simpa [strip] using hv
  unfold rowPower
  apply (div_le_iff₀ hp).2
  calc
    (∫ x in (0 : ℝ)..period, ‖f (x + (v : ℂ) * Complex.I)‖ ^ 2) ≤
        ‖∫ x in (0 : ℝ)..period, ‖f (x + (v : ℂ) * Complex.I)‖ ^ 2‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ B ^ 2 * |period - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (h _ (hm x)) 2
    _ = B ^ 2 * period := by
      rw [sub_zero, abs_of_pos hp]

theorem small_movement {f : Fn}
    (hr : 0 < r) (ha : 0 < a) (hw : StripFunction (r+a+a) f)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hτ : τ ≤ a)
    (h1 : supBound f (r+a+a) b) (h2 : rowBound 2 (Phase.delta β f) r u)
    (ht : ‖t-(β:ℂ)‖ ≤ τ) :
    rowBound 2 (Phase.delta t f) r (2*(u + b/a*τ)) := by
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans ht
  have hba : 0 ≤ b / a := div_nonneg hb ha.le
  have hsub : strip r ⊆ strip (r+a) := by
    intro z hz
    exact (show |z.im| ≤ r from hz).trans (le_add_of_nonneg_right ha.le)
  have hβ : ∀ z ∈ strip r, z + (β : ℂ) ∈ strip r := by
    intro z hz
    simpa [strip] using hz
  have hdiff (z : ℂ) : (z+t) - (z+(β : ℂ)) = t-(β : ℂ) := by
    abel
  have htstrip : ∀ z ∈ strip r, z+t ∈ strip (r+a) := by
    intro z hz
    apply phase_closedBall_subset (d := a) (hβ z hz)
    rw [Metric.mem_closedBall, dist_eq_norm, hdiff]
    exact ht.trans hτ
  have hc : ContinuousOn f (strip (r+a)) := by
    intro z hz
    have hz' : z ∈ strip (r+a+a) :=
      (show |z.im| ≤ r+a from hz).trans (le_add_of_nonneg_right ha.le)
    exact (hw.1 z hz').continuousAt.continuousWithinAt
  have hshift (c : ℂ) (hm : ∀ z ∈ strip r, z+c ∈ strip (r+a)) :
      ContinuousOn (Phase.shift c f) (strip r) := by
    have htr : Continuous (fun z : ℂ => z+c) :=
      continuous_id.add continuous_const
    exact hc.comp htr.continuousOn hm
  have hcβ : ContinuousOn (Phase.shift (β : ℂ) f) (strip r) :=
    hshift (β : ℂ) (fun z hz => hsub (hβ z hz))
  have hct : ContinuousOn (Phase.shift t f) (strip r) :=
    hshift t htstrip
  have hcd : ContinuousOn (Phase.delta β f) (strip r) :=
    hcβ.sub (hc.mono hsub)
  let g : Fn := Phase.shift t f - Phase.shift (β : ℂ) f
  have hcg : ContinuousOn g (strip r) := hct.sub hcβ
  have hg : supBound g r (b/a*τ) := by
    intro z hz
    change ‖f (z+t) - f (z+(β : ℂ))‖ ≤ b/a*τ
    have h := phase_change_bound (r := r+a) (d := a) ha hw.1 h1
      (z+(β : ℂ)) (z+t) (hsub (hβ z hz)) (htstrip z hz)
    rw [hdiff] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht hba)
  have he : Phase.delta t f = Phase.delta β f + g := by
    funext z
    change f (z+t) - f z =
      (f (z+(β : ℂ)) - f z) + (f (z+t) - f (z+(β : ℂ)))
    abel
  rw [he]
  exact Testing.row_sum hu (mul_nonneg hba hτ0) hcd hcg h2
    (movement_row_of_sup hg)

end Joint

end TwistBand
