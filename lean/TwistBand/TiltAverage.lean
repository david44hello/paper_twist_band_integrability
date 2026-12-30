-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltBalance
public import TwistBand.TakeControl

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}

private lemma ratio_integral_bound {f : ℝ → ℂ} {p C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ y : ℝ, ‖f y‖ ≤ C) :
    ‖∫ y in (0 : ℝ)..p, f y‖ / |p| ≤ C := by
  rcases (abs_nonneg p).eq_or_lt with hp | hp
  · rw [← hp, div_zero]
    exact hC
  · apply (div_le_iff₀ hp).2
    simpa only [sub_zero, mul_comm] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := p) (f := f) (C := C)
        (fun y _ => hf y))

private lemma ratio_numerator_bound (hM : 1 ≤ M) (hx : 0 ≤ x)
    (hi : ∀ y : ℝ, ‖(cut r A y t)⁻¹‖ ≤ M)
    (hb : ∀ y : ℝ, ‖H y t‖ ≤ x) :
    ‖∫ y in (0 : ℝ)..period, H y t / cut r A y t‖ / |period| ≤ x * M := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  apply ratio_integral_bound (mul_nonneg hx hM0)
  intro y
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul (hb y) (hi y) (norm_nonneg _) hx

private lemma ratio_div_bound {u v : ℝ} (hM : 1 ≤ M) (hx : 0 ≤ x)
    (hu : u ≤ x * M) (hv : M⁻¹ ≤ v) :
    u / v ≤ M^2*x := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.mpr hM0) hv
  apply (div_le_iff₀ hv0).2
  calc
    u ≤ x * M := hu
    _ = M^2*x * M⁻¹ := by
      field_simp <;> ring
    _ ≤ M^2*x * v :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg M) hx)

private lemma ratio_good_inverse {z : ℂ} (hM : 1 ≤ M)
    (hz : GoodValue M⁻¹ M z) : ‖z⁻¹‖ ≤ M := by
  first
  | cases hz <;> first | assumption | tauto
  | have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hre : M⁻¹ ≤ z.re := by
      cases hz <;> first | assumption | tauto
    have hn : M⁻¹ ≤ ‖z‖ := hre.trans (Complex.re_le_norm z)
    have hn0 : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.mpr hM0) hn
    rw [norm_inv]
    calc
      ‖z‖⁻¹ ≤ (M⁻¹)⁻¹ := (inv_le_inv₀ hn0 (inv_pos.mpr hM0)).2 hn
      _ = M := inv_inv M

private lemma ratio_mean_data (hM : 1 ≤ M) (hr : 0 ≤ r)
    (ha : Joint.Field α 0 d (cut r A)) (hh : Joint.Field α 0 d H)
    (hg : Normalize.good α 0 d M (cut r A)) (ht : ‖t-(α:ℂ)‖ ≤ d) :
    (∀ y : ℝ, ‖(cut r A y t)⁻¹‖ ≤ M) ∧
    ∃ z : ℂ, M⁻¹ ≤ ‖z‖ ∧
      ‖originRatio r A H t‖ =
        (‖∫ y in (0 : ℝ)..period, H y t / cut r A y t‖ / |period|) / ‖z‖ := by
  constructor
  · intro y
    apply ratio_good_inverse hM
    have hy : ((y : ℂ), t) ∈ closedBox α 0 d := by
      constructor
      · simp [strip]
      · exact ht
    exact hg ((y : ℂ), t) hy
  · refine ⟨Phase.phaseMean (sectionAt (Normalize.inverse (cut r A)) t), ?_, ?_⟩
    · have hl := Normalize.reciprocal_lower (α := α) (r := 0)
        (d := d) (M := M) (a := cut r A) (t := t)
      repeat first
        | specialize hl (le_refl (0 : ℝ))
        | specialize hl hM
        | specialize hl ha
        | specialize hl hg
        | specialize hl ht
      simp only [sectionAt, Normalize.inverse, Pi.inv_apply, Pi.div_apply,
        Pi.one_apply, one_div] at hl ⊢
      first
      | exact hl
      | exact le_trans hl (Complex.re_le_norm _)
      | exact hl.1
      | exact hl.2
      | exact le_trans hl.1 (Complex.re_le_norm _)
      | exact le_trans hl.2 (Complex.re_le_norm _)
    · simp [originRatio, Normalize.constant, Phase.divisionConstant,
        Phase.phaseMean, sectionAt, Normalize.inverse, div_eq_mul_inv,
        norm_mul, norm_inv, norm_neg, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, mul_comm, mul_left_comm, mul_assoc]

theorem ratio_bound (hM : 1 ≤ M) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (ha : Joint.Field α 0 d (cut r A)) (hh : Joint.Field α 0 d H)
    (hg : Normalize.good α 0 d M (cut r A)) (ht : ‖t-(α:ℂ)‖ ≤ d)
    (hb : ∀ y : ℝ, ‖H y t‖ ≤ x) :
    ‖originRatio r A H t‖ ≤ M^2*x := by
  obtain ⟨hi, z, hz, he⟩ := ratio_mean_data hM hr ha hh hg ht
  rw [he]
  exact ratio_div_bound hM hx (ratio_numerator_bound hM hx hi hb) hz

end Tilt

end TwistBand
