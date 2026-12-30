-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Kernel

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Kernel

theorem moment_remainder {K u f : ℝ → ℝ} {L M : ℝ} (s y : ℝ)
    (hk : Moments K) (hu : Continuous u) (hl : boundedSpeed u L)
    (hf : Continuous f) (hm : majorant f (u y) M)
    (hb : ∀ z : ℝ, |tangentError f (u y) z| ≤ M * (z-u y)^2)
    (hshi : MeasureTheory.Integrable (fun a => K a * u (y+s*a)))
    (hsh : |smooth K u s y - u y| ≤ L * |s| * mass1 K) :
    commutator K u f s y =
      (∫ a, K a * tangentError f (u y) (u (y+s*a))) -
        tangentError f (u y) (smooth K u s y) ∧
    |commutator K u f s y| ≤ M * L^2 * (mass2 K + (mass1 K)^2) * s^2 := by
  have hquad (z r : ℝ) (hr : |z - u y| ≤ r) :
      |tangentError f (u y) z| ≤ M * r^2 := by
    refine (hb z).trans (mul_le_mul_of_nonneg_left ?_ hm.1)
    rw [← sq_abs (z - u y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  let R : ℝ → ℝ := fun a => K a * tangentError f (u y) (u (y+s*a))
  let C : ℝ := M * L^2 * s^2
  have hdom (a : ℝ) : |R a| ≤ C * |K a * a^2| := by
    have ha : |u (y+s*a) - u y| ≤ L * |s*a| := by
      simpa only [add_sub_cancel_left] using hl.2 (y+s*a) y
    calc
      |R a| = |K a| * |tangentError f (u y) (u (y+s*a))| :=
        abs_mul _ _
      _ ≤ |K a| * (M * (L * |s*a|)^2) :=
        mul_le_mul_of_nonneg_left (hquad _ _ ha) (abs_nonneg _)
      _ = C * |K a * a^2| := by
        dsimp only [C]
        rw [mul_pow L |s*a|, sq_abs, abs_mul, abs_of_nonneg (sq_nonneg a)]
        ring
  have hRcont : Continuous R := by
    have hK : Continuous K := hk.cont
    dsimp only [R, tangentError]
    fun_prop
  have hG : MeasureTheory.Integrable (fun a => C * |K a * a^2|) :=
    hk.int2.abs.const_mul C
  have hRi : MeasureTheory.Integrable R := by
    apply hG.mono' hRcont.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun a => ?_
    rw [Real.norm_eq_abs]
    exact hdom a
  have hRbound : |∫ a, R a| ≤ C * mass2 K := by
    calc
      |∫ a, R a| ≤ ∫ a, |R a| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume) R)
      _ ≤ ∫ a, C * |K a * a^2| :=
        integral_mono hRi.abs hG hdom
      _ = C * mass2 K := by
        rw [integral_const_mul, mass2]
  let b : ℝ := deriv f (u y)
  let c : ℝ := f (u y) - b * u y
  have hc : MeasureTheory.Integrable (fun a => c * K a) :=
    hk.int0.const_mul c
  have hlin : MeasureTheory.Integrable
      (fun a => b * (K a * u (y+s*a))) :=
    hshi.const_mul b
  have hsum : MeasureTheory.Integrable (fun a => R a + c * K a) :=
    hRi.add hc
  have hconv : smooth K (f ∘ u) s y =
      (∫ a, R a) + c + b * smooth K u s y := by
    calc
      smooth K (f ∘ u) s y =
          ∫ a, (R a + c * K a) + b * (K a * u (y+s*a)) := by
        unfold smooth
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun a => ?_
        dsimp only [R, c, b, tangentError, Function.comp_apply]
        ring
      _ = (∫ a, R a) + c + b * smooth K u s y := by
        rw [integral_add hsum hlin, integral_add hRi hc]
        simp only [integral_const_mul, hk.mass, mul_one, smooth]
  have hid : commutator K u f s y =
      (∫ a, R a) - tangentError f (u y) (smooth K u s y) := by
    rw [Kernel.commutator, hconv]
    dsimp only [c, b, tangentError]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  calc
    |(∫ a, R a) - tangentError f (u y) (smooth K u s y)| ≤
        C * mass2 K + M * (L * |s| * mass1 K)^2 := by
      rw [sub_eq_add_neg]
      apply WeightedEuler.abs_sum_bound hRbound
      rw [abs_neg]
      exact hquad _ _ hsh
    _ = M * L^2 * (mass2 K + (mass1 K)^2) * s^2 := by
      dsimp only [C]
      rw [mul_pow (L * |s|) (mass1 K), mul_pow L |s|, sq_abs]
      ring

end TwistBand
