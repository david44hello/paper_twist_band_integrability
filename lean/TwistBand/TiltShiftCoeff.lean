-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.TestSecond
public import TwistBand.TestDeltaSubtract
public import TwistBand.PhaseNormBridge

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
theorem shifted_trace {f : Fn} (hr : 0 < r) (ha : AnalyticOnNhd ℂ f (strip r))
    (hp : Function.Periodic f (period:ℂ)) (a : ℝ) (n : ℤ) :
    coefficient (fun x : ℝ => f (x+(a:ℂ))) n =
      wave n a * coefficient (fun x : ℝ => f x) n := by
  have hmode : wave (-(n : ℝ)) period = 1 := by
    by_cases hn : n = 0
    · simp [hn, wave]
    have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
    have hcenter : Disk.center (-n) (-n) = period := by
      have hne : ((-n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hneg
      unfold Disk.center
      rw [mul_comm, mul_div_cancel_right₀ _ hne]
    simpa only [hcenter, Int.cast_neg] using Testing.center_wave hneg (-n)
  have hwadd (u : ℝ) (y z : ℂ) :
      wave u (y + z) = wave u y * wave u z := by
    unfold wave
    rw [mul_add, Complex.exp_add]
  let g : ℝ → ℂ := fun x => f x * wave (-(n : ℝ)) x
  have hgper (x : ℝ) : g (x + period) = g x := by
    dsimp only [g]
    rw [Complex.ofReal_add, hp (x : ℂ), hwadd, hmode, mul_one]
  have hfc : Continuous (fun x : ℝ => f (x : ℂ)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hx : (x : ℂ) ∈ strip r := by
      simpa [strip] using hr.le
    exact (ha _ hx).continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto x)
  have hgc : Continuous g := by
    have hwc : Continuous (fun x : ℝ => wave (-(n : ℝ)) x) := by
      unfold wave
      fun_prop
    exact hfc.mul hwc
  have hi (s t : ℝ) : IntervalIntegrable g volume s t :=
    hgc.intervalIntegrable s t
  have htrans :
      (∫ x in (0 : ℝ)..period, g (x + a)) =
        ∫ x in (0 : ℝ)..period, g x := by
    have hend :
        (∫ x in (0 : ℝ)..a, g x) =
          ∫ x in period..a + period, g x := by
      calc
        _ = ∫ x in (0 : ℝ)..a, g (x + period) := by
          simp only [hgper]
        _ = _ := by
          rw [intervalIntegral.integral_comp_add_right, zero_add]
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm period a]
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 a) (hi a (a + period))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 period) (hi period (a + period))
    rw [← h₂, ← hend] at h₁
    exact add_left_cancel (h₁.trans (add_comm _ _))
  have heq :
      (fun x : ℝ => f (x + (a : ℂ)) * wave (-(n : ℝ)) x) =
        (fun x : ℝ => wave n a * g (x + a)) := by
    funext x
    dsimp only [g]
    rw [Complex.ofReal_add, mul_left_comm (wave n a)]
    congr 1
    unfold wave
    rw [← Complex.exp_add, Complex.ofReal_neg]
    congr 1
    ring
  unfold coefficient
  rw [heq, intervalIntegral.integral_const_mul, htrans, mul_div_assoc]

end Tilt

end TwistBand
