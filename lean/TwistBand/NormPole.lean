-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NormFirst
public import TwistBand.NormShift
public import TwistBand.NormIntegral
public import TwistBand.NormAnalytic
public import TwistBand.NormLower
public import TwistBand.NormFields
public import TwistBand.NormSymmetry
public import TwistBand.JetFourier
public import TwistBand.ProjectInputL2
public import TwistBand.NormBalance

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}

private lemma pole_axis_add {f g : Fn} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (strip r))
    (hg : AnalyticOnNhd ℂ g (strip r)) (n : ℤ) :
    coefficient (row (f + g) 0) n =
      coefficient (fun x => f x) n + coefficient (fun x => g x) n := by
  have h0 : |(0 : ℝ)| ≤ r := by simpa using hr.le
  have haxis (u : Fn) : row u 0 = fun x : ℝ => u x := by
    funext x
    simp [row]
  have hc : Continuous (fun x : ℝ => wave (-(n : ℝ)) (x : ℂ)) := by
    unfold wave
    fun_prop
  have hfi : IntervalIntegrable
      (fun x : ℝ => row f 0 x * wave (-(n : ℝ)) (x : ℂ))
      volume (0 : ℝ) period :=
    ((continuous_row_parseval hf h0).mul hc).intervalIntegrable _ _
  have hgi : IntervalIntegrable
      (fun x : ℝ => row g 0 x * wave (-(n : ℝ)) (x : ℂ))
      volume (0 : ℝ) period :=
    ((continuous_row_parseval hg h0).mul hc).intervalIntegrable _ _
  have hadd : row (f + g) 0 = fun x => row f 0 x + row g 0 x := rfl
  calc
    coefficient (row (f + g) 0) n =
        coefficient (row f 0) n + coefficient (row g 0) n := by
      rw [hadd]
      simp only [coefficient, add_mul]
      rw [intervalIntegral.integral_add hfi hgi, add_div]
    _ = _ := by rw [haxis f, haxis g]

private lemma pole_row_bound {g : Fn} (hr : 0 < r)
    (hg : AnalyticOnNhd ℂ g (strip r))
    (hp : Function.Periodic g (period : ℂ))
    (hb : 0 ≤ b) (hd : rowBound 2 g r b) (hv : |v| ≤ r) (n : ℤ) :
    ‖coefficient (row g 0) n * Projected.weightAt v n‖ ≤ b := by
  have hs := complex_parseval hg hv
  have hfin (J : Finset ℤ) :
      ∑ k ∈ J, ‖coefficient (row g v) k‖ ^ 2 ≤ b ^ 2 := by
    apply le_trans _ (hd v hv)
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum J (fun k _ => sq_nonneg _)
  have hn := hfin {n}
  rw [Finset.sum_singleton] at hn
  have hshift := coefficient_shift_complex (f := g) hr ⟨hg, hp⟩ v hv n
  rw [hshift] at hn
  exact (sq_le_sq₀ (norm_nonneg _) hb).mp hn

theorem pole_coefficient {w : Fn} {a : ℝ} {n : ℤ}
    (hr : 0 < r) (hw : StripFunction r w) (hz : wave n a = 1) {f : Fn}
    (hf : AnalyticOnNhd ℂ f (strip r)) (hp : Function.Periodic f (period:ℂ))
    (hb : 0 ≤ b) (hd : rowBound 2 (f - Phase.delta a w) r b) (hv : |v| ≤ r) :
    ‖coefficient (fun x => f x) n * Projected.weightAt v n‖ ≤ b := by
  obtain ⟨hwa, hwp⟩ : AnalyticOnNhd ℂ w (strip r) ∧
      Function.Periodic w (period : ℂ) := by
    cases hw
    constructor <;> solve_by_elim [And.left, And.right]
  let g : Fn := fun z => w z - w (z + (a : ℂ))
  have hga : AnalyticOnNhd ℂ g (strip r) := by
    intro z hz'
    have hza : z + (a : ℂ) ∈ strip r := by
      simpa [strip] using hz'
    have hs : AnalyticAt ℂ (fun y : ℂ => y + (a : ℂ)) z :=
      analyticAt_id.add analyticAt_const
    have hcomp : AnalyticAt ℂ (w ∘ (fun y : ℂ => y + (a : ℂ))) z := by
      apply AnalyticAt.comp
      · exact hwa _ hza
      · exact hs
    exact (hwa z hz').sub hcomp
  have hgp : Function.Periodic g (period : ℂ) := by
    intro z
    change w (z + (period : ℂ)) - w (z + (period : ℂ) + (a : ℂ)) =
      w z - w (z + (a : ℂ))
    rw [add_right_comm z (period : ℂ) (a : ℂ), hwp z, hwp (z + (a : ℂ))]
  have hzero : coefficient (fun x => g x) n = 0 := by
    have ha : |(-(a : ℂ)).im| ≤ r := by simpa using hr.le
    have htr := Jet.backward_transform (n := n) (a := -(a : ℂ)) ha hwa hwp
    simpa only [g, backward, sub_neg_eq_add, neg_neg, hz, sub_self, zero_mul]
      using htr
  have heq : f - Phase.delta a w = f + g := by
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, Phase.delta, g]
    ring
  rw [heq] at hd
  have hfa : AnalyticOnNhd ℂ (f + g) (strip r) := by
    intro z hz'
    exact (hf z hz').add (hga z hz')
  have hfp : Function.Periodic (f + g) (period : ℂ) := by
    intro z
    simp only [Pi.add_apply, hp z, hgp z]
  have hbound := pole_row_bound hr hfa hfp hb hd hv n
  rw [pole_axis_add hr hf hga n, hzero, add_zero] at hbound
  exact hbound

end Normalize

end TwistBand
