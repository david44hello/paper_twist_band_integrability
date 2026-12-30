-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.JointScale
public import TwistBand.ScaleShrink
public import TwistBand.ScaleStages
public import TwistBand.ScaleBudget
public import TwistBand.ScaleStop
public import TwistBand.JointEulerBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint

private theorem error_factor {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2000) (m : ℕ) :
    (20*s^2+10*s^3)/(s/64)*s^(m+2) ≤ s^m := by
  have h1 : s ≤ 1 := by linarith
  have h : 20*s^2+10*s^3 ≤ 30*s^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]
  calc
    _ ≤ 30*s^2/(s/64)*s^(m+2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity)) (by positivity)
    _ = (1920*s*s^2)*s^m := by rw [pow_add]; field_simp; ring
    _ ≤ _ := by
      have hle : 1920*s*s^2 ≤ 1 := by
        have hp := pow_le_one₀ hs.le h1 (n:=2)
        nlinarith [mul_le_mul_of_nonneg_left hp hs.le]
      exact mul_le_of_le_one_left (by positivity) hle

private lemma widths (n : ℕ) : 1/32 ≤ width n ∧ width n ≤ 1/16 := by
  unfold width
  have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq : 0 ≤ (1/2:ℝ)^n := by positivity
  constructor <;> linarith

theorem scale_iteration {L : ComplexPlane → ℂ} {α δ : ℝ} {u : ℝ → ℝ}
    (hi : Irrational (α/period)) (hd : 0 < δ)
    (init : Seed L u α) (step : ScaledStep L u α δ) : Seeds L u α (δ/2) := by
  intro m N
  obtain ⟨B,_,advance⟩ := step
  obtain ⟨k,hk,budget⟩ := scaled_budget B m δ hd
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (init (δ/4) (tol k) (by positivity) (by unfold tol; positivity))
  obtain ⟨j,hN,hsize,hQ⟩ := arbitrarily_small hi N (lt_min he (by norm_num : (0:ℝ) < 1/2000))
  let Q := (Real.convergent (α/period) j).den
  let s : ℝ := 1/(Q:ℝ)
  have hq : 0 < Q := hQ.pos
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/2000 := (lt_min_iff.mp hsize).2.le
  have hin : s ∈ Metric.ball (0:ℝ) ε := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs] using
      (show s < ε from (lt_min_iff.mp hsize).1)
  obtain ⟨V,A,R,hn,hp⟩ := hsub ⟨hin,hs⟩
  obtain ⟨l,hkl,hstop,hprev⟩ := scale_end hs m k
  have hrk : width k*s ≤ s/16 := by nlinarith [(widths k).2]
  have hdk : width k*s^2 ≤ s^2/16 := by
    linarith [mul_le_mul_of_nonneg_right (widths k).2 (sq_nonneg s)]
  have hstart : ∃ V A R, close u α (width k*s) (width k*s^2) (δ/4) V ∧
      Errors L α (width k*s) (width k*s^2) s (tol k) V A R :=
    ⟨V,A,R,fun z hz => hn z ⟨hz.1.trans hrk,hz.2.trans hdk⟩,
      errors_shrink hs hrk hdk (by unfold tol; positivity) le_rfl hp⟩
  have loop := scale_stages hd hs k l hkl hstart
  have result : ∃ V A R, close u α (width l*s) (width l*s^2) (δ/2) V ∧
      Errors L α (width l*s) (width l*s^2) s (tol l) V A R := by
    apply loop
    intro n hkn hnl V A R hu hv
    obtain ⟨h1,h2,h3,h4⟩ := budget n hkn
    obtain ⟨W,X,Y,hc,he'⟩ := advance n (hk.trans hkn) Q hQ
      (h4 s hs (hprev n hkn hnl)) h1 V A R hu hv
    refine ⟨W,X,Y,?_,errors_shrink hs le_rfl le_rfl
      (by unfold cost; positivity) h3 he'⟩
    intro z hz
    exact ⟨(hc z hz).1.trans h2,(hc z hz).2.trans h2⟩
  obtain ⟨W,X,Y,hw,he'⟩ := result
  have hrl : s/64 + s/64 ≤ width l*s := by nlinarith [(widths l).1]
  have hdl : s^2/64 ≤ width l*s^2 := by
    linarith [mul_le_mul_of_nonneg_right (widths l).1 (sq_nonneg s),sq_nonneg s]
  have hfinal := errors_shrink hs hrl hdl (by unfold tol; positivity) hstop he'
  have hsml := errors_small (by positivity) (by linarith) hs (by positivity) hfinal
  refine ⟨j,hN,W,?_⟩
  have hrr : s/64 ≤ s/64+s/64 := by linarith
  refine ⟨(errors_shrink hs hrr le_rfl (by positivity) le_rfl hfinal).lift,
    (fun z hz => hw z ⟨hz.1.trans (hrr.trans hrl),hz.2.trans hdl⟩),?_⟩
  exact fun z hz hzy => (hsml z hz hzy).trans (error_factor hs hs' m)

end Joint

end TwistBand
