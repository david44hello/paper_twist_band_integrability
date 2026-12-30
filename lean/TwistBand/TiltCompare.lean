-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltColumns
public import TwistBand.TiltCenter
public import TwistBand.TiltFourier
public import TwistBand.TiltHalf
public import TwistBand.TiltNeighbors
public import TwistBand.TiltRowField
public import TwistBand.TiltRowPlus
public import TwistBand.TiltDeriv
public import TwistBand.TestInteriorEq
public import TwistBand.TiltPoleCenter
public import TwistBand.TestInteriorTransfer
public import TwistBand.TestInteriorShift
public import TwistBand.TiltMiddle

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Projected Division Testing Disk Spectral
variable {r d α r₀ d₀ r' d' a δ τ M j h x b g u : ℝ} {q N : ℕ} {i n : ℤ}
    {V H G X Y E R c B : Trial} {L : ComplexPlane → ℂ} {f : Fn}

private theorem diff_field
    (hH : Regular α r d (1/2) H) (hp : ∀ t : ℂ, Function.Periodic (sectionAt H t) (period:ℂ))
    (ht : τ + |a-α| ≤ d) (hr : r'+τ ≤ r) :
    Joint.Field a r' τ (diff H) := by
  have hr' : Regular α r d 1 (diff H) := by
    simpa only [show (1/2:ℝ)+1/2=1 by norm_num] using difference_regular hH
  have hraw : Raw a r' τ (diff H) := local_raw hr' zero_le_one (by simpa using hr) ht
  refine ⟨hraw.an,?_,hraw.real⟩
  intro t _ y
  change H (y+period+t/2) t - H (y+period-t/2) t = H (y+t/2) t - H (y-t/2) t
  rw [add_right_comm,show y+(period:ℂ)-t/2 = y-t/2+period by ring]
  exact congrArg₂ (· - ·) (hp t (y+t/2)) (hp t (y-t/2))

private theorem shift_bound {H : Trial} (hb : bounded α r d (1/2) H h) :
    bounded α r d 1 (forward H) h := by
  rintro ⟨y,t⟩ hz
  exact hb (y+t/2,t) (half_neighbors hz).1

/-- Compare at a rational parameter by removing the constant mode.
Only the actual defect of the first division enters. In particular the
choice of interpolating functions in that division does not enter. -/
theorem estimate_center (hδ : 0 < δ) (hr : 0 < r) (ht : 0 < τ)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hg : 0 ≤ g) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hr' : r+δ ≤ r') (hr₀ : r+δ+τ ≤ r₀)
    (hq : 0 < q) (hN : q ≤ N) (hat : a = center q i)
    (ha : τ+|a-α| ≤ d₀)
    (point : Point L V R c G X Y E f a r' τ x b g)
    (hH : Regular α r₀ d₀ (1/2) H)
    (hp : ∀ t : ℂ, Function.Periodic (sectionAt H t) (period:ℂ))
    (hu : bounded α r₀ d₀ (1/2) H h)
    (he : bounded α r₀ d₀ 1 (diff H + Jet.E L V) j) :
    rowBound 2 (zeroMeanPart (sectionAt (forward H-G) a)) r
      (testCharge N τ δ x (b+j) (2*(h+g))) := by
  have ho := point.sample
  have hrr : 0 < r+δ := by positivity
  have hr1 : r ≤ r+δ := le_add_of_nonneg_right hδ.le
  have hz : ‖(a:ℂ)-(a:ℂ)‖ ≤ τ := by simpa using ht.le
  obtain ⟨hshift,hper,_⟩ := shift_half hH
  obtain ⟨hF,hFb⟩ := tilt_field_bound hshift (shift_bound hu) (fun t => hper t (hp t)) ha hr₀
  have hG := ho.flux.shrink hr' le_rfl
  have hU := (field_arith hF hG).2
  have hX := ho.quad.shrink hr' le_rfl
  have hY := ho.rest.shrink hr' le_rfl
  have hJ := (field_arith (diff_field hH hp ha hr₀) (point.field.shrink hr' le_rfl)).1
  have hT := (field_arith hY hJ).1
  have hys (t : ℂ) (ht : ‖t-(a:ℂ)‖ ≤ τ) :
      rowBound 1 (sectionAt (Y+(diff H+R)) t) (r+δ) (b+j) := by
    refine row_one_plus (slice_analytic hY ht).continuousOn (slice_analytic hJ ht).continuousOn
      (fun _ hv => ho.sizeY _ ht _ (hv.trans hr')) (row_mass (slice_analytic hJ ht).continuousOn ?_)
    intro z hz
    have ht' : ‖t-(α:ℂ)‖ ≤ d₀ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (a:ℂ) _).trans ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (add_le_add ht le_rfl).trans ha
    have hm : (z,t) ∈ box α r₀ d₀ 1 := ⟨by
      simp only [one_mul]
      exact (add_le_add hz (im_le ht)).trans hr₀,ht'⟩
    have hs : R z t = Jet.E L V z t := point.eqn (z,t) ⟨le_trans hz hr',ht⟩
    change ‖diff H z t + R z t‖ ≤ j
    rw [hs]
    exact he _ hm
  have heq := raw_equations hrr ht hU hX hT ho.zero ho.vanishing (near_equations (hrr.trans_le hr') point)
  have hsize : rowBound 2 (sectionAt (forward H-G) a) (r+δ) (2*(h+g)) :=
    row_subtract (f:=sectionAt (forward H) a) (g:=sectionAt G a) hh hg (slice_analytic hF hz) (slice_analytic hG hz)
      (row_mass (slice_analytic hF hz).continuousOn (fun z hy => hFb (z,a) ⟨hy,hz⟩))
      (fun _ hv => ho.sizeG _ (hv.trans hr'))
  have hc : 0 ≤ rowCharge N τ (b+j) := by unfold rowCharge; positivity
  exact center_sum (N:=N) hr hδ (by positivity) (slice_analytic hU hz) (hU.per _ hz)
    hsize hx hc (fun _ hv => estimated_columns hq hN hat hrr ht (by positivity) hx
      (hv.trans hr1) hX hT (fun _ hy => ho.sizeX _ (hy.trans hr')) hys heq)

end Tilt

end TwistBand
