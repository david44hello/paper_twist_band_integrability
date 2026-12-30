-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltOps
public import TwistBand.TiltRatio
public import TwistBand.TiltBalanceReg
public import TwistBand.TiltBalanceZero
public import TwistBand.TiltBalanceNorm
public import TwistBand.TiltAverage

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Division Projected

/-- The balancing constant depends on the central trace. We compute it on
an ordinary rectangle, then use that constant throughout the tilted domain. -/
theorem middle {α r d r' d' M x : ℝ} {A H : Trial}
    (hd : 0 < d) (hr : 2*d ≤ r) (hr' : r' < r) (hd' : d' < d) (hM : 1 ≤ M)
    (hx : 0 ≤ x) (ha : Regular α r d (1/2) A) (hh : Regular α r d (1/2) H)
    (hp : ∀ t : ℂ, Function.Periodic (sectionAt H t) (period:ℂ))
    (hg : ∀ z ∈ box α r d (1/2), GoodValue M⁻¹ M (A z.1 z.2))
    (hb : bounded α r d (1/2) H x) :
    ∃ B : Trial, Middle α r' d' A H B ((x+M^2*x)*M) := by
  have h0 : 0 ≤ (1/2:ℝ) := by norm_num
  have h1 : (1/2:ℝ)*d ≤ r := by linarith
  have har : Raw α d d A := local_raw ha h0 (by linarith) (by simp)
  have ha0 := (local_field hd har).1
  have hh0 := hh.axis h0 h1 hp
  have hg0 : Normalize.good α 0 d M (cut d A) := by
    refine cut_good ?_ hd.le
    intro z hz
    exact hg z ⟨by linarith only [hz.1,im_le hz.2,hr,hd],hz.2⟩
  obtain ⟨hhol,hconj⟩ := ratio_properties hd.le hd' hM ha0 hh0 hg0
  have hmean := balanced_zero hM hd.le ha0 hh0 hg0
  have hbound (t : ℂ) (ht : ‖t-(α:ℂ)‖ ≤ d') :
      ‖originRatio d A H t‖ ≤ M^2*x :=
    ratio_bound hM hx hd.le ha0 hh0 hg0 (ht.trans hd'.le)
      (hb.axis h0 h1 (ht.trans hd'.le))
  have good (z : ComplexPlane) (hz : z ∈ box α r d' (1/2)) :=
    hg z ⟨hz.1,hz.2.trans hd'.le⟩
  have hreg := balanced_regular hd (ha.shrink le_rfl hd'.le)
    (hh.shrink le_rfl hd'.le) hM good hhol hconj
  obtain ⟨hsize,heq⟩ := balanced_size hM hx good (hb.shrink le_rfl hd'.le le_rfl) hbound
  obtain ⟨hclip,hper,hagree⟩ := clip_field hreg hr'
  refine ⟨_,hclip,hper,?_,?_,?_⟩
  · intro t ht
    refine Eq.trans ?_ (hmean t (ht.trans hd'.le))
    apply intervalIntegral.integral_congr
    intro y _
    apply hagree (y,t)
    exact ⟨by
      simp only [Complex.ofReal_im,abs_zero,zero_add]
      exact (mul_le_mul_of_nonneg_left ((im_le ht).trans hd'.le) h0).trans h1,ht⟩
  · intro z hz
    have hz' : z ∈ box α r d' (1/2) := ⟨hz.1.trans hr'.le,hz.2⟩
    rw [hagree z hz']
    exact hsize z hz'
  · intro t ht
    refine ⟨originRatio d A H t,?_⟩
    intro y hy
    have hy' : (y,t) ∈ box α r d' (1/2) := ⟨hy.1.trans hr'.le,hy.2⟩
    have he : clip r (1/2) (balanced d A H) y t = balanced d A H y t := hagree _ hy'
    rw [he]
    exact heq t ht y hy'

end Tilt

end TwistBand
