-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltClip
public import TwistBand.TiltMean
public import TwistBand.TiltEuler
public import TwistBand.TestInteriorFirst
public import TwistBand.TestInteriorAt
public import TwistBand.TestInteriorNorm
public import TwistBand.PatchSlice
public import TwistBand.MoveNormalize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Division Projected
variable {α r r' d d' ν a b g τ x : ℝ} {W V : Trial} {N : ℕ}
    {L : ComplexPlane → ℂ}

theorem Regular.shrink (h : Regular α r d ν W) (hr : r' ≤ r) (hd : d' ≤ d) :
    Regular α r' d' ν W := by
  have sub : box α r' d' ν ⊆ box α r d ν := fun _ hz => ⟨hz.1.trans hr,hz.2.trans hd⟩
  exact ⟨h.an.mono sub,fun _ hz => h.per _ (sub hz),fun _ hz => h.real _ (sub hz)⟩

theorem bounded.shrink (h : bounded α r d ν W x) (hr : r' ≤ r) (hd : d' ≤ d)
    (hb : x ≤ b) : bounded α r' d' ν W b :=
  fun z hz => (h z ⟨hz.1.trans hr,hz.2.trans hd⟩).trans hb

theorem bounded.axis (h : bounded α r d ν W b) (hn : 0 ≤ ν) (hr : ν*d ≤ r)
    {t : ℂ} (ht : ‖t-(α:ℂ)‖ ≤ d) (y : ℝ) : ‖W y t‖ ≤ b := by
  apply h (y,t)
  refine ⟨?_,ht⟩
  simpa only [Complex.ofReal_im,abs_zero,zero_add] using
    (mul_le_mul_of_nonneg_left (im_le ht) hn).trans hr

theorem Regular.axis (h : Regular α r d ν W) (hn : 0 ≤ ν) (hr : ν*d ≤ r)
    (hp : ∀ t : ℂ, Function.Periodic (sectionAt W t) (period:ℂ)) :
    Joint.Field α 0 d W := by
  have hraw : Raw α 0 d W := local_raw h hn (by simpa using hr) (by simp)
  exact ⟨hraw.an,fun _ _ => hp _,hraw.real⟩

theorem Regular.real_slice (h : Regular α r d ν W) (hn : 0 ≤ ν)
    (ha : |a-α| ≤ d) : AnalyticOnNhd ℂ (sectionAt W a) (strip r) := by
  have hraw : Raw a r 0 W := local_raw h hn (by simp) (by simpa using ha)
  exact raw_slice hraw (by simp)

theorem first_test (test : Tests L V α r d τ x b g N)
    (hr : 0 < r) (hτ : 0 ≤ τ) (hr' : r' ≤ r) (hd' : d' ≤ d) :
    resonantBound (Jet.E L V) α d' r' N b := by
  intro n hn i hi v hv
  obtain ⟨q,k,_,_,he,R,c,G,X,Y,E,f,pt⟩ := point_for_center test hn (hi.trans hd')
  have hw := Testing.center_wave (Finset.mem_erase.mp hn).1 i
  rw [he] at hw ⊢
  exact initial_pole hr hτ pt hw (hv.trans hr')

/-- On a small ordinary disk about a real parameter, the entire Euler
residual can be used as the second member of an error pair. -/
theorem local_errors {s e z u : ℝ}
    (h : Shape α r d V) (hm : vanishes (Jet.E L V) α d)
    (hreg : Regular α r d 1 (Jet.E L V))
    (hb : bounded α r d 1 (Jet.E L V) z)
    (he : z = s^3*e)
    (hr : 0 < r') (hu : r' < u) (hu' : u+τ ≤ r)
    (hd : τ+|a-α| ≤ d) (ht : 0 ≤ τ) :
    let R := cut u (Jet.E L V)
    Errors L a r' τ s e V 0 R ∧
      ∀ z ∈ closedBox a r' τ, R z.1 z.2 = Jet.E L V z.1 z.2 := by
  have sub : closedBox a r' τ ⊆ closedBox α r d := by
    intro z hz
    refine ⟨hz.1.trans (by linarith),?_⟩
    apply (norm_sub_le_norm_sub_add_norm_sub z.2 (a:ℂ) (α:ℂ)).trans
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add_left hz.2 _).trans hd
  have shape : Shape a r' τ V :=
    ⟨h.analytic.mono sub,fun _ hz => h.degree _ (sub hz),fun _ hz => h.real _ (sub hz)⟩
  have raw : Raw a u τ (Jet.E L V) := local_raw hreg zero_le_one (by simpa using hu') hd
  obtain ⟨hR,heq⟩ := local_field hu raw
  have heq' (z : ComplexPlane) (hz : z ∈ closedBox a r' τ) :=
    heq z ⟨hz.1.trans hu.le,hz.2⟩
  have h0 : Joint.Field a r' τ 0 :=
    ⟨fun _ _ => analyticAt_const,fun _ _ _ => rfl,fun _ _ => (map_zero _).symm⟩
  refine ⟨⟨shape,h0,hR,?_,?_,?_,?_⟩,heq'⟩
  · intro z hz _
    rw [heq' z hz]
    simp [backward,sectionAt,Jet.E]
  · intro t ht'
    have hh := hm t (sub (show ((0:ℂ),t) ∈ closedBox a r' τ from ⟨by simpa using hr.le,ht'⟩)).2
    unfold MeanZero
    refine Eq.trans ?_ hh
    exact intervalIntegral.integral_congr fun y _ => heq' (y,t) ⟨by simpa using hr.le,ht'⟩
  · intro t ht' v hv
    simpa [rowPower,sectionAt] using (sq_nonneg (s^2*e))
  · intro t ht'
    apply row_mass (slice_analytic hR ht').continuousOn
    intro y hy
    change ‖cut u (Jet.E L V) y t‖ ≤ _
    have heq'' : cut u (Jet.E L V) y t = Jet.E L V y t := heq' (y,t) ⟨hy,ht'⟩
    rw [heq'',← he]
    exact hb (y,t) ⟨by
      have hy' : |y.im| ≤ r' := hy
      simp only [one_mul]
      linarith [im_le ht'],(sub (show (y,t) ∈ closedBox a r' τ from ⟨hy,ht'⟩)).2⟩

end Tilt

end TwistBand
