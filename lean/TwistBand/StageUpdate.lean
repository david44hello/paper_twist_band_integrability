-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StageScale
public import TwistBand.PatchSlice
public import TwistBand.PatchSlab
public import TwistBand.UseDefect
public import TwistBand.UseFlux
public import TwistBand.UseGeometry
public import TwistBand.UseDivision
public import TwistBand.UseRaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Projected

variable {α r d a r' r₀ e s k M b : ℝ} {V A R w H : Trial}
    {γ : ℝ → ℝ → ℝ} {S : Set ℝ}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}

private theorem finish_rows
    (gen : Generating F U Ω L)
    (h : Divided A R (cut r₀ (coeffAt L V)) H w α (r+12*a) d
      (k*s*e) (k*s^3*e^2) (k*s^2*e^2) (k*s^2*e))
    (sl : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → Slab.Data (phaseAt L V A R w t) Ω r a s e M k)
    (hh : Normalize.good α (r+a) d M (coeffAt L V))
    (hr : r+a ≤ r₀)
    (hA : Raw α (r+2*a) d (finalFlux L V A w (Normalize.adjust (cut r₀ (coeffAt L V)) A H)))
    (hR : Raw α (r+2*a) d
      (defect L (reparam V w) (finalFlux L V A w (Normalize.adjust (cut r₀ (coeffAt L V)) A H))))
    (hcost : Phase.Step.loss (Slab.cost M k s a) ≤ b)
    (t : ℂ) (ht : ‖t-(α:ℂ)‖ ≤ d) (v : ℝ) (hv : |v| ≤ r) :
    let B := Normalize.adjust (cut r₀ (coeffAt L V)) A H
    let X := finalFlux L V A w B
    Phase.LTwo (Phase.horizontalRow v) (sectionAt X t) (s^2*(b*e^2)) ∧
      Phase.LOne (Phase.horizontalRow v) (sectionAt (defect L (reparam V w) X) t) (s^3*(b*e^2)) := by
  let p := phaseAt L V A R w t
  have hsl := sl t ht
  have ha := hsl.ha
  have hM : 0 < M := zero_lt_one.trans_le hsl.hm
  have hr0 := hsl.hr
  have hc (y : ℂ) (hy : y ∈ strip (r+a)) : p.a y ≠ 0 := by
    have hp : 0 < (p.a y).re := (inv_pos.mpr hM).trans_le (hh (y,t) ⟨hy,ht⟩).1
    intro hzero
    rw [hzero,Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  have hdiv (v : ℝ) := division_control (v:=v) (H:=H) hsl hr
    (slice_analytic (h.first.shrink (by linarith) le_rfl) ht)
    (slice_analytic (h.mid.shrink (by linarith) le_rfl) ht)
    (fun _ hy => h.one _ ht _ (hy.trans (by linarith)))
    (fun _ hy => h.two _ ht _ (hy.trans (by linarith)))
  obtain ⟨hid,hsize⟩ := Slab.update hsl gen hc hdiv
  have hflux := final_flux_eq L V A R w H (by linarith : 0 ≤ r₀) t
  have hstep : |t.im| ≤ a := by
    have hshift : |t.im| ≤ a/16 := hsl.shift
    linarith
  have hdef := final_defect_eq L V A R w H (finalFlux L V A w (Normalize.adjust (cut r₀ (coeffAt L V)) A H)) t hstep hid
    (fun _ hy => hflux (le_trans hy hr))
  have hcst := mul_le_mul_of_nonneg_right hcost (sq_nonneg e)
  obtain ⟨h2,h1⟩ := hsize v hv
  refine ⟨(h2.weaken (mul_le_mul_of_nonneg_left hcst (sq_nonneg s))).mono ?_,
    (h1.weaken (mul_le_mul_of_nonneg_left hcst (pow_nonneg hsl.hs.le 3))).mono ?_⟩
  · filter_upwards [horizontal_support hv] with y hy
    exact (congrArg norm (hflux (le_trans hy (by linarith : r ≤ r₀)))).le
  · filter_upwards [horizontal_support hv] with y hy
    exact (congrArg norm (hdef hy)).le

theorem update_stage
    (gen : Generating F U Ω L)
    (p : Patch L Ω γ S V α r' d a M)
    (data : Errors L α r' d s e V A R)
    (hr : 0 < r) (ha : 0 < a) (hs : a ≤ s) (he : 0 < e)
    (hd : 0 < d) (hd' : d ≤ a/16) (hsmall : d < r)
    (hdom : r+20*a ≤ r') (hr₀ : r+a ≤ r₀)
    (hk : 1 ≤ k) (htiny : k*s*e ≤ a/16)
    (cost1 : M*k*s ≤ b) (cost2 : 2*M*k*s/a ≤ b)
    (cost3 : Phase.Step.loss (Slab.cost M k s a) ≤ b)
    (sol : corrected A R (cut r₀ (coeffAt L V)) α (r+12*a) d s e k) :
    ∃ W X Y : Trial, change α r d (b*e) V W ∧ Errors L α r d s (b*e^2) W X Y := by
  obtain ⟨H,w,h⟩ := sol
  let B := Normalize.adjust (cut r₀ (coeffAt L V)) A H
  let X := finalFlux L V A w B
  obtain ⟨hcoef,hgood⟩ := analytic_weight gen p ha.le hd.le
    (by linarith : r+8*a+d < r')
  have hinc : Field α (r+4*a) d (increment w) := raw_delta h.last hd.le (by linarith)
  have hsl (t : ℂ) (ht : ‖t-(α:ℂ)‖ ≤ d) :
      Slab.Data (phaseAt L V A R w t) Ω r a s e M k :=
    slab_data p data (hcoef.shrink (by linarith) le_rfl) hr ha hs he hk htiny
      (by linarith) hd' ht (slice_analytic (h.last.shrink (by linarith) le_rfl) ht)
      (fun _ hy => h.high _ ht _ (le_trans hy (by linarith : r+6*a ≤ r+12*a)))
      ⟨slice_analytic hinc ht,hinc.per _ ht⟩ (fun _ hy => h.delta _ ht _ (hy.trans (by linarith)))
  have hbody : Changed L Ω V A R w α (r+4*a) d :=
    changed_fields gen p data (hcoef.shrink (by linarith) le_rfl)
      (h.last.shrink (by linarith) le_rfl)
      (fun z hz => (h.high _ hz.2 _ (hz.1.trans (by linarith))).trans (by linarith))
      ha hd (by linarith) (by linarith)
  have hf : Raw α (r+4*a) d X := hbody.output (h.mid.shrink (by linarith) le_rfl)
  have hR := raw_remainder gen hd ha (by linarith : d ≤ a) hbody.lift hbody.domain hf
  have hA := hf.shrink (by linarith : r+2*a ≤ r+4*a) le_rfl
  have hsz := finish_rows gen h hsl
    (fun z hz => hgood z ⟨hz.1.trans (by linarith),hz.2⟩) hr₀ hA hR cost3
  have hzero := fun t (ht : ‖t-(α:ℂ)‖ ≤ d) =>
    euler_zero gen hbody.lift hd (by linarith) hbody.domain ht
  refine ⟨reparam V w,_,_,?_,assemble_pair hd hsmall (by linarith : r+d < r+2*a)
    (hbody.lift.shrink (by linarith) le_rfl) hA hR hzero hsz⟩
  intro z hz
  have qq := Slab.quadratic (hsl z.2 hz.2) gen
  obtain ⟨hv,hv'⟩ := qq.2.1 z.1 hz.1
  exact ⟨hv.trans (mul_le_mul_of_nonneg_right cost1 he.le),
    hv'.trans (mul_le_mul_of_nonneg_right cost2 he.le)⟩

end Joint

end TwistBand
