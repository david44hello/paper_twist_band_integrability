-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalNode
public import TwistBand.StageScale
public import TwistBand.PatchSlab
public import TwistBand.PatchResidue
public import TwistBand.TakeX
public import TwistBand.TakeY
public import TwistBand.TakeG
public import TwistBand.TakeStatic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Projected Charges Testing

variable {α r r' r₀ d a M k s e : ℝ} {V A R : Trial} {f : Fn}
    {γ : ℝ → ℝ → ℝ} {S : Set ℝ}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}

theorem sample_from_local (gen : Generating F U Ω L)
    (p : Patch L Ω γ S V α r' d a M) (h : Errors L α r' d s e V A R)
    (hc : Raw α (r+6*a) d (coeffAt L V)) (hr : 0 < r)
    (hd : 0 < d) (hda : d ≤ a/16) (ha : 0 < a) (hs : a ≤ s) (he : 0 < e)
    (hk : 1 ≤ k) (htiny : k*s*e ≤ a/16) (hr' : r+8*a ≤ r') (h₀ : r ≤ r₀)
    (hlocal : LocalCorrection L V f α r d a s e k) :
    let C := Slab.cost M k s a
    ∃ G X Y E, Sample A R (cut r₀ (coeffAt L V)) G X Y E f α r d
      (square C*s^2*e^2) (cubic C*s^3*e^2) (flux M k*s^2*e) := by
  let w : Trial := fun y _ => f y
  have hw : Field α (r+6*a) d w := frozen_field hlocal.field
  have hD : Field α (r+4*a) d (increment w) := raw_delta hw hd.le (by linarith)
  have hsl (t : ℂ) (ht : ‖t-(α:ℂ)‖ ≤ d) :
      Slab.Data (phaseAt L V A R w t) Ω r a s e M k :=
    slab_data p h hc hr ha hs he hk htiny hr' hda ht hlocal.field.1 hlocal.bound
      ⟨slice_analytic hD ht,hD.per _ ht⟩ (hlocal.diff _ ht)
  have hbody : Changed L Ω V A R w α (r+a) d :=
    changed_fields gen p h (hc.shrink (by linarith) le_rfl) (hw.shrink (by linarith) le_rfl)
      (fun z hz => (hlocal.bound _ (hz.1.trans (by linarith))).trans (by linarith))
      ha hd (by linarith) (by linarith)
  have hh := lt_add_of_pos_right r ha
  have hz : ‖(α:ℂ)-(α:ℂ)‖ ≤ d := by simpa using hd.le
  refine ⟨cut (r+a) (fluxAt L V A w), cut (r+a) (excess L V A w),
    cut (r+a) (remnant L V A R w), Jet.E L (reparam V w),
    strip_restrict (by linarith) hlocal.field,(local_field hh hbody.flux).1,
    (local_field hh hbody.error).1,(local_field hh hbody.rest).1,?_,hlocal.zero,hlocal.vanishing,
    remnant_eqn L V A R w _ (by positivity),sample_X gen (hsl _ hz) hh hz hbody.error,
    fun _ ht => sample_Y gen (hsl _ ht) hh ht hbody.rest,sample_G (hsl _ hz) hh⟩
  intro z hz
  unfold cut
  rw [localize_eq _ (le_trans hz hh.le),localize_eq _ (le_trans hz h₀)]
  rfl

end Joint

end TwistBand
