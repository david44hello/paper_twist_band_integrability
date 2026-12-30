-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StartReady
public import TwistBand.FieldAssemble
public import TwistBand.FieldEuler
public import TwistBand.FieldMean
public import TwistBand.Ladders

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division

/-- The starting pair with a parameter disk of fixed relative radius.
For each requested error choose the phase polynomial and the ratio between
smoothing and output scales first. This permits the ordinary Cauchy bound
in both Taylor remainders, even if the original modulus of continuity is slow. -/
theorem parameter_start {F : Plane → Plane} {U : Set Plane}
    {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane} {α : ℝ} {u γ : ℝ → ℝ}
    (gen : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hc : Continuous (successor F γ)) (hl : Lift (successor F γ)) (hu : PositiveSpeed u)
    (hv : BaseConjugacy (successor F γ) α u) (hi : Irrational (α/period))
    (sm : Smoothing L u α) : Seed L u α := by
  intro δ ε hd hε
  obtain ⟨e,h0,hev⟩ := Origin.prepare_disk gen he hc hl hu hv hi sm hd hε
  apply Origin.rescale_seeds h0
  filter_upwards [hev] with S hS
  obtain ⟨M,B,C,V,A,R,Z,h,target,hn,h1,h2⟩ := hS
  obtain ⟨hd0,h4,hda,hr,ha,hdd⟩ := Origin.start_widths h
  let d := S^2*e/16
  let r := S/4-2*d
  let W := Origin.lift V Z α
  let P := Origin.transport L V A Z α C
  have hmove := fun t => Origin.phase_moves (t:=t) h
  have hs := Origin.lift_shape h hmove
  have han := weight_analytic gen h.hm h.lift.lift h.bounds
  have ht := Origin.transport_raw h han hmove C
  have fit := Origin.transported_fits h hmove
  have hp := h.hs
  obtain ⟨hs',ht'⟩ := raw_shape_shrink (show S/4 ≤ S/2 by linarith) hs ht
  have heul := euler_field gen hs'
    (slope_field (show S/4-d < S/4 by unfold d; linarith) hs') hd0 (by unfold d; linarith) fit
  have hf : Raw α r d (defect L W P) := by
    have hb := (raw_shape_shrink (show S/4-d ≤ S/4 by unfold d; linarith) hs' ht').2
    exact subtract_field hd0 (by unfold r d; linarith) heul hb
  obtain ⟨hw,ht''⟩ := raw_shape_shrink (show r ≤ S/4 by unfold r d; linarith) hs' ht'
  rw [hdd]
  refine ⟨W,cut r P,cut r (defect L W P),?_,?_⟩
  · exact fun z hz => hn z ⟨hz.1.trans ha,hz.2⟩
  · exact assemble_pair hd0 hda hr hw ht'' hf
      (fun t ht => euler_zero gen hs' hd0 h4 fit ht)
      (fun t ht v hv => Origin.transport_bounds gen h hε target h1 h2 t ht v (hv.trans ha))

end Joint

end TwistBand
