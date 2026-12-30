-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.MixCompose
public import TwistBand.MixDelta
public import TwistBand.MixFlux
public import TwistBand.MixTrace
public import TwistBand.MixCut
public import TwistBand.MixNeg
public import TwistBand.MixRows
public import TwistBand.MixWeight
public import TwistBand.PatchMono
public import TwistBand.PatchShape
public import TwistBand.PatchError
public import TwistBand.PatchShift
public import TwistBand.PatchX
public import TwistBand.PatchY
public import TwistBand.FieldAssemble
public import TwistBand.FieldMean

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Projected
variable {α r d r' d' s e M a k : ℝ} {V A R w B : Trial}
  {γ : ℝ → ℝ → ℝ} {K : Set ℝ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}

theorem Shape.shrink (h : Shape α r d V) (hr : r' ≤ r) (hd : d' ≤ d) :
    Shape α r' d' V := by
  have sub : closedBox α r' d' ⊆ closedBox α r d := fun _ z => ⟨z.1.trans hr,z.2.trans hd⟩
  exact ⟨h.analytic.mono sub,fun _ hz => h.degree _ (sub hz),fun _ hz => h.real _ (sub hz)⟩

theorem Field.shrink (h : Field α r d V) (hr : r' ≤ r) (hd : d' ≤ d) :
    Field α r' d' V := by
  have sub : closedBox α r' d' ⊆ closedBox α r d := fun _ z => ⟨z.1.trans hr,z.2.trans hd⟩
  exact ⟨h.analytic.mono sub,fun _ ht => h.per _ (ht.trans hd),fun _ hz => h.real _ (sub hz)⟩

theorem Raw.shrink (h : Raw α r d V) (hr : r' ≤ r) (hd : d' ≤ d) :
    Raw α r' d' V := by
  have sub : closedBox α r' d' ⊆ closedBox α r d := fun _ z => ⟨z.1.trans hr,z.2.trans hd⟩
  exact ⟨h.an.mono sub,fun _ hz => h.period_eq _ (sub hz),fun _ hz => h.real _ (sub hz)⟩

theorem Field.raw (h : Field α r d V) : Raw α r d V :=
  ⟨h.analytic,fun z hz => h.per z.2 hz.2 z.1,h.real⟩

theorem Patch.shrink (h : Patch L Ω γ K V α r d a M) (hr : r' ≤ r) (hd : d' ≤ d) :
    Patch L Ω γ K V α r' d' a M :=
  patch_restrict h hr (by simpa using hd) le_rfl

theorem Errors.shrink (h : Errors L α r d s e V A R) (hr : r' ≤ r) (hd : d' ≤ d) :
    Errors L α r' d' s e V A R :=
  errors_restrict h hr (by simpa using hd)

theorem Raw.plus (h : Raw α r d V) (k : Raw α r d A) :
    Raw α r d (fun y t => V y t + A y t) := (raw_ops h k).1

theorem Raw.minus (h : Raw α r d V) (k : Raw α r d A) :
    Raw α r d (fun y t => V y t - A y t) := (raw_ops h k).2.1

theorem Raw.times (h : Raw α r d V) (k : Raw α r d A) :
    Raw α r d (fun y t => V y t * A y t) := (raw_ops h k).2.2

/-- Fields used in either a local comparison or a global update. -/
structure Changed (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane)
    (V A R w : Trial) (α r d : ℝ) : Prop where
  lift : Shape α r d (reparam V w)
  domain : fits Ω α r d (reparam V w)
  inc : Field α r d (increment w)
  coeff : Raw α r d (coeffAt L V)
  flux : Raw α r d (fluxAt L V A w)
  error : Raw α r d (excess L V A w)
  rest : Raw α r d (remnant L V A R w)

theorem Changed.output (h : Changed L Ω V A R w α r d)
    (hB : Field α r d B) : Raw α r d (finalFlux L V A w B) :=
  (h.coeff.times (h.inc.raw.minus hB.raw)).plus h.error

/-- The same raw fields on overlapping strips give both the analytic
remainder and the pointwise quadratic formula. -/
theorem changed_fields (gen : Generating F U Ω L)
    (patch : Patch L Ω γ K V α r' d a M)
    (data : Errors L α r' d s e V A R)
    (hc : Raw α (r+4*a) d (coeffAt L V))
    (hw : Field α (r+4*a) d w)
    (hb : ∀ z ∈ closedBox α (r+4*a) d, ‖w z.1 z.2‖ ≤ a)
    (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a) (hh : r+6*a ≤ r') :
    Changed L Ω V A R w α r d := by
  obtain ⟨hV,hg⟩ := field_compose data.lift
    (hw.shrink (show r+3*a ≤ r+4*a by linarith) le_rfl)
    (fun z hz => hb z ⟨hz.1.trans (by linarith),hz.2⟩) (by linarith)
  have hf : fits Ω α (r+3*a) d (reparam V w) :=
    patched_fits patch (fun z hz => hb z ⟨hz.1.trans (by linarith),hz.2⟩)
      ha.le hd.le (by linarith)
  have hi : Field α (r+2*a) d (increment w) := raw_delta hw hd.le (by linarith)
  have h1 : Raw α (r+2*a) d (fluxAt L V A w) :=
    (data.flux.raw.shrink (by linarith) le_rfl).plus
      ((hc.shrink (by linarith) le_rfl).times hi.raw)
  have comp {C : Trial} (h : Raw α (r+4*a) d C) :
      Raw α (r+2*a) d (fun y t => C (y+w y t) t) :=
    flux_compose h (hw.shrink (by linarith) le_rfl)
      (fun z hz => hb z ⟨hz.1.trans (by linarith),hz.2⟩) (by linarith)
  have h2 : Raw α (r+2*a) d (transport L V A w) :=
    (slope_field (by linarith) hg).times
      ((comp (data.flux.raw.shrink (by linarith) le_rfl)).plus ((comp hc).times hi.raw))
  have h3 : Raw α (r+2*a) d (Jet.E L (reparam V w)) :=
    euler_field gen hV (slope_field (by linarith) hV) hd (by linarith) hf
  have lt' : r ≤ r+2*a := by linarith
  exact ⟨hV.shrink (by linarith) le_rfl,fun z hz => hf z ⟨hz.1.trans (by linarith),hz.2⟩,
    hi.shrink lt' le_rfl,hc.shrink (by linarith) le_rfl,h1.shrink lt' le_rfl,
    (h2.minus h1).shrink lt' le_rfl,(subtract_field hd (by linarith) h3 h2).minus
      (data.residue.raw.shrink (by linarith) le_rfl)⟩

end Joint

end TwistBand
