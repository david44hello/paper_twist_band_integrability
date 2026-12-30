-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.GeometryBounds
public import TwistBand.CoefficientTrace

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- Lemma 3.1. A low-pass kernel with two vanishing moments smooths the
given conjugacy. The discrepancy splits into a backward difference of a
small square-integrable flux and an integrable error of one higher order. -/
theorem lemma_3_1 : Lemma31 := by
  intro F U γ u α Ω L tw hu hg hi hv gen he
  obtain ⟨hc,hf,hpos⟩ := lemma_2_1 F U γ u α tw hu hg hi hv
  obtain ⟨hcont,hl,_⟩ := increasing_successor tw hu hg
  obtain ⟨g,V,hg',hV,herr⟩ := start_lift tw hu hg hi hv
  obtain ⟨ha,hper,hp,hr,hb⟩ := coeff_trace_laws gen he hv hpos
  have hgeo := strip_geometry gen he hcont hl hpos hv hg' hV ha hper hp hr hb
  have hw := wide_lift gen he hcont hl hpos hv hg' hV
  have hreal := small_real_errors gen he hg hc hf hl hv hw hV hgeo herr
  have htail := tail_estimate wave_inversion gen hw hV
  exact smooth_of_estimates gen he hf hl hw hV hgeo hreal htail

end TwistBand
