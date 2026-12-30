-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LiftUniform
public import TwistBand.TubeControl
public import TwistBand.TubePairs
public import TwistBand.WideEstimate
public import TwistBand.EulerStrip
public import TwistBand.EulerMean
public import TwistBand.TraceEuler
public import TwistBand.RealFlux
public import TwistBand.RealUniform

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Row Cutoff Spectral Kernel WeightedEuler

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
  {L : ComplexPlane → ℂ} {γ u g : ℝ → ℝ} {α : ℝ} {V : ℝ → ℂ → ℂ}

theorem wide_lift (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hf : Continuous (successor F γ)) (hl : Lift (successor F γ))
    (hu : PositiveSpeed u) (hv : BaseConjugacy (successor F γ) α u)
    (hk : Moments g) (hV : FilterLift g u V) : wide Ω L V α := by
  obtain ⟨hn,M,hM,hd⟩ := filter_wide_bounds hk hu hv.2.1 hV
  apply wide_estimate h he hf hl hu.1.continuous hv.1 hv
  · intro G hG
    exact uniform_pairs hv hn (complex_tube h he hf hl hG)
  · exact ⟨M,hM,hd.mono fun _ ha => ha.2⟩

def stripEuler (L : ComplexPlane → ℂ) (V : ℝ → ℂ → ℂ) (α s : ℝ) :=
  localize (width s) (euler L (V s) α)

theorem on_original_strip (h : Generating F U Ω L) (hw : wide Ω L V α)
    (hV : FilterLift g u V) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), StripFunction s (stripEuler L V α s) ∧
      MeanZero (stripEuler L V α s) ∧
      EqOn (stripEuler L V α s) (euler L (V s) α) (strip s) ∧
      trace (stripEuler L V α s) = E (r₁ L) (r₂ L) (trace (V s)) α := by
  obtain ⟨M,_,hw⟩ := hw
  filter_upwards [hw,wide_strip_limits.1,self_mem_nhdsWithin] with s hdata hwidth hs
  change 0 < s at hs
  have hwpos := hs.trans hwidth.1
  have fit : fits Ω (V s) α s := fun z hz => hdata.1 z (le_trans hz hwidth.1.le)
  obtain ⟨ha,hper,hsym⟩ := generated_strip h (hV.cutoff s hs) hdata.1
  have hzero := generated_mean_zero h hs (hV.cutoff s hs) fit
  refine ⟨localize_strip hwidth.1 ha hper hsym,?_,?_,?_⟩
  · unfold MeanZero stripEuler
    simp only [localize_real hwpos.le]
    exact hzero
  · exact fun z hz => localize_eq _ (le_trans hz hwidth.1.le)
  · funext y
    have he := real_weighted_euler h hs (hV.cutoff s hs) fit y
    unfold stripEuler trace
    rw [localize_real hwpos.le]
    exact he

theorem on_axis (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hw : wide Ω L V α) (hV : FilterLift g u V)
    (hf : ContDiff ℝ 1 (successor F γ)) (hl : Lift (successor F γ)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      admissibleInput (flux L (successor F γ) (trace (V s)) α) ∧
      admissibleInput (resid L (successor F γ) (trace (V s)) α) := by
  filter_upwards [on_original_strip h hw hV,self_mem_nhdsWithin] with s hE hs
  change 0 < s at hs
  obtain ⟨_,_,hlv,hcv,_⟩ := cutoff_lift_laws (hV.cutoff s hs)
  apply flux_residue_on_axis h he hf hl hlv hcv
  rw [← hE.2.2.2]
  exact real_input_of_strip hs.le hE.1

end TwistBand
