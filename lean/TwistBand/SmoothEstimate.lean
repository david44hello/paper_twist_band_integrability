-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Wide
public import TwistBand.TraceRate
public import TwistBand.BoundedTail
public import TwistBand.SpectralTail
public import TwistBand.Start
public import TwistBand.ProjectedTail
public import TwistBand.ProjectBounds
public import TwistBand.LiftCorridor
public import TwistBand.SmoothProject
public import TwistBand.L2Holder
public import TwistBand.EdgeLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Cutoff Spectral Kernel Row WeightedEuler
open scoped ComplexConjugate

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
  {L : ComplexPlane → ℂ} {γ u g : ℝ → ℝ} {α : ℝ} {V : ℝ → ℂ → ℂ}

/-- The lift is controlled on a logarithmically wider strip. On that strip the
Euler error is at most M/s, enough to truncate at 16/s on the working strip. -/
theorem tail_estimate (inv : SeriesInversion) (h : Generating F U Ω L)
    (hw : wide Ω L V α) (hv : FilterLift g u V) : lowTail (stripEuler L V α) := by
  obtain ⟨M,hM,hm⟩ := hw
  refine ⟨_,strip_tail_rate M,?_⟩
  filter_upwards [hm,wide_strip_limits.1,self_mem_nhdsWithin] with s hb hw hs
  change 0 < s at hs
  have hr := hs.trans hw.1
  let E := stripEuler L V α s
  obtain ⟨ha,hper,hsym⟩ := generated_strip h (hv.cutoff s hs) hb.1
  have hreal : ∀ x : ℝ, conj (E x) = E x := by
    intro x
    have hn := hsym (x : ℂ) (by simpa [strip] using hr.le)
    have hstar : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    rw [hstar] at hn
    change star (E (x : ℂ)) = E x
    unfold E stripEuler
    rw [localize_real hr.le]
    exact hn.symm
  obtain ⟨hp,hrp,hcp⟩ := partialPoly_trig hs E hreal
  have hle : ∀ z ∈ strip s, ‖E z - partialPoly E s z‖ ≤
      2*(M/s)*Real.exp (-(width s-s)*(16/s)) / (1-Real.exp (-(width s-s))) := by
    apply pass_to_width s _ _ hs hw.1
    intro d hsd hdr
    refine partial_bound inv hs hsd (div_pos hM hs).le (localize_strip hdr ha hper hsym) ?_
    intro z hz
    change ‖localize (width s) (euler L (V s) α) z‖ ≤ _
    have hz' : z ∈ strip (width s) := le_trans hz hdr.le
    rw [localize_eq _ hz']
    exact hb.2 z hz'
  exact ⟨le_trans (norm_nonneg _) (hle 0 (by simp [strip, hs.le])),
    partialPoly E s,hp,hrp,hcp,hle⟩

theorem small_real_errors (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hg : InvariantGraph F γ) (hc : W22 γ) (hf : W22 (successor F γ))
    (hl : Lift (successor F γ)) (hv : BaseConjugacy (successor F γ) α u)
    (hw : wide Ω L V α) (hV : FilterLift g u V)
    (hgeo : stripGeometry L u V α) (herr : realSuccessor (successor F γ) (smooth g u) α) :
    smallErrors L (successor F γ) V α := by
  apply real_pair_estimate (slope_holder hc hg.2.1) hc.1 hf.1 hl (edge_law h hg he) _
    (initial_edge_controls h he hg hc.1 hf.1.continuous hl hv hgeo) (on_axis h he hw hV hf.1 hl)
  · obtain ⟨hδ,B,hB,hδ'⟩ := herr
    constructor
    · refine hδ.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hV.axis s hs]
    · refine ⟨B,hB,?_⟩
      filter_upwards [hδ',self_mem_nhdsWithin] with s hh hs
      rw [hV.axis s hs]
      exact hh
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hcut := (cutoff_lift_laws (hV.cutoff s hs)).2.2
    exact ⟨hcut.1,hcut.2.1⟩

theorem smooth_of_estimates (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hf : W22 (successor F γ)) (hl : Lift (successor F γ))
    (hw : wide Ω L V α) (hV : FilterLift g u V) (hgeo : stripGeometry L u V α)
    (hsmall : smallErrors L (successor F γ) V α) (htail : lowTail (stripEuler L V α)) :
    Smoothing L u α := by
  obtain ⟨χ,K,k,hk⟩ := exists_cutoff_kernel
  obtain ⟨C,hC,hproj⟩ := projectors hk
  obtain ⟨b,M,hb,hM,hgeo⟩ := hgeo
  obtain ⟨T,hT,hp⟩ := htail
  let f := successor F γ
  let A := fun s => flux L f (trace (V s)) α
  let R := fun s => resid L f (trace (V s)) α
  refine ⟨b,M,hb,hM,?_⟩
  intro ε hε
  have hbound := scale_selection (A := fun s => Row.sq (A s)) (R := fun s => mass (R s))
    (T := T) hC hsmall.1 hsmall.2 hT ε hε
  filter_upwards [hgeo,hp,hbound,hV.derivative ε hε,on_original_strip h hw hV,
    on_axis h he hw hV hf.1 hl,self_mem_nhdsWithin] with s hG ht hB hD hE hac hs
  change 0 < s at hs
  let S := convolve K (s/32)
  let Eₛ := stripEuler L V α s
  have hS : Projector s C S := hproj s hs
  have hid (x : ℝ) : trace Eₛ x = bwd (A s) α x + R s x := by
    rw [show trace Eₛ = _ from hE.2.2.2]
    change _ = nabla α (A s) x + (_ - nabla α (A s) x)
    ring
  obtain ⟨hU,hW,hu0,hw0,heq⟩ := projected_pair hs hC hS hac.1 hac.2 α Eₛ hE.1 hE.2.1 hid
  obtain ⟨hn,p,htr,hre,hper,htp⟩ := ht
  have hhigh := tail_from_trig hs hC hS Eₛ p hE.1 htr hre hper htp
  have hpw := projected_bounds hs hC hS hac.1 hac.2 Eₛ hE.1 ((1+C)*T s) (by positivity) hhigh
  refine ⟨V s,_,_,hG.cutoff,hU,hW,⟨hu0,hw0⟩,?_,?_,hG.good,?_⟩
  · exact fun y hy => (hE.2.2.1 hy).symm.trans (heq y hy)
  · exact fun y hy => ⟨hG.near y hy,hD y hy⟩
  · exact fun v hv => ⟨(hpw v hv).1.trans hB.1,(hpw v hv).2.trans hB.2⟩

end TwistBand
