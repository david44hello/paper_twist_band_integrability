-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Jet
public import TwistBand.UniformEdges
public import TwistBand.ShiftLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Joint Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {W : Trial} {x t : ℂ}
open Spectral in
theorem coeff_derivative {n : ℤ} {r : ℝ} (hr : 0 < r)
    {G : Trial}
    (hg : ∀ a : ℝ, ∀ z ∈ Metric.closedBall t r, AnalyticAt ℂ (Function.uncurry G) (a,z)) :
    HasDerivAt (fun z => coefficient (fun y => G y z) n)
      (coefficient (fun y => deriv (G y) t) n) t := by
  let w : ℝ → ℂ := fun y => wave (-(n : ℝ)) y
  let f : ℂ → ℝ → ℂ := fun z y => G y z * w y
  let df : ℂ → ℝ → ℂ := fun z y => deriv (G y) z * w y
  let φ : ℝ × ℂ → ComplexPlane := fun p => ((p.1 : ℂ), p.2)
  have hw : Continuous w := by
    unfold w wave
    fun_prop
  have hφ : Continuous φ := by
    unfold φ
    fun_prop
  have ht : t ∈ Metric.closedBall t r :=
    Metric.mem_closedBall_self hr.le
  have hnh : Metric.closedBall t r ∈ 𝓝 t :=
    Metric.closedBall_mem_nhds t hr
  have hf (z : ℂ) (hz : z ∈ Metric.closedBall t r) :
      Continuous (f z) := by
    let ι : ℝ → ComplexPlane := fun y => ((y : ℂ), z)
    have hi : Continuous ι := by
      unfold ι
      fun_prop
    have hc : Continuous (fun y : ℝ => G y z) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have ho : ContinuousAt (Function.uncurry G) (ι y) :=
        (hg y z hz).continuousAt
      exact ho.comp hi.continuousAt
    exact hc.mul hw
  have hdiff (y : ℝ) (z : ℂ) (hz : z ∈ Metric.closedBall t r) :
      HasDerivAt (fun u => f u y) (df z y) z := by
    have hi : DifferentiableAt ℂ (fun u : ℂ => ((y : ℂ), u)) z := by
      fun_prop
    have hd : DifferentiableAt ℂ (G y) z :=
      (hg y z hz).differentiableAt.comp z hi
    exact hd.hasDerivAt.mul_const (w y)
  have hdfOn : ContinuousOn (fun p : ℝ × ℂ => df p.2 p.1)
      (univ ×ˢ Metric.closedBall t r) := by
    have hc : ContinuousOn
        (fun p : ℝ × ℂ =>
          fderiv ℂ (Function.uncurry G) (φ p) (0, 1) * w p.1)
        (univ ×ˢ Metric.closedBall t r) := by
      intro p hp
      have ha : AnalyticAt ℂ (Function.uncurry G) (φ p) :=
        hg p.1 p.2 hp.2
      have hd : ContinuousAt
          (fun q : ℝ × ℂ => fderiv ℂ (Function.uncurry G) (φ q)) p :=
        ha.fderiv.continuousAt.comp hφ.continuousAt
      have he : ContinuousAt
          (fun q : ℝ × ℂ => fderiv ℂ (Function.uncurry G) (φ q) (0, 1)) p :=
        hd.clm_apply continuousAt_const
      exact (he.mul (hw.comp continuous_fst).continuousAt).continuousWithinAt
    apply hc.congr
    intro p hp
    exact congrArg (fun d : ℂ => d * w p.1)
      (Phase.partials_at (hg p.1 p.2 hp.2).differentiableAt).2
  have hdf : Continuous (df t) := by
    have hi : ContinuousOn (fun y : ℝ => (y, t)) univ := by
      fun_prop
    have hm : MapsTo (fun y : ℝ => (y, t)) univ
        (univ ×ˢ Metric.closedBall t r) :=
      fun y _ => ⟨mem_univ y, ht⟩
    exact continuousOn_univ.mp (hdfOn.comp hi hm)
  have hK : IsCompact (uIcc (0 : ℝ) period ×ˢ Metric.closedBall t r) :=
    isCompact_Icc.prod (isCompact_closedBall t r)
  have hsub : uIcc (0 : ℝ) period ×ˢ Metric.closedBall t r ⊆
      (univ : Set ℝ) ×ˢ Metric.closedBall t r :=
    fun p hp => ⟨mem_univ _, hp.2⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hdfOn.mono hsub)
  have hb (y : ℝ) (hy : y ∈ uIoc (0 : ℝ) period)
      (z : ℂ) (hz : z ∈ Metric.closedBall t r) :
      ‖df z y‖ ≤ C :=
    hC (y, z) ⟨⟨hy.1.le, hy.2⟩, hz⟩
  have hms : MeasurableSet (uIoc (0 : ℝ) period) := measurableSet_Ioc
  have hint : IntervalIntegrable (f t) volume 0 period :=
    (hf t ht).intervalIntegrable 0 period
  have hbound_int : IntervalIntegrable (fun _ : ℝ => C) volume 0 period :=
    intervalIntegrable_const
  have hmain : HasDerivAt
      (fun z => ∫ y in (0 : ℝ)..period, f z y)
      (∫ y in (0 : ℝ)..period, df t y) t := by
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := f) (F' := df) (bound := fun _ => C)
      hnh
      (by
        filter_upwards [hnh] with z hz
        exact (hf z hz).aestronglyMeasurable)
      hint
      hdf.aestronglyMeasurable
      (by
        first
        | exact (ae_restrict_mem hms).mono hb
        | exact Eventually.of_forall hb)
      hbound_int
      (by
        first
        | exact Eventually.of_forall hdiff
        | exact Eventually.of_forall (fun y _ => hdiff y))
    first
    | exact h.2
    | exact h
  exact hmain.div_const (period : ℂ)

end Jet

end TwistBand
