-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SmoothEstimate
public import TwistBand.GoodCoefficients
public import TwistBand.TriangleProduct
public import TwistBand.SeriesInversion

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Cutoff Kernel Row Spectral

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
  {L : ComplexPlane → ℂ} {γ u g : ℝ → ℝ} {α : ℝ} {V : ℝ → ℂ → ℂ}

def traceMixed (L : ComplexPlane → ℂ) (u : ℝ → ℝ) (α y : ℝ) :=
  r₁₂ L (u y,u (y+α))
def traceCoeff (L : ComplexPlane → ℂ) (u : ℝ → ℝ) (α y : ℝ) :=
  deriv u y * deriv u (y+α) * traceMixed L u α y

theorem uniform_coefficient (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hf : Continuous (successor F γ)) (hl : Lift (successor F γ))
    (hv : BaseConjugacy (successor F γ) α u) (hV : FilterLift g u V)
    (hn : nearAxes V u width)
    (hr : ∀ y, L₁₂ L (u y) (u (y+α)) = Complex.ofReal (traceMixed L u α y))
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ x, |deriv u x| ≤ M ∧ |traceMixed L u α x| ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ strip s,
      ‖coeff L (V s) α z - Complex.ofReal (traceCoeff L u α z.re)‖ ≤ ε := by
  let a := fun s z => L₁₂ L (V s z) (V s (z+α))
  have hreg : edgeReg Ω L := ⟨h.holomorphic,fun p hp => (h.periodic p hp).2.2⟩
  have hmix := edge_reg_second h (edge_reg_first h hreg)
  apply product_control (a := a) (α := α) hV.derivative _ hb
  intro ε hε
  filter_upwards [uniform_pairs hv hn (complex_tube h he hf hl hmix) ε hε,
    wide_strip_limits.1] with s hs hwide
  intro z hz
  rw [← hr]
  exact hs.2 z (le_trans hz hwide.1.le)

private theorem good_weaken {z : ℂ} {b c M N : ℝ} (h : GoodValue b M z)
    (hc : c ≤ b) (hn : M ≤ N) : GoodValue c N z :=
  ⟨hc.trans h.1,h.2.1.trans hn,hc.trans h.2.2.1,h.2.2.2.trans hn⟩

theorem strip_geometry (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hf : Continuous (successor F γ)) (hl : Lift (successor F γ))
    (hu : PositiveSpeed u) (hv : BaseConjugacy (successor F γ) α u)
    (hk : Moments g) (hV : FilterLift g u V)
    (hA : Continuous (traceCoeff L u α)) (hP : Function.Periodic (traceCoeff L u α) period)
    (hpos : ∀ y, 0 < traceCoeff L u α y)
    (hr : ∀ y, L₁₂ L (u y) (u (y+α)) = Complex.ofReal (traceMixed L u α y))
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ x, |deriv u x| ≤ M ∧ |traceMixed L u α x| ≤ M) :
    stripGeometry L u V α := by
  obtain ⟨hn,M,hM,hm⟩ := filter_wide_bounds hk hu hv.2.1 hV
  have hD : Continuous (deriv u) := (contDiff_one_iff_deriv.mp hu.1).2
  obtain ⟨b₁,M₁,hb₁,hM₁,h₁⟩ := uniform_good_perturb (f := fun s => deriv (V s)) hD
    (lift_deriv_periodic hv.1) hu.2 hV.derivative
  obtain ⟨b₂,M₂,hb₂,hM₂,h₂⟩ := uniform_good_perturb
    (f := fun s => coeff L (V s) α) hA hP hpos (uniform_coefficient h he hf hl hv hV hn hr hb)
  obtain ⟨_,_,hw⟩ := wide_lift h he hf hl hu hv hk hV
  refine ⟨min b₁ b₂,max M (max M₁ M₂),lt_min hb₁ hb₂,hM.trans_le (le_max_left _ _),?_⟩
  filter_upwards [wide_strip_limits.1,hm,h₁,h₂,hw,self_mem_nhdsWithin] with s hs hnear d e hw' hpos'
  change 0 < s at hpos'
  have hfit : fits Ω (V s) α s := fun z hz => hw'.1 z (le_trans hz hs.1.le)
  refine ⟨hV.cutoff s hpos',?_,?_,generated_mean_zero h hpos' (hV.cutoff s hpos') hfit⟩
  · exact fun z hz => (hnear.1 z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos'.le)
  · intro z hz
    exact ⟨good_weaken (d z hz) (min_le_left _ _) ((le_max_left _ _).trans (le_max_right _ _)),
      good_weaken (e z hz) (min_le_right _ _) ((le_max_right _ _).trans (le_max_right _ _))⟩

end TwistBand
