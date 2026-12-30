-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PatchImage
public import TwistBand.PreserveArea
public import TwistBand.PatchVolume
public import TwistBand.AreaLimits
public import TwistBand.BandVertical
public import TwistBand.NormalizedArea
public import TwistBand.IncreasingLift
public import TwistBand.PhaseConjugacy
public import TwistBand.ThinCompact

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Region
variable {F : Plane → Plane} {U : Set Plane} {D : Set ℝ} {γ : ℝ → ℝ → ℝ}

/-- The patch above [x,y] maps inside a patch whose two endpoints are bracketed
by the two successors. The opposite inequality in the limit follows by taking
the rest of an integral number of periods. -/
theorem thin_patch_bound (tw : Twist F U) (b : Band F U D γ)
    {c d : ℝ} (hc : c ∈ D) (hd : d ∈ D) {x y : ℝ} (hxy : x ≤ y) :
    area (width (γ c) (γ d)) x y ≤ area (width (γ c) (γ d))
      (lo (successor F (γ c)) (successor F (γ d)) x)
      (hi (successor F (γ c)) (successor F (γ d)) y) := by
  have hf := (increasing_successor tw (b.inside c hc) (b.leaf c hc)).2.2
  have hg := (increasing_successor tw (b.inside d hd) (b.leaf d hd)).2.2
  obtain ⟨hU,hm⟩ := patch_maps b hc hd (fiber_between b hc hd)
    (twist_on_band tw b) hf hg x y
  let f := successor F (γ c)
  let g := successor F (γ d)
  have hv : lo f g x ≤ hi f g y :=
    (min_le_left _ _).trans ((hf.monotone hxy).trans (le_max_left _ _))
  have hu := (b.leaf c hc).1
  have hd' := (b.leaf d hd).1
  obtain ⟨hmeas, h1⟩ := patch_volume _ _ hu hd' hxy
  have h2 := (patch_volume _ _ hu hd' hv).2
  have hle := measure_mono (μ := volume) hm.image_subset
  rw [twist_volume tw _ hmeas hU, h1,h2] at hle
  have hnonneg : 0 ≤ area (width (γ c) (γ d)) (lo f g x) (hi f g y) :=
    intervalIntegral.integral_nonneg hv (fun _ _ => abs_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hle

/-- A thin sequence supplies a bi-Lipschitz change of base coordinate. -/
theorem thin_rotation (tw : Twist F U) (b : Band F U D γ)
    {c : ℝ} (hc : c ∈ D) (ht : Thin D γ c) : Rotational F (γ c) := by
  obtain ⟨a,C,_,ha,hlim,hC,hcomp⟩ := ht
  let w := fun j => width (γ c) (γ (a j))
  let H := fun j => normLength (w j)
  let f := successor F (γ c)
  let g := fun j => successor F (γ (a j))
  have hw (j : ℕ) : Continuous (w j) :=
    ((b.leaf _ (ha j).1).1.sub (b.leaf _ hc).1).abs
  have hp (j : ℕ) : Function.Periodic (w j) period := by
    intro x
    unfold w width
    rw [(b.leaf _ (ha j).1).2.1 x, (b.leaf _ hc).2.1 x]
  have hpos (j : ℕ) (x : ℝ) : 0 < w j x := by
    apply abs_pos.mpr
    exact sub_ne_zero.mpr fun he => (ha j).2 ((b.order x).injOn (ha j).1 hc he)
  have hlen (j : ℕ) := length_of_width (w j) (hw j) (hp j) (hpos j) C hC (hcomp j)
  have hg (x : ℝ) : Tendsto (fun j => g j x) atTop (𝓝 (f x)) := by
    have hpair : Tendsto (fun j => (x, γ (a j) x)) atTop (𝓝 (x,γ c x)) :=
      tendsto_const_nhds.prodMk_nhds (hlim.tendsto_at x)
    have hF := (tw.analytic _ (b.inside _ hc x)).continuousAt.tendsto.comp hpair
    exact (continuous_fst.tendsto (F (x,γ c x))).comp hF
  have hf := (increasing_successor tw (b.inside c hc) (b.leaf c hc)).2.1
  apply rotation_of_thin_limits f H (1/C) C (by positivity) hC (fun j => (hlen j).1)
    (fun j => (hlen j).2.1) (fun j => (hlen j).2.2.1)
  apply area_limit H f g C hC hf (fun j => (hlen j).2.1) _ hg
  · intro j x y hxy
    exact (hlen j).2.2.2 _ _ _ _ (thin_patch_bound tw b hc (ha j).1 hxy)
  · intro j x y hxy
    obtain ⟨hl,hu⟩ := (hlen j).2.2.1 x y hxy
    exact ⟨le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hxy)) hl,hu⟩

end TwistBand
