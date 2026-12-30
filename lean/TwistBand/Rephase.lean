-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PathToComplex
public import TwistBand.PathPeriodicD
public import TwistBand.PathBound
public import TwistBand.PathReturn
public import TwistBand.PathIterate
public import TwistBand.PathOffsetDelta
public import TwistBand.PathOrbit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
open scoped ComplexConjugate

/-- The closed orbit is cyclically equivariant on the entire strip.
The real identity uses the invariance of a graph through the starting
state. Analytic continuation extends the identity for the increments. -/
theorem rephase {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {p : Problem} {W : ℂ → Vec} {r u : ℝ} {γ : ℝ → ℝ → ℝ} {J : Set ℝ}
    (h : Paths p Ω r u W) (gen : Generating F U Ω p.L)
    (leaves : ∀ c ∈ J, InvariantGraph F (γ c))
    (ht : ∃ i : ℤ, IsCoprime i (p.q:ℤ) ∧ p.t = Disk.center p.q i)
    (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period)
    (hv' : ∀ z : ℂ, p.V (star z) = star (p.V z))
    (hs : ∀ x : ℝ, p.start_in γ J x (W x)) :
    (∀ x : ℝ, p.closes x (W x)) ∧
    (∀ y ∈ openStrip r, W (y+p.t) = rotate p.q (W y)) ∧
    (∀ y ∈ openStrip r, Phase.delta p.t (correction p W) y = W y 0) ∧
    (∀ y ∈ openStrip r, ∀ j < p.q, W (y+j*(p.t:ℂ)) 0 = W y j) ∧
    (∀ y ∈ openStrip r, ∀ j ≤ p.q, p.nodes y (W y) j =
      p.V ((y+j*(p.t:ℂ))+correction p W (y+j*(p.t:ℂ)))) := by
  have hreal (x : ℝ) : (x:ℂ) ∈ openStrip r := by simpa [openStrip] using h.hr
  have hclose (x : ℝ) : p.closes x (W x) := by
    obtain ⟨hf,_,had,hp⟩ := h.good _ (hreal x)
    exact path_closes gen leaves h.hq ht hv hf had hp (paths_real h gen hv' x) (hs x)
  have rot (y : ℂ) (hy : y ∈ openStrip r) : W (y+p.t) = rotate p.q (W y) := by
    funext j
    have hplus : AnalyticOnNhd ℂ (fun z => W (z+p.t) j) (openStrip r) := by
      intro z hz
      have hmem : z+(p.t:ℂ) ∈ openStrip r := by simpa [openStrip] using hz
      exact AnalyticAt.comp (f:=fun x : ℂ => x+p.t) (h.analytic j _ hmem)
        (analyticAt_id.add analyticAt_const)
    have hrot : AnalyticOnNhd ℂ (fun z => rotate p.q (W z) j) (openStrip r) := by
      by_cases hj : j < p.q
      · simp only [rotate,if_pos hj]
        exact h.analytic _
      · simp only [rotate,if_neg hj]
        exact fun _ _ => analyticAt_const
    exact analytic_transfer h.hr hplus hrot
      (fun x => congrFun (path_rotates h ht hv (hreal x) (hclose x)) j) hy
  have hd (y : ℂ) (hy : y ∈ openStrip r) := correction_diff h hy (rot y hy)
  have hi (y : ℂ) (hy : y ∈ openStrip r) (j : ℕ) (hj : j < p.q) :
      W (y+j*(p.t:ℂ)) 0 = W y j :=
    rotate_component (n:=j) (j:=0) h.hq rot hy hj
  exact ⟨hclose,rot,hd,hi,fun _ hy => orbit_formula h hd hi hy⟩

end Node

end TwistBand
