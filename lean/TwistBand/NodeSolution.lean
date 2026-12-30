-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodePath
public import TwistBand.NodeBall
public import TwistBand.CenterZero
public import TwistBand.CenterPath
public import TwistBand.CenterAnalytic
public import TwistBand.CenterGauge
public import TwistBand.NodeAnalyticUpdate

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem}
  {r d M E N P ε u : ℝ} {D : Vec} {y : ℂ}

theorem center_in (h : Bounds p Ω r d M) (hy : y ∈ openStrip (r-d))
    (hu : 0 ≤ u) (fit : p.q*u ≤ d/4) (hs : size p.q D u) :
    y-gauge p.q D ∈ strip r := by
  have hbound := (gauge_bound h.hq hu hs).1.trans fit
  have hd := h.hd
  change |y.im| < r-d at hy
  change |(y-gauge p.q D).im| ≤ r
  rw [Complex.sub_im]
  refine (abs_sub _ _).trans ?_
  linarith only [hd,hy,hbound,Complex.abs_im_le_norm (gauge p.q D)]

theorem centered_map (gen : Generating F U Ω p.L) (h : BallData p Ω r d M E N P ε) :
    MapData p.q (radius d P ε) (openStrip (r-d)) p.centered := by
  obtain ⟨_,h0,fit,_⟩ := h.estimates
  refine ⟨h.hq,h0,isOpen_lt Complex.continuous_im.abs continuous_const,?_,?_⟩
  · intro y hy D _ hs
    exact update_small gen h (center_in h.toBounds hy (by positivity) fit hs) hs
  · intro x hx z Y D hz hY _ hs hv
    rw [← hz] at hx
    exact update_analytic (Y := fun w => Y w - gauge p.q (D w)) h.toBounds gen
      (hY.sub (analytic_gauge hv p.q)) hv
      (center_in h.toBounds hx (by positivity) fit hs) (by positivity) fit hs

/-- Solve the interior stationary equations at the primitive parameter.
The centered increments specify every node, with both endpoints shifted by
the same amount. Uniqueness is for the square norm on the increments. -/
theorem centered_paths (gen : Generating F U Ω p.L) (h : BallData p Ω r d M E N P ε)
    (hr : d < r) :
    ∃ W : ℂ → Vec, Paths p Ω (r-d) (radius d P ε) W := by
  obtain ⟨W,hw,hfix⟩ := fixed_point (centered_map gen h)
  obtain ⟨_,h0,fit,_⟩ := h.estimates
  have hfit : (p.q:ℝ)*radius d P ε ≤ d/4 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) fit
  refine ⟨W,sub_pos.mpr hr,h.hq,hw.2,?_,?_⟩
  · intro y hy
    obtain ⟨hf,hs⟩ := hw.1 y hy
    have hx := center_in h.toBounds hy h0.le hfit hs
    have hed := (shifted_nodes h.toBounds hx h0.le hfit hs).2
    exact ⟨hf,hs,fun j hj => (hed j hj).2.2,
      (zero_of_update h.toBounds hx h0.le hfit hs (hfix y hy).1).2⟩
  · intro y hy D hf hs hp
    exact (hfix y hy).2 D hf hs
      (stationary_update h.toBounds (center_in h.toBounds hy h0.le hfit hs) hf hp)

end Node

end TwistBand
