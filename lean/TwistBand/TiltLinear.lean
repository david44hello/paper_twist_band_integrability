-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltUpdate
public import TwistBand.SlabLift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}
theorem linear_bound (h : Update L V W H B α r d δ M e x a b)
    (hd : 0 < δ) (hM : 1 ≤ M) (hb : 0 ≤ b)
    {y : ℂ} (hy : (y,t) ∈ box α r d 1)
    (hp : (y+t/2,t) ∈ box α r d (1/2)) (hm : (y-t/2,t) ∈ box α r d (1/2)) :
    ‖Jet.E L V y t + skew L V (y+t/2) t * diff W (y+t/2) t -
       skew L V (y-t/2) t * diff W (y-t/2) t‖ ≤ a+2*M*b := by
  obtain ⟨k, hk⟩ := h.equilibrium t hy.2
  let errAt : ℂ → ℂ := fun z =>
    skew L V z t * diff W z t - (H z t + k)
  have herr (z : ℂ) (hz : (z,t) ∈ box α r d (1/2)) :
      ‖errAt z‖ ≤ M*b := by
    have hz' : (z,t) ∈ box α (r+2*δ) d (1/2) :=
      ⟨le_trans hz.1 (by linarith only [hd]), hz.2⟩
    have hs : ‖skew L V z t‖ ≤ M := h.size (z,t) hz'
    have hw : ‖diff W z t - B z t‖ ≤ b := h.second (z,t) hz
    dsimp only [errAt]
    rw [← hk z hz, ← mul_sub, norm_mul]
    exact mul_le_mul hs hw (norm_nonneg _) (le_trans zero_le_one hM)
  have hfirst :
      ‖H (y+t/2) t - H (y-t/2) t + Jet.E L V y t‖ ≤ a :=
    h.first (y,t) hy
  have hsplit :
      Jet.E L V y t + skew L V (y+t/2) t * diff W (y+t/2) t -
        skew L V (y-t/2) t * diff W (y-t/2) t =
      (H (y+t/2) t - H (y-t/2) t + Jet.E L V y t) +
        (errAt (y+t/2) - errAt (y-t/2)) := by
    dsimp only [errAt]
    abel
  rw [hsplit]
  calc
    _ ≤ a + (M*b + M*b) := by
      exact (norm_add_le _ _).trans
        (add_le_add hfirst
          ((norm_sub_le _ _).trans (add_le_add (herr _ hp) (herr _ hm))))
    _ = a+2*M*b := by ring

end Tilt

end TwistBand
