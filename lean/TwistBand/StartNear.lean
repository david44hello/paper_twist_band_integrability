-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StartMoves
public import TwistBand.StartChanges
public import TwistBand.StageInitial

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private lemma near_lift_triangle {x y z : ℂ} {δ : ℝ}
    (hxy : ‖x - y‖ ≤ δ/2) (hyz : ‖y - z‖ ≤ δ/2) :
    ‖x - z‖ ≤ δ := by
  calc
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
      simpa only [dist_eq_norm] using dist_triangle x y z
    _ ≤ δ/2 + δ/2 := add_le_add hxy hyz
    _ = δ := by ring

theorem near_lift (h : Prepared L Ω V A R Z α M B S e) {u : ℝ → ℝ} {δ : ℝ} (hn : Fixed.near u S (δ/2) V)
    (hd : 10*M*B*S ≤ δ/2) :
    Joint.close u α (S/4) (S^2*e/16) δ (lift V Z α) := by
  have hs := h.hs
  have he := h.he
  have hM : 0 ≤ M := le_trans zero_le_one h.hm
  have hB : 0 ≤ B := le_trans zero_le_one h.hb
  have he1 : e ≤ 1 := by
    have hbe := mul_le_mul_of_nonneg_right h.hb he.le
    linarith only [hbe, h.fit]
  have hslope : 10*M*B*S*e ≤ δ/2 := by
    calc
      10*M*B*S*e ≤ 10*M*B*S*1 :=
        mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = 10*M*B*S := mul_one _
      _ ≤ δ/2 := hd
  have hvalue : M*B*S^2*e ≤ δ/2 := by
    calc
      M*B*S^2*e = M*B*S*e*S := by ring
      _ ≤ M*B*S*e*10 :=
        mul_le_mul_of_nonneg_left (by linarith only [h.hs1]) (by positivity)
      _ = 10*M*B*S*e := by ring
      _ ≤ δ/2 := hslope
  intro z hz
  change |z.1.im| ≤ S/4 ∧ ‖z.2 - (α : ℂ)‖ ≤ S^2*e/16 at hz
  have hy : z.1 ∈ strip (S/4) := hz.1
  have hyS : z.1 ∈ strip S := by
    change |z.1.im| ≤ S
    linarith only [hz.1, hs]
  have hm := phase_moves h hz.2
  have hc :
      ‖lift V Z α z.1 z.2 - V z.1‖ ≤ M*B*S^2*e ∧
      ‖Joint.slope (lift V Z α) z.1 z.2 - deriv V z.1‖ ≤ 10*M*B*S*e :=
    lift_change h hm z.1 hy
  obtain ⟨hv, hdv⟩ := hn z.1 hyS
  exact ⟨near_lift_triangle (hc.1.trans hvalue) hv,
    near_lift_triangle (hc.2.trans hslope) hdv⟩

end Origin

end TwistBand
