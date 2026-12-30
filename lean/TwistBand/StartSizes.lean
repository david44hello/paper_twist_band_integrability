-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StartAR
public import TwistBand.StartAj
public import TwistBand.StartSlope
public import TwistBand.StartSup
public import TwistBand.StartCoef
public import TwistBand.AssembleRow

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private lemma start_flux_size {s e ε x : ℝ}
    (he : 0 < e) (hε : 0 < ε) (hx : (1+x)*e ≤ ε/2) :
    s^2*e^2 + (s^2*e/16)*ε + x*s^2*e^2 ≤ (s*Real.sqrt e)^2*ε := by
  rw [mul_pow, Real.sq_sqrt he.le]
  calc
    _ = s^2*e * ((1+x)*e + ε/16) := by ring
    _ ≤ s^2*e * ε := by
      apply mul_le_mul_of_nonneg_left
      · linarith
      · positivity

private lemma start_residue_size {s e ε x : ℝ}
    (hs : 0 < s) (he : 0 < e) (hx : (1+x)*Real.sqrt e ≤ ε) :
    s^3*e^2 + x*s^3*e^2 ≤ (s*Real.sqrt e)^3*ε := by
  calc
    _ = s^3 * (1+x) * ((Real.sqrt e)^2)^2 := by
      rw [Real.sq_sqrt he.le]
      ring
    _ = (s*Real.sqrt e)^3 * ((1+x)*Real.sqrt e) := by ring
    _ ≤ (s*Real.sqrt e)^3 * ε :=
      mul_le_mul_of_nonneg_left hx (by positivity)

theorem start_bounds (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B) {C ε : ℝ} (hε : 0 < ε)
    (hv : |v| ≤ S/4)
    (hs : Phase.Step.RowInputs (step L V A R Z α t) (horizontalRow v) S e (cost M B))
    (ha : ∀ y ∈ strip (S/4),
      ‖coeff L V α y * (1 + Phase.delta t Z y) - C‖ ≤ ε)
    (h1 : (1+(2*(cost M B)^2+cost M B)) * e ≤ ε/2)
    (h2 : (1+(3*(cost M B)^4+(cost M B)^3+3*(cost M B)^2))*Real.sqrt e ≤ ε) :
    let p := step L V A R Z α t
    Phase.LTwo (horizontalRow v) (Joint.sectionAt (transport L V A Z α C) t) ((S*Real.sqrt e)^2*ε) ∧
    Phase.LOne (horizontalRow v) (p.R+p.Y) ((S*Real.sqrt e)^3*ε) := by
  let p := step L V A R Z α t
  have hS : 0 < S := h.hs
  have he : 0 < e := h.he
  have hvS : |v| ≤ S := by linarith
  have hcA : ContinuousOn A (strip S) :=
    fun z hz => (h.lift.flux.1 z hz).continuousAt.continuousWithinAt
  have hcR : ContinuousOn R (strip S) :=
    fun z hz => (h.lift.residue.1 z hz).continuousAt.continuousWithinAt
  have hA : LTwo (horizontalRow v) A (S^2*e^2) :=
    row_two_of_bound hcA hvS (by positivity) h.lift.boundA
  have hR : LOne (horizontalRow v) R (S^3*e^2) :=
    row_one_of_bound hcR hvS h.lift.boundR
  let m : Fn := fun y =>
    (t - (α : ℂ)) * (coeff L V α y * (1 + Phase.delta t Z y) - C)
  have hmid : LTwo (horizontalRow v) m ((S^2*e/16)*ε) := by
    apply row_of_sup hv (by positivity)
    intro y hy
    have ht : ‖t - (α : ℂ)‖ ≤ S^2*e/16 := hm.shift
    dsimp only [m]
    rw [norm_mul]
    exact mul_le_mul ht (ha y hy) (norm_nonneg _) (by positivity)
  have hflux : Joint.sectionAt (transport L V A Z α C) t = A + m + p.X := by
    funext y
    have hd : p.D y = (t - (α : ℂ)) * (1 + Phase.delta t Z y) :=
      p.D_start Z (fun _ => rfl) y
    have hx : A y + coeff L V α y * p.D y + p.X y =
        deriv p.g y * p.J y :=
      congrFun p.flux_eq y
    change deriv p.g y * p.J y - (t - (α : ℂ)) * C =
      A y + (t - (α : ℂ)) *
        (coeff L V α y * (1 + Phase.delta t Z y) - C) + p.X y
    rw [← hx, hd]
    ring
  have hX : LTwo (horizontalRow v) p.X
      ((2*(cost M B)^2 + cost M B)*S^2*e^2) :=
    Phase.Step.X_bound hs
  have hY : LOne (horizontalRow v) p.Y
      ((3*(cost M B)^4 + (cost M B)^3 + 3*(cost M B)^2)*S^3*e^2) :=
    Phase.Step.Y_bound hs
  constructor
  · rw [hflux]
    exact ((hA.add hmid).add hX).weaken
      (start_flux_size (s := S) he hε h1)
  · exact (hR.add hY).weaken
      (start_residue_size hS he h2)

end Origin

end TwistBand
