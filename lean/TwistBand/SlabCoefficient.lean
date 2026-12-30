-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartChanges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}

private lemma coefficient_strip_mono {u v : ℝ} {z : ℂ}
    (hz : z ∈ strip u) (huv : u ≤ v) : z ∈ strip v := by
  change |z.im| ≤ u at hz
  change |z.im| ≤ v
  exact hz.trans huv

theorem coefficient_bounds (h : Data p Ω r a s e M k) (y : ℂ) (hy : y ∈ strip r)
    (h₁ : p.g y ∈ strip (r+a)) (h₂ : p.g (y-p.t) ∈ strip (r+2*a)) :
    ‖((p.a ∘ p.g) - p.a) y‖ ≤ (M*k*(s/a))*e ∧
    ‖p.mismatch p.a y‖ ≤ (M/a) * ‖back p.t p.D y‖ := by
  have hcoef : AnalyticOnNhd ℂ p.a (strip (r+5*a+a)) ∧
      supBound p.a (r+5*a+a) M := by
    rw [show r+5*a+a = r+6*a by ring]
    exact h.coef
  have hchange := phase_change_bound (r := r+5*a) h.ha hcoef.1 hcoef.2
  have hback : p.g y - p.b ∈ strip (r+2*a) := by
    change |(p.g y - p.b).im| ≤ r+2*a
    rw [h.same, Complex.sub_im]
    change |(p.g y).im| ≤ r+a at h₁
    obtain ⟨hgl, hgu⟩ := abs_le.mp h₁
    obtain ⟨htl, htu⟩ := abs_le.mp h.shift
    apply abs_le.mpr
    constructor <;> linarith only [hgl, hgu, htl, htu, h.ha]
  have hMa : 0 ≤ M/a :=
    div_nonneg (by linarith only [h.hm]) h.ha.le
  constructor
  · have hw : ‖p.g y - y‖ ≤ k*s*e := by
      rw [Step.g, add_sub_cancel_left]
      exact h.w.2 y (coefficient_strip_mono hy (by linarith only [h.ha]))
    change ‖p.a (p.g y) - p.a y‖ ≤ (M*k*(s/a))*e
    calc
      ‖p.a (p.g y) - p.a y‖ ≤ (M/a) * ‖p.g y - y‖ :=
        hchange y (p.g y)
          (coefficient_strip_mono hy (by linarith only [h.ha]))
          (coefficient_strip_mono h₁ (by linarith only [h.ha]))
      _ ≤ (M/a) * (k*s*e) := mul_le_mul_of_nonneg_left hw hMa
      _ = (M*k*(s/a))*e := by ring
  · have hd : ‖p.g (y-p.t) - (p.g y - p.b)‖ = ‖back p.t p.D y‖ := by
      unfold back
      rw [norm_sub_rev, p.backward_argument y, add_sub_cancel_left]
    unfold Step.mismatch
    rw [← hd]
    exact hchange (p.g y - p.b) (p.g (y-p.t))
      (coefficient_strip_mono hback (by linarith only [h.ha]))
      (coefficient_strip_mono h₂ (by linarith only [h.ha]))

end Slab

end TwistBand
