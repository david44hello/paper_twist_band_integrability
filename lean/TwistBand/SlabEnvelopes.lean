-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartAR

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}
theorem envelopes {f : Fn} {b : ℝ} {n : ℕ} (hn : n=1 ∨ n=2)
    (ha : 0 < a) (hf : AnalyticOnNhd ℂ f (strip (r+a)))
    (hp : Function.Periodic f (period:ℂ)) (hb : rowBound n f (r+a) b) :
    ContinuousOn (envelopeC f a) (strip r) ∧ Function.Periodic (envelopeC f a) (period:ℂ) ∧
      rowBound n (envelopeC f a) r b ∧ pointwise f r a := by
  refine ⟨envelope_continuous (r := r) ha hf.continuousOn, ?_,
    circle_rows_complex (r := r) hn ha ⟨hf, hp⟩ hb,
    circle_pointwise (r := r) ha hf⟩
  intro z
  have hshift (w : ℂ) : f (z + (period : ℂ) + w) = f (z + w) := by
    rw [add_right_comm z (period : ℂ) w]
    exact hp (z + w)
  simp only [envelopeC, envelope, hshift]

end Slab

end TwistBand
