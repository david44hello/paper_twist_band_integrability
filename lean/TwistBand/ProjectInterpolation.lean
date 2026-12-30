-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectData
public import TwistBand.ProjectFlipBound
public import TwistBand.PoissonTail

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem interpolant (h : DivisionData A H I α d η K Q) {D : ℝ} (hr : 0 ≤ r) (hd : d < D)
    (ha : Joint.Field α r D A) (hw : 0 < w) (hb : 0 ≤ b)
    (hsub : ∀ n ∈ support (K*Q), ∀ i : ℤ, |center n i-α| ≤ d →
      ∀ v : ℝ, |v| ≤ r → ‖atHeight v (coeffs A) n (center n i)‖ ≤ b) :
    supBound (values w (K*Q) I) r ((16*(K:ℝ)+1)*(2*K+1)*b) := by
  intro z hz
  change |z.im| ≤ r at hz
  unfold values polynomial
  calc
    ‖∑ n ∈ support (K*Q), factor w (K*Q) n * I n * wave n z‖
        ≤ ∑ n ∈ support (K*Q), ‖factor w (K*Q) n * I n * wave n z‖ :=
      norm_sum_le _ _
    _ = ∑ n ∈ support (K*Q), ‖factor w (K*Q) n * (I n * weightAt z.im n)‖ := by
      apply Finset.sum_congr rfl
      intro n _
      simp only [norm_mul, wave_bound, mul_assoc]
    _ ≤ (16*(K:ℝ)+1)*(2*K+1)*b :=
      Disk.interpolation_error (η := η)
        (B := atHeight z.im (coeffs A))
        (H := atHeight z.im H)
        (I := fun n => I n * weightAt z.im n)
        (χ := factor w (K*Q))
        h.scale h.cutoff h.top (support (K*Q))
        (fun n hn => (retained_mode hn).1)
        (height_mode h z.im hr hd ha)
        (fun n _ => factor_bound hw (K*Q) n)
        hb (fun n hn i hi => hsub n hn i hi z.im hz)

end Projected

end TwistBand
