-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Fixed
open Division

def radius (s : ℝ) (j : ℕ) := s/2 + s/2 * (1/2:ℝ)^j
def lossAt (j : ℕ) := (1/16:ℝ) * (1/2:ℝ)^j

def stepRule (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane) (α M s D A : ℝ) : Prop :=
  ∀ j : ℕ, ∀ V X Y : Fn, ∀ e : ℝ, 0 < e → D*A^j*e ≤ 1 →
    Pair L α (radius s j) s e V X Y → Bounds L Ω α (radius s j) M V →
    ∃ W X' Y' : Fn, Pair L α (radius s (j+1)) s (D*A^j*e^2) W X' Y' ∧
      Changes (radius s (j+1)) s e (D*A^j) V W

def basicStep (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane) (α M s C : ℝ) (B : ℕ) : Prop :=
  ∀ r η e : ℝ, 0 < r → 0 < η → η ≤ 1 → 4*(η*s) ≤ M⁻¹ → 0 < e →
    let k := (10 * (M+1)^2 * (1+M)) * (C*(η⁻¹)^B)^2
    1 ≤ k → k*e ≤ η/8 → ∀ V X Y : Fn,
      Pair L α (r+4*(η*s)) s e V X Y → Bounds L Ω α (r+4*(η*s)) M V →
      ∃ W X' Y' : Fn, Pair L α r s (stepCost M k η * e^2) W X' Y' ∧
        Changes r s e (4*M*k/η) V W

def stable (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane) (α : ℝ) (u : ℝ → ℝ) (M δ : ℝ) : Prop :=
  ∀ r V, near u r δ V → Bounds L Ω α r M V

end Fixed

end TwistBand
