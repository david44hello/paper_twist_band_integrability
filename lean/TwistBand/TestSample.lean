-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestLocalModes
public import TwistBand.TestRowResidual
public import TwistBand.TestInteger
public import TwistBand.TestSum
public import TwistBand.ColumnBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Division Spectral Joint Disk

/-- All local data for the two tests at a rational point. The phase
correction depends on the center and may be unrelated at different centers. -/
structure Sample (A R c G X Y E : Trial) (f : Fn) (a r τ x b g : ℝ) : Prop where
  phase : StripFunction r f
  flux : Joint.Field a r τ G
  quad : Joint.Field a r τ X
  rest : Joint.Field a r τ Y
  identity : ∀ z ∈ strip r, G z a = A z a + c z a * Phase.delta a f z
  zero : ∀ z : ℝ, E z a = 0
  vanishing : ∀ n : ℤ, wave n a = 1 → HasDerivAt (coeffs E n) 0 (a:ℂ)
  eqn : ∀ᶠ z in 𝓝 (a:ℂ), ∀ y : ℝ,
    E y z = backward (sectionAt G z + sectionAt X z) z y + R y z + Y y z
  sizeX : rowBound 2 (sectionAt X a) r x
  sizeY : ∀ t : ℂ, ‖t-(a:ℂ)‖ ≤ τ → rowBound 1 (sectionAt Y t) r b
  sizeG : rowBound 2 (sectionAt G a) r g

def Samples (A R c : Trial) (α d r τ x b g : ℝ) (K Q : ℕ) :=
  ∀ (q : ℕ) (i : ℤ), 0 < q → q ≤ 2*K*Q → Q ≤ 4*q → IsCoprime i (q:ℤ) →
    |center q i-α| ≤ d → ∃ G X Y E f, Sample A R c G X Y E f (center q i) r τ x b g

variable {α d D r τ x b g η w : ℝ} {K Q q : ℕ} {i : ℤ}
  {A R c G X Y E : Trial} {f : Fn} {H : Modes} {I : ℤ → ℂ}

/-- On every horizontal line the error splits into an L² contribution
and a divisor sum controlled by the grid. -/
theorem sample_columns (data : DivisionData (reflection R) H I α d η K Q)
    (hK : 1 ≤ K) (hw : 0 < w) (hr : 0 < r) (ht : η/(Q:ℝ)^2 < τ)
    (hd : d ≤ D) (hq : 0 < q) (hq' : q ≤ 2*K*Q) (hc : |center q i-α| < d)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hR : Joint.Field α r D R)
    (hs : Sample A R c G X Y E f (center q i) r τ x b g)
    (hsub : resonantBound (reflection R) α d r (K*Q) b) :
    rowBound 2 (polynomial (K*Q) (fun n => factor w (K*Q) n *
      (reflectedModes H n (center q i) - coeffs G n (center q i)))) r (compareCost K Q η x b) := by
  have hQ := data.scale.pos
  have hη := data.margin
  have hτ := lt_trans (show 0 < η/(Q:ℝ)^2 by positivity) ht
  have eqs := modes_at_point data hr hτ hd hc hR hs.flux hs.quad hs.rest hs.zero hs.vanishing hs.eqn
  intro v hv
  have row := row_of_equations data hη ht hr hv hb hx hsub hs.quad hs.rest hs.sizeX hs.sizeY eqs
  exact compare_columns hw hη hx hb row
    (compare_row data.scale data.cutoff hK hq hq' (hc.le.trans data.top) hη data.small hb row)

end Testing

end TwistBand
