-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.JetVanishing
public import TwistBand.RationalPhase

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Division Joint Spectral

def compose (V : Trial) (w : Fn) : Trial := fun y t => V (y+w y) t

def tube (Ω : Set ComplexPlane) (V : Trial) (a r d b : ℝ) : Prop :=
  ∀ z ∈ closedBox a r d, ∀ x X : ℂ, ‖x‖ ≤ b → ‖X‖ ≤ b →
    (V (z.1+x) z.2,V (z.1+z.2+X) z.2) ∈ Ω

structure Compatible (L : ComplexPlane → ℂ) (V : Trial) (a r d u v : ℝ) (w : Fn) : Prop where
  lift : Shape a r d (compose V w)
  field : StripFunction r w
  bound : supBound w r u
  diff : rowBound 2 (Phase.delta a w) r v
  exactAt : ∀ y ∈ openStrip r, eqn L (compose V w) y a = 0
  derivative : ∀ n : ℤ, wave n a = 1 →
    let f := fun z => coefficient (fun x => E L (compose V w) x z) n
    f a = 0 ∧ HasDerivAt f 0 (a:ℂ)

theorem compose_shape {a r d b : ℝ} {V : Trial} {w : Fn}
    (hv : Shape a (r+b) d V) (hw : StripFunction r w) (hb : supBound w r b) :
    Shape a r d (compose V w) := by
  have mem (z : ComplexPlane) (hz : z ∈ closedBox a r d) :
      (z.1+w z.1,z.2) ∈ closedBox a (r+b) d := by
    refine ⟨?_,hz.2⟩
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans
      (add_le_add hz.1 ((Complex.abs_im_le_norm _).trans (hb _ hz.1)))
  constructor
  · intro z hz
    have ha := AnalyticAt.comp (f:=Prod.fst) (hw.1 z.1 hz.1)
      (show AnalyticAt ℂ Prod.fst z from analyticAt_fst)
    have hx : AnalyticAt ℂ (fun x : ComplexPlane => (x.1+w x.1,x.2)) z := by
      have h₁ : AnalyticAt ℂ (fun x : ComplexPlane => w x.1) z := ha
      exact ((show AnalyticAt ℂ Prod.fst z from analyticAt_fst).add h₁).prod analyticAt_snd
    exact AnalyticAt.comp (f:=fun x : ComplexPlane => (x.1+w x.1,x.2))
      (hv.analytic _ (mem z hz)) hx
  · intro z hz
    unfold compose
    rw [hw.2.1 z.1,add_right_comm z.1 (period:ℂ) (w z.1)]
    exact hv.degree _ (mem z hz)
  · intro z hz
    unfold compose
    rw [hw.2.2 z.1 hz.1,← map_add]
    exact hv.real _ (mem z hz)

end Jet

end TwistBand
