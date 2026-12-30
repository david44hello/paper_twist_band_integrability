-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PatchNode
public import TwistBand.PatchExtend
public import TwistBand.PatchBand
public import TwistBand.PatchTube
public import TwistBand.Compatibility
public import TwistBand.Stage

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
variable {α r d b r' M s e P N E ε : ℝ} {V A R : Trial} {q : ℕ} {i : ℤ}
  {γ : ℝ → ℝ → ℝ} {K : Set ℝ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}

/-- Turn the analytic data on a rational disk into an exact correction
on the central slice, with the required vanishing derivatives. The
extended lift agrees with the given one throughout all used strips. -/
theorem node_lift (gen : Generating F U Ω L)
    (leaves : ∀ c ∈ K, InvariantGraph F (γ c))
    (hq : 0 < q) (hi : IsCoprime i (q:ℤ)) (hα : α = Disk.center q i)
    (h : Patch L Ω γ K V α r' d b M) (he : Errors L α r' d s e V A R)
    (hc : Raw α (r+6*b) d (coeffAt L V))
    (hb : 0 < b) (hr : 6*b < r) (hd : 0 < d) (hdb : d ≤ b)
    (hdom : r+8*b < r') (hmesh : b ≤ period/q)
    (hn : (q:ℝ)*b ≤ N) (hsam : 80*period/(b*q) ≤ E) (hn1 : 1 ≤ N) (hE : 1 ≤ E)
    (hp : P = Node.node_constant M N E)
    (hε : 0 < ε) (h1 : P^2*ε ≤ 1) (h2 : 16*N*P*ε ≤ 1)
    (hA : s^2*e ≤ b^2*ε) (hR : s^3*e ≤ b^3*ε) (hs : 0 < s) (he0 : 0 < e) :
    ∃ f : Fn, Jet.Compatible L V α (r-4*b) d
      (q*Node.radius b P ε) (Node.radius b P ε) f := by
  obtain ⟨f,hper,hreal,hf,hv,hf'⟩ := periodic_extension h.lift hd.le hdom
  let p : Node.Problem := ⟨L,f,sectionAt A α,sectionAt R α,α,q⟩
  have hn' : Node.Bounds p Ω r b M :=
    node_bounds hq hi hα h he hc (by linarith) hb hdom.le hd.le hmesh hf hv hf'
  have ht : ‖(α:ℂ)-(α:ℂ)‖ ≤ d := by simpa using hd.le
  have ha : Node.BallData p Ω r b M E N P ε :=
    ⟨hn',hmesh,hn,hsam,hn1,hE,hp,hε,h1,h2,
      row_increase (he.sizeA _ ht) (by linarith) (by positivity) hA,
      row_increase (he.sizeR _ ht) (by linarith) (by positivity) hR⟩
  have hut : Jet.tube Ω V α (r-4*b) d b :=
    patch_tube h hb.le hd.le (by linarith)
  exact Jet.compatibility ha gen hr hd hdb leaves hper hreal
    (node_band h (by linarith) hd.le hf) (h.lift.shrink (by linarith) le_rfl)
    (fun _ hz => hf (le_trans hz (by linarith : r ≤ r'))) hut

end Joint

end TwistBand
