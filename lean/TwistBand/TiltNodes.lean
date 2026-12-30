-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltOps
public import TwistBand.TakeAll
public import TwistBand.PriceLocalShift
public import TwistBand.PriceLocalScale
public import TwistBand.PriceLocalFit
public import TwistBand.PriceSigns
public import TwistBand.PriceLocalGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Division Projected Price
variable {r r' d α δ a M P e : ℝ} {V A R : Trial}
    {q N : ℕ} {i : ℤ}
    {γ : ℝ → ℝ → ℝ} {S : Set ℝ}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}

theorem correction_at (gen : Generating F U Ω L) (leaves : ∀ c ∈ S, InvariantGraph F (γ c))
    (hq : 0 < q) (hi : IsCoprime i (q:ℤ)) (hα : α = Disk.center q i)
    (hqP : (q:ℝ) ≤ P) (hP : 2 ≤ P) (hr : 0 < r) (he : 0 < e)
    (ha : a = radius P) (hd : d = disk P) (hdom : r+40*a ≤ r')
    (h : Patch L Ω γ S V α r' d a M)
    (data : Errors L α r' d a (e*P^6) V A R)
    (hc : Raw α (r+32*a) d (coeffAt L V))
    (h1 : (point M P)^2*(e*P^6) ≤ 1)
    (h2 : 32*point M P*(e*P^6) ≤ 1) :
    ∃ f, LocalCorrection L V f α r d a a (e*P^6) (step M P) := by
  have hp := (positive_costs h.size hP 0).1
  have hp0 : 0 < P := by linarith only [hP]
  have hε : 0 < e*P^6 := by positivity
  obtain ⟨ha0,_,hd0,hda,_⟩ := local_fit (e:=e) (δ:=1) hP zero_lt_one (by simpa using
    (show 1 ≤ P by linarith only [hP]))
  rw [← ha,← hd] at hda
  rw [← ha] at ha0
  rw [← hd] at hd0
  obtain ⟨hmesh,hn,hsam,hE,hnum⟩ := local_grid hP hq hqP
  have hm := local_shift hP he hp hnum
  rw [← ha] at hmesh hn hsam
  let z := r+20*a
  have hfit : 16*2*point M P*(e*P^6) ≤ 1 := by norm_num; exact h2
  obtain ⟨f,hf⟩ := node_lift (r:=z) gen leaves hq hi hα h data
    (hc.shrink (by unfold z; linarith) le_rfl) ha0 (by unfold z; linarith)
    hd0 (by linarith) (by unfold z; linarith) hmesh hn hsam (by norm_num) hE
    (show point M P = Node.node_constant M 2 (10000*P^2) by rfl) hε h1 hfit
    le_rfl le_rfl ha0 hε
  rw [show z-4*a = r+16*a by unfold z; ring] at hf
  let v := Node.radius a (point M P) (e*P^6)
  have hv : 0 ≤ v := by
    have hpos := zero_le_one.trans hp
    unfold v Node.radius
    positivity
  have hu0 : 0 ≤ (q:ℝ)*v := by positivity
  have hrr : r+6*a ≤ r+16*a := by linarith
  dsimp only at hm
  rw [← ha,← hd] at hm
  refine ⟨f,strip_restrict hrr hf.field,fun y hy =>
    (hf.bound y (le_trans hy hrr)).trans hm.1,?_,?_,fun n hz => (hf.derivative n hz).2⟩
  · intro t ht
    have h6 : r+4*a+a+a ≤ r+16*a := by linarith
    have hsmall := small_movement (r:=r+4*a) (by positivity) ha0 (strip_restrict h6 hf.field)
      hu0 hv (by linarith : d ≤ a) (fun y hy => hf.bound y (le_trans hy h6))
      (fun y hy => hf.diff y (hy.trans (by linarith))) ht
    exact row_increase hsmall le_rfl (by positivity) hm.2
  · intro y
    have hy : (y:ℂ) ∈ openStrip (r+16*a) := by
      change |(y:ℂ).im| < _
      rw [Complex.ofReal_im,abs_zero]
      positivity
    change deriv (sectionAt (Jet.compose V f) α) y * Jet.eqn L (Jet.compose V f) y α = 0
    rw [hf.exactAt _ hy,mul_zero]

end Tilt

end TwistBand
