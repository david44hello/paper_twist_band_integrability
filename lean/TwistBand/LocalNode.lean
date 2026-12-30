-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PatchNodeLift
public import TwistBand.ChargeMove
public import TwistBand.ChargeScale
public import TwistBand.ChargeNode
public import TwistBand.ChargeLocal
public import TwistBand.MoveDelta
public import TwistBand.PatchSlice

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Charges

/-- A single local correction gives the exact value and the resonant
jet on the central slice. Its size bounds persist as the step moves. -/
structure LocalCorrection (L : ComplexPlane → ℂ) (V : Trial) (f : Fn)
    (α r d a s e k : ℝ) : Prop where
  field : StripFunction (r+6*a) f
  bound : supBound f (r+6*a) (k*s*e)
  diff : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → rowBound 2 (Phase.delta t f) (r+4*a) (k*s^2*e)
  zero : ∀ y : ℝ, Jet.E L (Jet.compose V f) y α = 0
  vanishing : ∀ n : ℤ, Spectral.wave n α = 1 →
    HasDerivAt (Projected.coeffs (Jet.E L (Jet.compose V f)) n) 0 (α:ℂ)

variable {α r r' d a s e k M η : ℝ} {V A R : Trial} {q K Q : ℕ} {i : ℤ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}

theorem local_correction (gen : Generating F U Ω L)
    (leaves : ∀ c ∈ S, InvariantGraph F (γ c))
    (hQ : 0 < Q) (hq : 0 < q) (hu : q ≤ 2*K*Q) (hq' : Q ≤ 4*q)
    (hi : IsCoprime i (q:ℤ)) (hα : α = Disk.center q i)
    (hη : 0 < η) (he' : η ≤ 1) (hK : (K:ℝ)*η^3 ≤ 1)
    (hs : s = 1/(Q:ℝ)) (he0 : 0 < e) (ha : a = η*s) (hd : d = 2*η*s^2)
    (hda : d ≤ η^3*s) (hba : η^3*s ≤ a) (hr : 0 < r) (hdom : r+40*a ≤ r')
    (h : Patch L Ω γ S V α r' d a M) (he : Errors L α r' d s e V A R)
    (hc : Raw α (r+32*a) d (coeffAt L V))
    (h1 : (node M η⁻¹)^2*(e*(η⁻¹)^9) ≤ 1)
    (h2 : 32*node M η⁻¹*(e*(η⁻¹)^9) ≤ 1) :
    ∃ f, LocalCorrection L V f α r d a s e (localK M η⁻¹ K) := by
  have hs0 : 0 < s := by rw [hs]; positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  have hd0 : 0 < d := by rw [hd]; positivity
  let b := η^3*s
  let z := r+16*a+4*b
  let P := node M η⁻¹
  let ε := e*(η⁻¹)^9
  have hb : 0 < b := by unfold b; positivity
  have hP : 1 ≤ P := (local_facts h.size ((one_le_inv₀ hη).mpr he') K).1
  obtain ⟨hmesh,hn,hsam,hE⟩ := sample_grid hQ hq hq' hs hη he' hu hK
  obtain ⟨hA,hR⟩ := sample_scale hs0 he0 hη he'
  have hsub : Patch L Ω γ S V α r' d b M :=
    patch_restrict h le_rfl (by simp) hba
  have hε : 0 < ε := by unfold ε; positivity
  have hfit : 16*2*P*ε ≤ 1 := by norm_num; exact h2
  have hle : b ≤ a := hba
  obtain ⟨f,hf⟩ := node_lift (r:=z) gen leaves hq hi hα hsub he
    (hc.shrink (by unfold z; linarith) le_rfl)
    hb (by unfold z; linarith) hd0 hda (by unfold z; linarith) hmesh hn hsam
    (by norm_num) hE (show P = Node.node_constant M 2 (10000*(η⁻¹)^3) from rfl)
    hε h1 hfit hA hR hs0 he0
  rw [show z - 4*b = r+16*a by unfold z; ring] at hf
  let v := Node.radius b P ε
  have hv : 0 ≤ v := by
    have hp := zero_le_one.trans hP
    unfold v Node.radius
    positivity
  have hu0 : 0 ≤ (q:ℝ)*v := by positivity
  have hmotion := node_motion hQ hs hη he0 hP hu
    (show localK M η⁻¹ K = 100*((K:ℝ)+1)*P*(η⁻¹)^3 from rfl)
  have hrr : r+6*a ≤ r+16*a := by linarith
  refine ⟨f,strip_restrict hrr hf.field,fun y hy =>
    (hf.bound y (le_trans hy hrr)).trans hmotion.1,?_,?_,fun n hz => (hf.derivative n hz).2⟩
  · intro t ht
    have h6 : r+4*a+a+a ≤ r+16*a := by linarith
    have hsmall := small_movement (r:=r+4*a) (by positivity) ha0 (strip_restrict h6 hf.field)
      hu0 hv (hda.trans hle) (fun y hy => hf.bound y (le_trans hy h6))
      (fun y hy => hf.diff y (hy.trans (by linarith))) ht
    apply row_increase hsmall le_rfl (by positivity)
    rw [hd,ha]
    exact hmotion.2
  · intro y
    have hy : (y:ℂ) ∈ openStrip (r+16*a) := by
      change |(y:ℂ).im| < _
      rw [Complex.ofReal_im,abs_zero]
      positivity
    change deriv (sectionAt (Jet.compose V f) α) y * Jet.eqn L (Jet.compose V f) y α = 0
    rw [hf.exactAt _ hy,mul_zero]

end Joint

end TwistBand
