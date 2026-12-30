-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TakeSample
public import TwistBand.UseGeometry

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Charges Division Testing
variable {α d D r r' r₀ M η a τ s e : ℝ} {A R V : Trial} {K Q : ℕ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}

theorem all_samples (gen : Generating F U Ω L)
    (leaves : ∀ c ∈ S, InvariantGraph F (γ c))
    (h : Patch L Ω γ S V α r' D a M) (he : Errors L α r' D s e V A R)
    (hQ : 0 < Q) (hη : 0 < η) (hη' : η ≤ 1) (hK : (K:ℝ)*η^3 ≤ 1)
    (hs : s = 1/(Q:ℝ)) (he0 : 0 < e) (ha : a = η*s) (ht : τ = 2*η*s^2)
    (hda : τ ≤ η^3*s) (hba : η^3*s ≤ a) (hr : 0 < r) (hdom : r+40*a ≤ r')
    (hd : τ+d ≤ D) (hta : τ ≤ a/16) (h₀ : r ≤ r₀)
    (h1 : (node M η⁻¹)^2*(e*(η⁻¹)^9) ≤ 1)
    (h2 : 32*node M η⁻¹*(e*(η⁻¹)^9) ≤ 1)
    (htiny : localK M η⁻¹ K*s*e ≤ a/16) :
    adequate A R (cut r₀ (coeffAt L V)) α d r τ M η s e K Q := by
  intro q i hq hu hq' hi hcen
  have hs0 : 0 < s := by rw [hs]; positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  have ht0 : 0 < τ := by rw [ht]; positivity
  have hs' : a ≤ s := by rw [ha]; exact mul_le_of_le_one_left hs0.le hη'
  have hlocal : τ+|Disk.center q i-α| ≤ D := by linarith
  have patch := patch_restrict h le_rfl hlocal le_rfl
  have data := errors_restrict he le_rfl hlocal
  have hraw := (analytic_weight gen patch ha0.le ht0.le
    (by linarith : r+32*a+τ < r')).1
  obtain ⟨f,hf⟩ := local_correction gen leaves hQ hq hu hq' hi rfl hη hη' hK hs he0 ha ht
    hda hba hr hdom patch data hraw h1 h2
  have hk := (local_facts h.size ((one_le_inv₀ hη).mpr hη') K).2.1
  have htst := sample_from_local gen patch data (hraw.shrink (by linarith) le_rfl)
    hr ht0 hta ha0 hs' he0 hk htiny (by linarith) h₀ hf
  dsimp only at htst
  rw [ha,phase_scale hs0] at htst
  obtain ⟨G,X,Y,E,hres⟩ := htst
  exact ⟨G,X,Y,E,f,hres⟩

end Joint

end TwistBand
