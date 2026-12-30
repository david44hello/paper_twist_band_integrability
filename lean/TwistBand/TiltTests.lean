-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltNodes
public import TwistBand.PlanNode
public import TwistBand.PricePeriod

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Division Projected Price
variable {r d α δ M P e : ℝ} {V : Trial} {N : ℕ}
    {γ : ℝ → ℝ → ℝ} {S : Set ℝ}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}

theorem error_bound {r' d' : ℝ} (h : Joint.small L α r d e V)
    (hr : r' ≤ r) (hd : d' ≤ d) : bounded α r' d' 1 (Jet.E L V) e := by
  intro z hz
  have ht : |z.1.im| + |z.2.im| ≤ r := by simpa using hz.1.trans hr
  exact h z ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans ht,hz.2.trans hd⟩ ht

/-- Only the local disk is shrunk by a denominator-dependent factor.
The common loss on the original family is independent of the number
of rational centers being tested. -/
theorem test_data (gen : Generating F U Ω L)
    (leaves : ∀ c ∈ S, InvariantGraph F (γ c)) (h : Patch L Ω γ S V α r d δ M)
    (he : Joint.small L α r d e V) (hε : 0 < e)
    (hr : 8*d < r) (hd : 1000*δ < d) (hδ : 0 < δ) (hd1 : d ≤ 1)
    (hP : 2 ≤ P) (hN : (N:ℝ) ≤ P) (hδP : δ⁻¹ ≤ P)
    (h1 : (point M P)^2*(e*P^6) ≤ 1)
    (h2 : 32*point M P*(e*P^6) ≤ 1)
    (htiny : step M P*radius P*(e*P^6) ≤ radius P/16) :
    Tests L V α (r-8*δ) (d-4*δ) (disk P)
      (second M P*e^2) (third M P*e^2) (flux M P*e) N := by
  intro q i hq hu hi hcen
  let a := Disk.center q i
  let b := radius P
  let τ := disk P
  have hdt : 0 < d := by linarith
  have hp := h.size
  have hk := (positive_costs hp hP 0).2.1
  have hb := narrow_radius hδ hd hd1 hδP
  obtain ⟨hb0,hb',ht0,htb,hval⟩ := local_fit (e:=e) hP hδ hδP
  have hrad : τ+|a-α| ≤ d := by unfold a τ; linarith only [hcen,htb,hb,hδ]
  have hsub : τ+|a-α| ≤ d-δ := by unfold a τ; linarith only [hcen,htb,hb,hδ]
  have p : Patch L Ω γ S V a (r-3*δ) τ b M :=
    patch_restrict h (by linarith) hrad hb'
  have reg := euler_regular gen h hδ.le hdt.le (sub_lt_self r hδ)
  have hzero := euler_means gen h hδ.le hdt (by linarith)
  have herr := error_bound he (sub_le_self r hδ.le) le_rfl
  have hw : 0 < r-8*δ := by linarith only [hr,hd,hδ]
  have hr3 : 0 < r-3*δ := by linarith
  have hrτ : r-2*δ+τ ≤ r-δ := by unfold τ; linarith only [hδ,hb,htb]
  obtain ⟨pair,agree⟩ := local_errors (a:=a) (h.lift.shrink (sub_le_self r hδ.le) le_rfl)
    hzero reg herr hval.symm hr3 (by linarith : r-3*δ < r-2*δ) hrτ hrad ht0.le
  have h40 : r-8*δ+40*b ≤ r-3*δ := by unfold b; linarith only [hδ,hb]
  have h32 : r-8*δ+32*b+τ < r-3*δ := by unfold b τ; linarith only [hδ,hb,htb]
  have hc := (analytic_weight gen p hb0.le ht0.le h32).1
  have hq' : (q:ℝ) ≤ P := (by exact_mod_cast hu : (q:ℝ) ≤ N).trans hN
  obtain ⟨f,hf⟩ := correction_at gen leaves hq hi (show a = Disk.center q i from rfl) hq' hP hw hε
    rfl rfl h40 p pair hc h1 h2
  have hpe : 0 < e*P^6 := by positivity
  have sm := sample_from_local gen p pair (hc.shrink (by unfold b; linarith) le_rfl) hw
    ht0 htb hb0 le_rfl hpe hk htiny (by unfold b; linarith) (le_refl (r-8*δ)) hf
  obtain ⟨hX,hY,hG⟩ := local_scale hP M e
  dsimp only at sm
  rw [hX,hY,hG] at sm
  obtain ⟨G,X,Y,E,sample⟩ := sm
  refine ⟨cut (r-2*δ) (Jet.E L V),cut (r-8*δ) (coeffAt L V),G,X,Y,E,f,sample,
    pair.residue.shrink (by linarith) le_rfl,fun z hz => agree z ⟨hz.1.trans (by linarith),hz.2⟩,?_⟩
  intro y hy
  exact localize_eq _ hy

end Tilt

end TwistBand
