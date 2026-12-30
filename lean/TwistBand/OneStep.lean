-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.AssembleRow
public import TwistBand.Balance
public import TwistBand.FixedTaylorF
public import TwistBand.FixedTaylorB
public import TwistBand.CauchyRemainder
public import TwistBand.MoveBounds
public import TwistBand.XYSizes
public import TwistBand.Update
public import TwistBand.UpdatePairHol
public import TwistBand.OrbitEuler
public import TwistBand.OrbitHol
public import TwistBand.CorrFits
public import TwistBand.NextPair
public import TwistBand.StripInversionData
public import TwistBand.Loop

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Fixed
open Division

theorem fixed_basic_step {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ}
    {Ω : Set ComplexPlane} {α M s C : ℝ} {B : ℕ}
    (h : Generating F U Ω L) (hM : 1 ≤ M) (hC : 1 ≤ C) (hs : 0 < s) (hs1 : s ≤ 1)
    (hinv : InversionScale α s C B) :
    basicStep L Ω α M s C B := by
  intro r η e hr hη hη1 hm he k hk hke V A R hp hb
  have hd := mul_pos hη hs
  have hd' := add_pos hr hd
  obtain ⟨ha,hper,hsym⟩ := weight_analytic h hM hp.lift hb
  obtain ⟨w,hw⟩ := choose_correction hr hη hη1 hs he hM hC hinv hp hb ha hper hsym
  have ready : Prepared L Ω α r s η M k e V A R w :=
    ⟨hr,hs,hs1,he,hk,hM,hη,hη1,hm,hke,hp,hb,hw⟩
  let p := make L α V A R w
  have hf := phase_taylor_forward h ready disk_remainder
  have hg := phase_taylor_backward h ready disk_remainder
  have rows (v : ℝ) (hv : |v| ≤ r+η*s) :=
    build_rows ready hv ha (fun y hy => ⟨hf y hy,hg y hy⟩)
  obtain ⟨hl,hchange⟩ := correction_changes hr hs he hk hM hη hη1
    (show k*e ≤ η/4 by linarith) hp.lift hb hw
  have fit := next_fits ready
  let E := localize (r+η*s/2) (euler L p.W α)
  let X := localize (r+η*s) p.X
  have heq : EqOn E (euler L p.W α) (strip r) :=
    fun _ hz => localize_eq _ (le_trans hz (show r ≤ r + η*s/2 by linarith))
  have hX : EqOn X p.X (strip r) :=
    fun _ hz => localize_eq _ (le_trans hz (le_add_of_nonneg_right hd.le))
  have hE : StripFunction r E := lift_euler_strip h hr hd hl fit
  have hZ : MeanZero E := by
    unfold E MeanZero
    simp only [localize_real (show 0 ≤ r+η*s/2 by positivity)]
    exact lift_euler_zero h hd' hl fit
  have hx : StripFunction r X := update_flux_holomorphic ready ha hper hsym
  have hxy (z : ℂ) (hz : z ∈ strip r) : E z = backward X α z + p.Y z := by
    have hz' : z-α ∈ strip r := by simpa [strip] using hz
    rw [heq hz]
    change euler L (make L α V A R w).W α z = _
    rw [exact_pair_update ready z (le_trans hz (le_add_of_nonneg_right hd.le))]
    unfold backward
    rw [hX hz, hX hz']
  obtain ⟨Y,hy,hy0,hy',idE⟩ := next_residue hr hd hE hZ hx hxy
  obtain ⟨bx,by'⟩ := updated_sizes ready rows hx hy hX hy'
  have hl' : LiftOn r p.W :=
    ⟨fun z hz => hl.an z (le_trans hz (le_add_of_nonneg_right hd.le)), hl.period_eq,
      fun z hz => hl.real z (le_trans hz (le_add_of_nonneg_right hd.le))⟩
  refine ⟨p.W,X,Y,⟨hl',hx,hy,hy0,fun z hz => (heq hz).symm.trans (idE z hz),bx,by'⟩,?_,?_⟩
  · exact fun z hz => hchange.value z (le_trans hz (le_add_of_nonneg_right hd.le))
  · exact fun z hz => hchange.slope z (le_trans hz (le_add_of_nonneg_right hd.le))

end Fixed

end TwistBand
