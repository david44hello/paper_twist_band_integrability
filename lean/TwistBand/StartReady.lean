-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StartTiny
public import TwistBand.StartRescale
public import TwistBand.StartNear
public import TwistBand.StartSmooth
public import TwistBand.StartShift
public import TwistBand.StartSizes
public import TwistBand.StartDefect
public import TwistBand.StartWidths
public import TwistBand.StartShape
public import TwistBand.StartFit
public import TwistBand.StartRows
public import TwistBand.StartRaw
public import TwistBand.StartForward
public import TwistBand.StartBackward
public import TwistBand.StripInversionData
public import TwistBand.JointTraceCoefficient
public import TwistBand.RotationStart
public import TwistBand.BasicShrink

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Joint Division

variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e C ε δ : ℝ}

def Target (L : ComplexPlane → ℂ) (V Z : Fn) (α C S e ε : ℝ) : Prop :=
  ∀ t : ℂ, ‖t - (α:ℂ)‖ ≤ S^2*e/16 → ∀ y ∈ strip (S/4),
    ‖coeff L V α y * (1 + Phase.delta t Z y) - C‖ ≤ ε

theorem prepare_disk {u γ : ℝ → ℝ} (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hc : Continuous (successor F γ)) (hl : Lift (successor F γ)) (hu : PositiveSpeed u)
    (hv : BaseConjugacy (successor F γ) α u) (hi : Irrational (α/period))
    (sm : Smoothing L u α) (hd : 0 < δ) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ S in 𝓝[>] (0:ℝ), ∃ M B C : ℝ, ∃ V A R Z : Fn,
      Prepared L Ω V A R Z α M B S e ∧
      Target L V Z α C S e ε ∧ close u α (S/4) (S^2*e/16) δ (lift V Z α) ∧
      (1+(2*(cost M B)^2+cost M B)) * e ≤ ε/2 ∧
      (1+(3*(cost M B)^4+(cost M B)^3+3*(cost M B)^2))*Real.sqrt e ≤ ε := by
  obtain ⟨M,d,hM,hd',stable⟩ := stable_domain h he hc hl hu hv
  obtain ⟨hac,hap,hpos,_⟩ := coeff_trace_laws h he hv hu
  obtain ⟨C,B,r,hB,hr,Z,hZ,hper,hreal,hb,hz⟩ :=
    normalize_coefficient hi hac hap hpos (show 0 < ε/3 by positivity)
  obtain ⟨e,h0,hfit,h1,h2⟩ := choose_error hM hB hε
  have hBp := zero_lt_one.trans_le hB
  have hMp := zero_lt_one.trans_le hM
  obtain ⟨b,hb',hnear⟩ := coefficient_near h he hc hl hu hv
    (ε/(3*(1+2*B))) (by positivity)
  let a := min (δ/2) (min d b)
  have ha : 0 < a := by unfold a; positivity
  have ev (x : ℝ) (hx : 0 < x) : ∀ᶠ y in 𝓝[>] (0:ℝ), y < x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)
  refine ⟨e,h0,?_⟩
  filter_upwards [smooth_pair sm ha h0, self_mem_nhdsWithin,
    ev 1 zero_lt_one, ev (M⁻¹) (by positivity), ev r hr,
    ev (ε/3/(M*B)) (by positivity), ev (δ/2/(10*M*B)) (by positivity)] with
    S hsm hS hs1 hmargin hr' ht ht'
  obtain ⟨V,A,R,hp,hn⟩ := hsm
  have weaken (x : ℝ) (hax : a ≤ x) : Fixed.near u S x V :=
    fun z hz => ⟨(hn z hz).1.trans hax,(hn z hz).2.trans hax⟩
  have ready : Prepared L Ω V A R Z α M B S e :=
    ⟨hS,hs1.le,h0,hM,hB,hmargin.le,hfit,hp,
      stable S V (weaken d ((min_le_right _ _).trans (min_le_left _ _))),hZ,hper,hreal,hb⟩
  have sm1 : M*B*S ≤ ε/3 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < M*B)).mp ht).le
  have sm2 : 10*M*B*S ≤ δ/2 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 10*M*B)).mp ht').le
  refine ⟨M,B,C,V,A,R,Z,ready,?_,near_lift ready (weaken _ (min_le_left _ _)) sm2,h1,h2⟩
  intro t htd
  apply shifted_coefficient (a:=fun y => deriv u y * deriv u (y+α) * Row.r₁₂ L (u y,u (y+α))) ready hε _ (hnear S V
    (weaken b ((min_le_right _ _).trans (min_le_right _ _)))) sm1 htd
  exact fun y hy => hz y (le_trans hy hr'.le)

/-- Both weighted row bounds at the transported phase. -/
theorem transport_bounds (gen : Generating F U Ω L) (h : Prepared L Ω V A R Z α M B S e)
    (hε : 0 < ε) (target : Target L V Z α C S e ε)
    (h1 : (1+(2*(cost M B)^2+cost M B)) * e ≤ ε/2)
    (h2 : (1+(3*(cost M B)^4+(cost M B)^3+3*(cost M B)^2))*Real.sqrt e ≤ ε)
    (t : ℂ) (ht : ‖t-(α:ℂ)‖ ≤ S^2*e/16) (v : ℝ) (hv : |v| ≤ S/4) :
    Phase.LTwo (Phase.horizontalRow v) (sectionAt (transport L V A Z α C) t) ((S*Real.sqrt e)^2*ε) ∧
    Phase.LOne (Phase.horizontalRow v)
      (sectionAt (defect L (lift V Z α) (transport L V A Z α C)) t) ((S*Real.sqrt e)^3*ε) := by
  have hm := phase_moves h ht
  have han := (weight_analytic gen h.hm h.lift.lift h.bounds).1
  have hp := start_rows h hm han
    (fun y hy => ⟨start_forward gen h hm y hy,start_backward gen h hm y hy⟩) hv
  obtain ⟨hx,hy⟩ := start_bounds h hm hε hv hp (target t ht) h1 h2
  refine ⟨hx,hy.mono ?_⟩
  filter_upwards [horizontal_support hv] with y hz
  exact (congrArg (fun x : ℂ => ‖x‖) (start_defect (C:=C) h hm hz)).le

end Origin

end TwistBand
