-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.Extension
public import TwistBand.EulerMean
public import TwistBand.EulerStrip
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Cutoff Division
open scoped ComplexConjugate

private lemma orbit_reflect_deriv {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g (conj x))
    (he : ∀ᶠ t in 𝓝 x, g (conj t) = conj (f t)) :
    deriv g (conj x) = conj (deriv f x) := by
  have hc : Continuous (fun z : ℂ => conj z) := continuous_star
  have ht : Tendsto (fun z : ℂ => conj z) (𝓝[≠] x) (𝓝[≠] (conj x)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(hc.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    have hn : ∀ᶠ z in 𝓝[≠] x, z ≠ x := self_mem_nhdsWithin
    filter_upwards [hn] with z hz
    change conj z ≠ conj x
    intro h
    apply hz
    simpa using congrArg (fun w : ℂ => conj w) h
  have tg := (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).comp ht
  have tf := (hc.tendsto (deriv f x)).comp
    (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt)
  have hx : g (conj x) = conj (f x) := he.self_of_nhds
  have he' : ∀ᶠ t in 𝓝[≠] x, g (conj t) = conj (f t) :=
    he.filter_mono nhdsWithin_le_nhds
  apply tendsto_nhds_unique tg
  refine tf.congr' ?_
  filter_upwards [he'] with t hte
  change conj (slope f x t) = slope g (conj x) (conj t)
  simp only [slope_def_field, hte, hx, map_div₀, map_sub]

private lemma orbit_slice_diff {L : ComplexPlane → ℂ} {x X : ℂ}
    (ha : AnalyticAt ℂ L (x,X)) :
    DifferentiableAt ℂ (fun a : ℂ => L (a,X)) x ∧
    DifferentiableAt ℂ (fun b : ℂ => L (x,b)) X := by
  have h₁ : DifferentiableAt ℂ (fun a : ℂ => (a,X)) x := by
    fun_prop
  have h₂ : DifferentiableAt ℂ (fun b : ℂ => (x,b)) X := by
    fun_prop
  exact ⟨ha.differentiableAt.comp x h₁, ha.differentiableAt.comp X h₂⟩

private lemma orbit_partial_conj {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (h : Generating F U Ω L) {x X : ℂ} (hp : (x,X) ∈ Ω) :
    L₁ L (conj x) (conj X) = conj (L₁ L x X) ∧
    L₂ L (conj x) (conj X) = conj (L₂ L x X) := by
  have hs : (conj x, conj X) ∈ Ω := (h.symmetric (x,X) hp).1
  have hd := orbit_slice_diff (h.holomorphic (x,X) hp)
  have hd' := orbit_slice_diff (h.holomorphic (conj x, conj X) hs)
  have hn : ∀ᶠ p : ComplexPlane in 𝓝 (x,X), p ∈ Ω :=
    h.op.mem_nhds hp
  constructor
  · unfold L₁
    refine orbit_reflect_deriv hd.1 hd'.1 ?_
    have ht : Continuous (fun a : ℂ => (a,X)) := by fun_prop
    filter_upwards [(ht.tendsto x).eventually hn] with a ha
    exact (h.symmetric (a,X) ha).2
  · unfold L₂
    refine orbit_reflect_deriv hd.2 hd'.2 ?_
    have ht : Continuous (fun b : ℂ => (x,b)) := by fun_prop
    filter_upwards [(ht.tendsto X).eventually hn] with b hb
    exact (h.symmetric (x,b) hb).2

private lemma orbit_analytic_comp {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {g : E → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun y => g (f y)) z := by
  first
  | exact hg.comp hf
  | exact hg.comp z hf

private lemma orbit_analytic_pair {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun y => (f y, g y)) z := by
  first
  | exact hf.prodMk hg
  | exact hf.prod hg

private lemma orbit_lift_period_deriv {s : ℝ} {V : Fn}
    (hc : LiftOn s V) {z : ℂ} (hz : z ∈ strip s) :
    deriv V (z+period) = deriv V z := by
  have hp : z + period ∈ strip s := by
    simpa [strip] using hz
  have ht := Phase.hasDerivAt_shift (period : ℂ) V z
    (hc.an (z+period) hp).differentiableAt
  have he : Phase.shift (period : ℂ) V = fun w => V w + period :=
    funext hc.period_eq
  rw [he] at ht
  exact ht.unique
    ((hc.an z hz).differentiableAt.hasDerivAt.add_const (period : ℂ))

private lemma orbit_lift_conj_deriv {s : ℝ} {V : Fn}
    (hc : LiftOn s V) {z : ℂ} (hz : |z.im| < s) :
    deriv V (conj z) = conj (deriv V z) := by
  have hz' : z ∈ strip s := hz.le
  have hs : conj z ∈ strip s := by
    simpa [strip] using hz'
  refine orbit_reflect_deriv (hc.an z hz').differentiableAt
    (hc.an (conj z) hs).differentiableAt ?_
  have ho : IsOpen {w : ℂ | |w.im| < s} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  have hn : ∀ᶠ w : ℂ in 𝓝 z, |w.im| < s :=
    ho.mem_nhds (show z ∈ {w : ℂ | |w.im| < s} from hz)
  filter_upwards [hn] with w hw
  exact hc.real w hw.le

private lemma orbit_lift_generated_strip {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {V : Fn}
    {α s b : ℝ} (h : Generating F U Ω L)
    (hb : b < s) (hc : LiftOn s V) (hfit : fits Ω V α s) :
    AnalyticOnNhd ℂ (euler L V α) (strip b) ∧
    (∀ z ∈ strip b, euler L V α (z+period) = euler L V α z) ∧
    ∀ z ∈ strip b, euler L V α (conj z) = conj (euler L V α z) := by
  have hL : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp => (h.periodic p hp).2.2⟩
  have h₁ := edge_reg_first h hL
  have h₂ := edge_reg_second h hL
  have hdata : ∀ z ∈ strip b,
      |z.im| < s ∧ z ∈ strip s ∧
      z + α ∈ strip s ∧ z - α ∈ strip s ∧
      (V z, V (z+α)) ∈ Ω ∧ (V (z-α), V z) ∈ Ω := by
    intro z hz
    have hlt : |z.im| < s :=
      lt_of_le_of_lt (show |z.im| ≤ b from hz) hb
    have hz' : z ∈ strip s := hlt.le
    have hp : z + α ∈ strip s := by
      simpa [strip] using hz'
    have hm : z - α ∈ strip s := by
      simpa [strip] using hz'
    refine ⟨hlt, hz', hp, hm, hfit z hz', ?_⟩
    simpa only [sub_add_cancel] using hfit (z-α) hm
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, hz', hp, hm, hout, hin⟩ := hdata z hz
    have hv := hc.an z hz'
    have hi : AnalyticAt ℂ (fun y : ℂ => y) z := analyticAt_id
    have ha : AnalyticAt ℂ (fun _ : ℂ => (α : ℂ)) z := analyticAt_const
    have hvp : AnalyticAt ℂ (fun y : ℂ => V (y+α)) z :=
      orbit_analytic_comp (hi.add ha) (hc.an (z+α) hp)
    have hvm : AnalyticAt ℂ (fun y : ℂ => V (y-α)) z :=
      orbit_analytic_comp (hi.sub ha) (hc.an (z-α) hm)
    have hf : AnalyticAt ℂ (fun y : ℂ => L₁ L (V y) (V (y+α))) z :=
      orbit_analytic_comp (orbit_analytic_pair hv hvp)
        (h₁.1 (V z, V (z+α)) hout)
    have hg : AnalyticAt ℂ (fun y : ℂ => L₂ L (V (y-α)) (V y)) z :=
      orbit_analytic_comp (orbit_analytic_pair hvm hv)
        (h₂.1 (V (z-α), V z) hin)
    exact hv.deriv.mul (hf.add hg)
  · intro z hz
    obtain ⟨_, hz', _, _, hout, hin⟩ := hdata z hz
    have hf : L₁ L (V z + period) (V (z+α) + period) =
        L₁ L (V z) (V (z+α)) :=
      h₁.2 (V z, V (z+α)) hout
    have hg : L₂ L (V (z-α) + period) (V z + period) =
        L₂ L (V (z-α)) (V z) :=
      h₂.2 (V (z-α), V z) hin
    have ep : z + period + α = z + α + period := by abel
    have em : z + period - α = z - α + period := by abel
    unfold euler
    rw [orbit_lift_period_deriv hc hz', ep, em, hc.period_eq z,
      hc.period_eq (z+α), hc.period_eq (z-α), hf, hg]
  · intro z hz
    obtain ⟨hlt, hz', hp, hm, hout, hin⟩ := hdata z hz
    have hf := (orbit_partial_conj h hout).1
    have hg := (orbit_partial_conj h hin).2
    have ep : conj z + (α : ℂ) = conj (z + α) := by simp
    have em : conj z - (α : ℂ) = conj (z - α) := by simp
    unfold euler
    rw [orbit_lift_conj_deriv hc hlt, ep, em, hc.real z hz',
      hc.real (z+α) hp, hc.real (z-α) hm, hf, hg, map_mul, map_add]

theorem lift_euler_strip {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {V : Fn} {α r d : ℝ} (h : Generating F U Ω L)
    (hr : 0 < r) (hd : 0 < d) (hc : LiftOn (r+d) V) (hfit : fits Ω V α (r+d)) :
    StripFunction r (localize (r+d/2) (euler L V α)) := by
  have hsmall : r + d/2 < r + d := by linarith
  have hlarge : r < r + d/2 := by linarith
  obtain ⟨ha, hp, hs⟩ := orbit_lift_generated_strip h hsmall hc hfit
  exact localize_strip hlarge ha hp hs

end TwistBand
