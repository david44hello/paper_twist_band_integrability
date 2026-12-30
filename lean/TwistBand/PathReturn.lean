-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PathClosure
public import TwistBand.PathConjugate
public import TwistBand.PathReal
public import TwistBand.PathEnds
public import TwistBand.PathInt
public import TwistBand.PathPeriodic
public import TwistBand.PathShift
public import TwistBand.CenterRotate
public import TwistBand.CenterOffsets
public import TwistBand.CenterNode

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain
open scoped ComplexConjugate

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
  {p : Problem} {y : ℂ} {D : Vec} {r u : ℝ} {W : ℂ → Vec}

theorem paths_conj (h : Paths p Ω r u W)
    (gen : Generating F U Ω p.L) (hv : ∀ z : ℂ, p.V (star z) = star (p.V z))
    (hy : y ∈ openStrip r) : W (conj y) = fun j => conj (W y j) := by
  obtain ⟨hf,hs,had,hp⟩ := h.good _ hy
  obtain ⟨hf',hs'⟩ := conjugate_vector hf hs
  exact (h.unique _ (by simpa [openStrip] using hy : conj y ∈ openStrip r)
    _ hf' hs' (conjugate_path hp gen had hv)).symm

theorem paths_real (h : Paths p Ω r u W)
    (gen : Generating F U Ω p.L) (hv : ∀ z : ℂ, p.V (star z) = star (p.V z))
    (x : ℝ) : p.real_nodes x (W x) := by
  have hx : (x:ℂ) ∈ openStrip r := by simpa [openStrip] using h.hr
  have hcon := paths_conj h gen hv hx
  intro j _
  have he := path_nodes_conj p x (W x) hv j
  rw [← hcon,Complex.conj_ofReal] at he
  have him := congrArg Complex.im he
  simp only [Complex.conj_im] at him
  exact Complex.ext (by simp) (by rw [Complex.ofReal_im]; linarith)

private lemma real_parts {x X : ℂ} (gen : Generating F U Ω p.L)
    (hm : (x,X) ∈ Ω) (hx : (x.re:ℂ) = x) (hX : (X.re:ℂ) = X) :
    (L₁ p.L x X).im = 0 ∧ (L₂ p.L x X).im = 0 := by
  have hx' : conj x = x := by nth_rw 1 [← hx]; rw [Complex.conj_ofReal,hx]
  have hX' : conj X = X := by nth_rw 1 [← hX]; rw [Complex.conj_ofReal,hX]
  obtain ⟨ha,hb⟩ := (euler_partial_laws gen hm).2
  rw [hx',hX'] at ha hb
  have hm1 := congrArg Complex.im ha
  have hm2 := congrArg Complex.im hb
  simp only [Complex.conj_im] at hm1 hm2
  constructor <;> linarith

/-- The closing stationarity equation follows from invariance and periodicity
of the particular graph on which this chain starts. -/
theorem path_closes {γ : ℝ → ℝ → ℝ} {J : Set ℝ}
    (gen : Generating F U Ω p.L) (leaves : ∀ c ∈ J, InvariantGraph F (γ c))
    (hq : 0 < p.q) (ht : ∃ i : ℤ, IsCoprime i (p.q:ℤ) ∧ p.t = Disk.center p.q i)
    (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period)
    (hf : fixed p.q D) (had : p.admissible Ω y D) (hp : p.path y D)
    (hr : p.real_nodes y D) (hs : p.start_in γ J y D) :
    p.closes y D := by
  obtain ⟨c,hc,hstart⟩ := hs
  have hg := leaves c hc
  have hh := closed_momentum gen hg hq hp had hr hstart (p.q-1) (by omega)
  have hend := endpoints hv ht hq hf y
  obtain ⟨i,_,hi⟩ := ht
  have hq' : (p.q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have shift : (p.q:ℂ)*(p.t:ℂ) = i*(period:ℂ) := by
    rw [hi,Disk.center]
    push_cast
    rw [mul_comm,div_mul_cancel₀ _ hq']
  have hfirst := (simultaneous_period gen (had 0 hq) i).2
  rw [← shift, ← hend] at hfirst
  have hy : (p.nodes y D p.q).re = (p.nodes y D 0).re + i • period := by
    rw [hend,shift,zsmul_eq_mul]
    simp [Complex.mul_re]
  have hl := had (p.q-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ p.q by omega)] at hh hl
  have hlast := (real_parts gen hl (hr _ (by omega)) (hr _ le_rfl)).2
  have hfront := (real_parts gen (had 0 hq) (hr _ (by omega)) (hr _ hq)).1
  have hbase : γ c (p.nodes y D p.q).re = γ c (p.nodes y D 0).re := by
    rw [hy]; exact hg.2.1.zsmul i _
  rw [hbase,hstart] at hh
  unfold Problem.closes
  rw [hfirst]
  apply Complex.ext
  · rw [Complex.add_re,Complex.zero_re,hh,neg_add_cancel]
  · rw [Complex.add_im,Complex.zero_im,hfront,hlast,add_zero]

theorem path_rotates (h : Paths p Ω r u W)
    (ht : ∃ i : ℤ, IsCoprime i (p.q:ℤ) ∧ p.t = Disk.center p.q i)
    (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period)
    (hy : y ∈ openStrip r) (hc : p.closes y (W y)) :
    W (y+p.t) = rotate p.q (W y) := by
  obtain ⟨hf,hs,_,hp⟩ := h.good _ hy
  obtain ⟨hf',hs'⟩ := rotate_fixed h.hq hf hs
  have hshift := node_shift p y (W y) (shifted_offset h.hq hf)
  have hy' : y+(p.t:ℂ) ∈ openStrip r := by simpa [openStrip] using hy
  refine (h.unique _ hy' _ hf' hs' (shifted_path hp hc hshift ?_)).symm
  rw [endpoints hv ht h.hq hf' _,hshift 0 h.hq]

end Node

end TwistBand
