-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Centered
public import TwistBand.NodePos
public import TwistBand.NodeSystem
public import TwistBand.NodeAnalytic
public import TwistBand.NodeArg
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

private lemma update_strip_mono {s t : ℝ} {x : ℂ}
    (hx : x ∈ strip s) (hst : s ≤ t) : x ∈ strip t :=
  le_trans (show |x.im| ≤ s from hx) hst

private lemma update_edge_analytic {G : ComplexPlane → ℂ}
    {z : ℂ} {X T : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G Ω)
    (hX : AnalyticAt ℂ X z) (hT : AnalyticAt ℂ T z)
    (hm : (X z, T z) ∈ Ω) :
    AnalyticAt ℂ (fun w => G (X w, T w)) z := by
  have hp : AnalyticAt ℂ (fun w => (X w, T w)) z := by
    first
    | exact hX.prodMk hT
    | exact hX.prod hT
  exact (hG _ hm).comp (f := fun w => (X w, T w)) hp

theorem update_analytic (h : Bounds p Ω r d M) (gen : Generating F U Ω p.L)
    {z : ℂ} {Y : ℂ → ℂ} {W : ℂ → Vec}
    (hY : AnalyticAt ℂ Y z) (hw : ∀ j, AnalyticAt ℂ (fun w => W w j) z)
    (hy : Y z ∈ strip r) (hu : 0 ≤ u) (hfit : p.q*u ≤ d/4) (hs : size p.q (W z) u) :
    ∀ j, AnalyticAt ℂ (fun w => p.update (Y w) (W w) j) z := by
  have hshift := shifted_nodes h hy hu hfit hs
  have harg := analytic_nodes (W := W) hY hw p
  have hmem6 (j : ℕ) (hj : j ≤ p.q) :
      p.arg (Y z) (W z) j ∈ strip (r+6*d) :=
    update_strip_mono (hshift.1 j hj) (by linarith only [h.hd])
  have hlift (j : ℕ) (hj : j ≤ p.q) :
      AnalyticAt ℂ p.V (p.arg (Y z) (W z) j) :=
    h.lift _ (update_strip_mono (hshift.1 j hj) (by linarith only [h.hd]))
  have hval (j : ℕ) (hj : j ≤ p.q) :
      AnalyticAt ℂ (fun w => p.val (Y w) (W w) j) z := by
    exact (hlift j hj).comp
      (f := fun w => p.arg (Y w) (W w) j) (harg j)
  have hbase (j : ℕ) :
      AnalyticAt ℂ (fun w => p.base (Y w) j) z := by
    have hm : p.phase (Y z) j ∈ strip (r+6*d) := by
      have hy' : |(Y z).im| ≤ r+6*d := by
        have hy0 : |(Y z).im| ≤ r := hy
        linarith only [hy0, h.hd]
      simpa [strip, Problem.phase, Complex.mul_im] using hy'
    have hp : AnalyticAt ℂ (fun w => p.phase (Y w) j) z := by
      exact hY.add (show AnalyticAt ℂ
        (fun _ : ℂ => (j : ℂ) * (p.t : ℂ)) z from analyticAt_const)
    exact (h.coef.1 _ hm).comp (f := fun w => p.phase (Y w) j) hp
  have hused (j : ℕ) (hj : j ≤ p.q) :
      AnalyticAt ℂ (fun w => p.used (Y w) (W w) j) z := by
    have hA := (h.flux.1 _ (hmem6 j hj)).comp
      (f := fun w => p.arg (Y w) (W w) j) (harg j)
    have ha := (h.coef.1 _ (hmem6 j hj)).comp
      (f := fun w => p.arg (Y w) (W w) j) (harg j)
    exact hA.add (ha.mul (hw j))
  have hreg : edgeReg Ω p.L :=
    ⟨gen.holomorphic, fun x hx => (gen.periodic x hx).2.2⟩
  have hedge (G : ComplexPlane → ℂ) (hG : AnalyticOnNhd ℂ G Ω)
      (j : ℕ) (hj : j < p.q) :
      AnalyticAt ℂ (fun w =>
        G (p.val (Y w) (W w) j, p.val (Y w) (W w) (j+1))) z := by
    exact update_edge_analytic hG (hval j hj.le) (hval (j+1) hj)
      (hshift.2 j hj).2.2
  obtain ⟨_, h0, hne⟩ := Chain.denom h.hq h.hm (base_positive h hy)
  refine Chain.solve_analytic (q := p.q) (z := z)
    (a := fun w => p.base (Y w))
    (B := fun w => p.flux (Y w) (W w))
    (F := fun w => p.force (Y w) (W w))
    h0 hne (fun j _ => hbase j) ?_ ?_
  · intro j hj
    exact (hused j hj.le).sub ((hbase j).mul (hw j))
  · intro j hj
    cases j with
    | zero =>
      simp only [Problem.force, if_true]
      exact analyticAt_const
    | succ i =>
      have hi : i < p.q := lt_trans (Nat.lt_succ_self i) hj
      have hslope := (hlift (i+1) hj.le).deriv.comp
        (f := fun w => p.arg (Y w) (W w) (i+1)) (harg (i+1))
      have hfirst := hedge (edgeD₁ p.L) (edge_reg_first gen hreg).1 (i+1) hj
      have hsecond := hedge (edgeD₂ p.L) (edge_reg_second gen hreg).1 i hi
      have hres : AnalyticAt ℂ
          (fun w => p.residual (Y w) (W w) (i+1)) z := by
        exact hslope.mul (hfirst.add hsecond)
      simp only [Problem.force, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
      exact hres.sub ((hused (i+1) hj.le).sub (hused i hi.le))

end Node

end TwistBand
