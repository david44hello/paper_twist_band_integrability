-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodePath

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
open scoped ComplexConjugate

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

private lemma path_integrate_conj (E : Vec) :
    integrate (fun i => conj (E i)) = fun j => conj (integrate E j) := by
  funext j
  simp only [integrate, map_sum]

lemma path_gauge_conj (q : ℕ) (E : Vec) :
    gauge q (fun i => conj (E i)) = conj (gauge q E) := by
  unfold gauge total
  rw [path_integrate_conj E, path_integrate_conj (integrate E),
    map_div₀, map_natCast]

lemma path_nodes_conj (p : Problem) (y : ℂ) (D : Vec)
    (hv : ∀ z : ℂ, p.V (star z) = star (p.V z)) (j : ℕ) :
    p.nodes (conj y) (fun i => conj (D i)) j = conj (p.nodes y D j) := by
  have hv' : ∀ z : ℂ, p.V (conj z) = conj (p.V z) := hv
  unfold Problem.nodes Problem.val
  rw [← hv']
  simp only [Problem.arg, Problem.phase, path_gauge_conj, path_integrate_conj,
    map_add, map_sub, map_mul, map_natCast, Complex.conj_ofReal]

theorem conjugate_path {D : Vec} {y : ℂ} (hp : p.path y D)
    (gen : Generating F U Ω p.L) (hm : p.admissible Ω y D)
    (hv : ∀ z : ℂ, p.V (star z) = star (p.V z)) :
    p.path (star y) (fun j => star (D j)) := by
  change p.path (conj y) (fun j => conj (D j))
  intro j hj hjq
  have hn := path_nodes_conj p y D hv
  have h₁ := (euler_partial_laws gen (hm j hjq)).2.1
  have h₂ := (euler_partial_laws gen (hm (j-1) (by omega))).2.2
  have hprev : j - 1 + 1 = j := by omega
  rw [hprev] at h₂
  rw [hn j, hn (j+1), hn (j-1), h₁, h₂]
  rw [← map_add, hp j hj hjq, map_zero]

end Node

end TwistBand
