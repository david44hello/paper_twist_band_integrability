-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RealBranch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Branch

theorem patch_extension {A : Set Plane} {f : Plane → ℝ}
    (hc : ∀ x ∈ A, ∃ P : Patch A f, P.x = x)
    (ha : ∀ (P Q : Patch A f) z, z ∈ P.set → z ∈ Q.set → P.L z = Q.L z)
    (hs : ∀ (P : Patch A f) z, z ∈ P.set →
      (∃ Q : Patch A f, shift z ∈ Q.set ∧ Q.L (shift z) = P.L z) ∧
      (∃ Q : Patch A f, (z.1-period,z.2-period) ∈ Q.set))
    (hr : ∀ (P : Patch A f) z, z ∈ P.set →
      conjPair z ∈ P.set ∧ P.L (conjPair z) = star (P.L z)) :
    ∃ L, Extension A f (extended A f) L := by
  classical
  have hmem (z : ComplexPlane) :
      z ∈ extended A f ↔ ∃ P : Patch A f, z ∈ P.set := by
    unfold extended
    exact Set.mem_iUnion
  let L : ComplexPlane → ℂ := fun z =>
    if h : ∃ P : Patch A f, z ∈ P.set then
      (Classical.choose h).L z
    else 0
  have hL (P : Patch A f) (z : ComplexPlane) (hz : z ∈ P.set) :
      L z = P.L z := by
    have h : ∃ Q : Patch A f, z ∈ Q.set := ⟨P, hz⟩
    dsimp only [L]
    rw [dif_pos h]
    exact ha (Classical.choose h) P z (Classical.choose_spec h) hz
  have hop (P : Patch A f) : IsOpen P.set := Metric.isOpen_ball
  have hdist (x y : ℝ) : dist (x : ℂ) (y : ℂ) = dist x y := by
    simp [dist_eq_norm, ← Complex.ofReal_sub, Real.norm_eq_abs]
  have hreal (P : Patch A f) (p : Plane) :
      embed p ∈ P.set ↔ p ∈ Metric.ball P.x P.r := by
    simp only [Patch.set, Metric.mem_ball, embed, Prod.dist_eq, hdist]
  have hcover (p : Plane) (hp : p ∈ A) :
      ∃ P : Patch A f, embed p ∈ P.set := by
    obtain ⟨P, hP⟩ := hc p hp
    refine ⟨P, (hreal P p).mpr ?_⟩
    rw [← hP]
    exact Metric.mem_ball_self P.pos
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold extended
    exact isOpen_iUnion hop
  · intro p
    constructor
    · intro hp
      obtain ⟨P, hP⟩ := (hmem (embed p)).mp hp
      exact P.sub ((hreal P p).mp hP)
    · intro hp
      exact (hmem (embed p)).mpr (hcover p hp)
  · intro p hp
    obtain ⟨P, hP⟩ := hcover p hp
    exact (hL P (embed p) hP).trans (P.eq p ((hreal P p).mp hP))
  · intro z hz
    obtain ⟨P, hP⟩ := (hmem z).mp hz
    have he : P.L =ᶠ[𝓝 z] L := by
      filter_upwards [(hop P).mem_nhds hP] with w hw
      exact (hL P w hw).symm
    exact (P.an z hP).congr he
  · intro z hz
    obtain ⟨P, hP⟩ := (hmem z).mp hz
    obtain ⟨⟨Q, hQ, he⟩, ⟨R, hR⟩⟩ := hs P z hP
    refine ⟨(hmem _).mpr ⟨Q, hQ⟩, (hmem _).mpr ⟨R, hR⟩, ?_⟩
    exact (hL Q (shift z) hQ).trans (he.trans (hL P z hP).symm)
  · intro z hz
    obtain ⟨P, hP⟩ := (hmem z).mp hz
    obtain ⟨hconj, he⟩ := hr P z hP
    refine ⟨(hmem _).mpr ⟨P, hconj⟩, ?_⟩
    rw [hL P (conjPair z) hconj, hL P z hP]
    exact he

end TwistBand
