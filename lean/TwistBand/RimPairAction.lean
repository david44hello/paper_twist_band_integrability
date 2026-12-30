-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Contour

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Contour
open Metric Real
theorem pair_action (a b : ℂ) (r : ℝ)
    (A : C(Rim a r, ℂ) →L[ℂ] ℂ) (B : C(Rim b r, ℂ) →L[ℂ] ℂ) :
    ∃ T : C(RimPair a b r, ℂ) →L[ℂ] ℂ, doubleLaw a b r T A B := by
  let F : C(RimPair a b r, ℂ) →ₗ[ℂ] C(Rim a r, ℂ) :=
    { toFun := fun g =>
        ⟨fun p => B (g.curry p), B.continuous.comp g.curry.continuous⟩
      map_add' := by
        intro g h
        apply ContinuousMap.ext
        intro p
        exact B.map_add (g.curry p) (h.curry p)
      map_smul' := by
        intro c g
        apply ContinuousMap.ext
        intro p
        exact B.map_smul c (g.curry p) }
  have hF (g : C(RimPair a b r, ℂ)) : ‖F g‖ ≤ ‖B‖ * ‖g‖ := by
    rw [ContinuousMap.norm_le]
    · intro p
      change ‖B (g.curry p)‖ ≤ ‖B‖ * ‖g‖
      refine (B.le_opNorm (g.curry p)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      rw [ContinuousMap.norm_le]
      · intro q
        exact ContinuousMap.norm_coe_le_norm g (p, q)
      · exact norm_nonneg g
    · exact mul_nonneg (norm_nonneg B) (norm_nonneg g)
  let L : C(RimPair a b r, ℂ) →ₗ[ℂ] ℂ := A.toLinearMap.comp F
  have hL (g : C(RimPair a b r, ℂ)) : ‖L g‖ ≤ ‖A‖ * ‖B‖ * ‖g‖ := by
    calc
      ‖L g‖ = ‖A (F g)‖ := rfl
      _ ≤ ‖A‖ * ‖F g‖ := A.le_opNorm (F g)
      _ ≤ ‖A‖ * (‖B‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left (hF g) (norm_nonneg A)
      _ = ‖A‖ * ‖B‖ * ‖g‖ := (mul_assoc _ _ _).symm
  refine ⟨L.mkContinuous (‖A‖ * ‖B‖) hL, ?_⟩
  intro g h hh
  change A (F g) = A h
  apply congrArg A
  apply ContinuousMap.ext
  intro p
  exact (hh p).symm

end Contour

end TwistBand
