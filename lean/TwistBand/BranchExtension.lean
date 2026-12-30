-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.GraphTube
public import TwistBand.PatchTranslate
public import TwistBand.PatchIdentity
public import TwistBand.PatchLocal
public import TwistBand.PatchGlue
public import TwistBand.ExtensionPartials

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Branch

theorem real_to_generating {F : Plane → Plane} {W A : Set Plane} {f : Plane → ℝ}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (r : RealData F W A f) (e : Extension A f Ω L) : Generating F W Ω L := by
  refine ⟨e.op,e.analytic,e.periodic,e.symmetric,?_⟩
  intro x X hx
  have hp := (e.real (x,X)).mp hx
  obtain ⟨h1,h2,h12⟩ := extension_partials e r.domain r.analytic (x,X) hp
  have hpos := r.positive (x,X) hp
  have heq := r.equations (x,X) hp
  change L₁ L x X = _ at h1
  change L₂ L x X = _ at h2
  change L₁₂ L x X = _ at h12
  rw [h1,h2,h12]
  simp only [Complex.ofReal_re]
  exact ⟨hpos,heq⟩

theorem real_to_graph {F : Plane → Plane} {W A : Set Plane} {γ : ℝ → ℝ}
    {S : Plane → ℝ} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (r : RealData F W A S) (e : Extension A S Ω L) (hu : graphIn W γ) :
    GeneratesGraph F γ Ω L := by
  intro x
  let p := toPair F (x,γ x)
  obtain ⟨hp,he⟩ := r.covers _ (hu x)
  have h1 := (extension_partials e r.domain r.analytic p hp).1
  exact ⟨(e.real p).mpr hp, h1.trans (congrArg Complex.ofReal he)⟩

theorem extend_generator {F : Plane → Plane} {W A : Set Plane} {f : Plane → ℝ}
    (r : RealData F W A f)
    (conjugate : ∀ (P : Patch A f) z, z ∈ P.set →
      conjPair z ∈ P.set ∧ P.L (conjPair z) = star (P.L z)) :
    ∃ L, Extension A f (extended A f) L :=
  patch_extension (local_complex_patches r.domain r.analytic) patch_agree
    (patch_shift r.periodicDomain r.periodic) conjugate

end TwistBand
