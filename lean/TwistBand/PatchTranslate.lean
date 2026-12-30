-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RealBranch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Branch

private theorem patch_mem_translate {E : Type*} [NormedAddCommGroup E]
    (p x v : E) (r : ℝ) :
    p ∈ Metric.ball (x + v) r ↔ p - v ∈ Metric.ball x r := by
  have h : p - v - x = p - (x + v) := by abel
  simp only [Metric.mem_ball, dist_eq_norm, h]

private theorem patch_embed_add (p v : Plane) :
    embed (p + v) = embed p + embed v := by
  change (Complex.ofReal (p.1 + v.1), Complex.ofReal (p.2 + v.2)) =
    (Complex.ofReal p.1 + Complex.ofReal v.1,
      Complex.ofReal p.2 + Complex.ofReal v.2)
  rw [Complex.ofReal_add, Complex.ofReal_add]

private theorem patch_translate {A : Set Plane} {f : Plane → ℝ}
    (v : Plane) (hv : ∀ p ∈ A, p + v ∈ A ∧ f (p + v) = f p)
    (P : Patch A f) (z : ComplexPlane) (hz : z ∈ P.set) :
    ∃ Q : Patch A f, z + embed v ∈ Q.set ∧ Q.L (z + embed v) = P.L z := by
  have hsub : Metric.ball (P.x + v) P.r ⊆ A := by
    intro p hp
    have hp' := (patch_mem_translate p P.x v P.r).mp hp
    simpa only [sub_add_cancel] using (hv _ (P.sub hp')).1
  have han : AnalyticOnNhd ℂ (fun w : ComplexPlane => P.L (w - embed v))
      (Metric.ball (embed (P.x + v)) P.r) := by
    rw [patch_embed_add]
    intro w hw
    have hw' := (patch_mem_translate w (embed P.x) (embed v) P.r).mp hw
    have hi : AnalyticAt ℂ (id : ComplexPlane → ComplexPlane) w := by
      apply analyticAt_id
    have hc : AnalyticAt ℂ (fun _ : ComplexPlane => embed v) w := by
      apply analyticAt_const
    let T : ComplexPlane → ComplexPlane := fun u => u - embed v
    have ht : AnalyticAt ℂ T w := hi.sub hc
    have hL : AnalyticAt ℂ P.L (T w) := P.an (T w) hw'
    exact hL.comp ht
  have heq : ∀ p ∈ Metric.ball (P.x + v) P.r,
      P.L (embed p - embed v) = Complex.ofReal (f p) := by
    intro p hp
    have hp' := (patch_mem_translate p P.x v P.r).mp hp
    have he : embed p - embed v = embed (p - v) := by
      rw [sub_eq_iff_eq_add, ← patch_embed_add, sub_add_cancel]
    have hfp := (hv _ (P.sub hp')).2
    rw [sub_add_cancel] at hfp
    rw [he, P.eq _ hp', hfp]
  let Q : Patch A f :=
    { x := P.x + v
      r := P.r
      L := fun w => P.L (w - embed v)
      pos := P.pos
      sub := hsub
      an := han
      eq := heq }
  refine ⟨Q, ?_, ?_⟩
  · change z + embed v ∈ Metric.ball (embed (P.x + v)) P.r
    rw [patch_embed_add, patch_mem_translate, add_sub_cancel_right]
    exact hz
  · change P.L (z + embed v - embed v) = P.L z
    rw [add_sub_cancel_right]

theorem patch_shift {A : Set Plane} {f : Plane → ℝ} (hd : ∀ x, deck x ∈ A ↔ x ∈ A)
    (hf : ∀ x ∈ A, f (deck x) = f x)
    (P : Patch A f) (z : ComplexPlane) (hz : z ∈ P.set) :
    (∃ Q : Patch A f, shift z ∈ Q.set ∧ Q.L (shift z) = P.L z) ∧
    (∃ Q : Patch A f, (z.1-period,z.2-period) ∈ Q.set) := by
  let v : Plane := (period, period)
  have hpos : ∀ p ∈ A, p + v ∈ A ∧ f (p + v) = f p := by
    intro p hp
    exact ⟨(hd p).mpr hp, hf p hp⟩
  have hneg : ∀ p ∈ A, p + (-v) ∈ A ∧ f (p + (-v)) = f p := by
    intro p hp
    have hdeck : deck (p + (-v)) = p := by
      change p + (-v) + v = p
      abel
    have hm : p + (-v) ∈ A := by
      apply (hd _).mp
      rw [hdeck]
      exact hp
    have hfp := hf _ hm
    rw [hdeck] at hfp
    exact ⟨hm, hfp.symm⟩
  constructor
  · exact patch_translate v hpos P z hz
  · obtain ⟨Q, hQ, _⟩ := patch_translate (-v) hneg P z hz
    have he : embed (-v) = -embed v := by
      change (Complex.ofReal (-period), Complex.ofReal (-period)) =
        (-Complex.ofReal period, -Complex.ofReal period)
      rw [Complex.ofReal_neg]
    rw [he, ← sub_eq_add_neg] at hQ
    exact ⟨Q, hQ⟩

end TwistBand
