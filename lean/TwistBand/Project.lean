-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ConstructKernel
public import TwistBand.FourierAction
public import TwistBand.FourierPoly
public import TwistBand.FourierUniqueness
public import TwistBand.WaveRows
public import TwistBand.WaveSymmetry
public import TwistBand.WaveIdentity
public import TwistBand.WaveYoung
public import TwistBand.WaveReproduce
public import TwistBand.Converse

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Spectral Cutoff Row Kernel
open scoped ComplexConjugate

theorem multiplier_identity {χ K g} (h : KernelData χ K g) : FourierLaw χ K := by
  intro s hs f hf
  have ht := trig_filterPoly χ hs f
  obtain ⟨ha,hper⟩ := trig_laws ht
  funext z
  have hcr := convolution_rows h s hf z.im
  have hcont : Continuous (fun x : ℝ => filterPoly χ s f (x + (z.im : ℂ)*Complex.I)) :=
    (continuousOn_univ.mp ha.continuousOn).comp (by fun_prop)
  have hp : Function.Periodic (fun x : ℝ => filterPoly χ s f (x + (z.im : ℂ)*Complex.I)) period := by
    intro x
    dsimp only
    rw [Complex.ofReal_add,add_right_comm]
    exact hper _
  have he := eq_of_coefficients _ _ hcr.1 hcont hcr.2 hp
    (fun n => (coeff_convolve h hs hf z.im n).trans (coefficient_poly h.support hs f z.im n).symm)
  simpa only [Complex.re_add_im] using congrFun he z.re

theorem convolve_mean {χ K g} (h : KernelData χ K g) {s : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ} (hf : admissibleInput f) :
    (∫ x in (0:ℝ)..period, convolve K s f x) = Complex.ofReal (∫ x in (0:ℝ)..period, f x) := by
  have h0 : χ 0 = 1 := h.flat 0 (by norm_num)
  have hc := coeff_convolve h hs hf 0 0
  have hne : (period : ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
  simp only [coefficient,wave, Int.cast_zero, neg_zero,Complex.ofReal_zero,zero_mul,
    mul_zero,add_zero,Complex.exp_zero, mul_one,Real.exp_zero,h0,Complex.ofReal_one] at hc
  have he := (div_left_inj₀ hne).mp hc
  simpa only [intervalIntegral.integral_ofReal] using he

theorem projectors {χ K g} (h : KernelData χ K g) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → Projector s C (convolve K (s/32)) := by
  obtain ⟨C,hC,hb⟩ := convolve_bounds h
  refine ⟨C,hC,?_⟩
  intro s hs
  have hq : 0 < s/32 := by positivity
  refine ⟨?_,fun _ _ hf hg => (convolve_linear h _ hf hg).1,
    fun _ hf => (convolve_linear h _ hf hf).2, fun _ hf => convolve_mean h hq hf,
    fun f hf => (hb s hs f hf).1, fun f hf => (hb s hs f hf).2.1,
    fun f hf => (hb s hs f hf).2.2, fun _ ht hr => reproduces_trig h hs ht hr⟩
  intro f hf
  have ht : trig (s/32) 1 (convolve K (s/32) f) := by
    rw [multiplier_identity h _ hq f hf]
    exact trig_filterPoly _ hq _
  obtain ⟨ha,hper⟩ := trig_laws ht
  have hr : ∀ x : ℝ, conj (convolve K (s/32) f x) = convolve K (s/32) f x :=
    fun x => by rw [convolution_axis h _ hf x, Complex.conj_ofReal]
  exact ⟨fun z _ => ha z (mem_univ _), hper, fun z _ => symmetry_of_real_axis ha hr z⟩

end TwistBand
