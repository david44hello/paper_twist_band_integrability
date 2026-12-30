-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.KernelExistence
public import TwistBand.SymbolTransform
public import TwistBand.SymbolMoments
public import TwistBand.UniformSymbol
public import TwistBand.UniformDecay
public import TwistBand.SymbolReal

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Spectral Kernel

theorem exists_cutoff_kernel : ∃ χ K g, KernelData χ K g := by
  obtain ⟨χ,hc,he,hf,hs⟩ := compact_symbol
  have h : Symbol χ := ⟨hc,he,hf,hs⟩
  refine ⟨χ,rowKernel χ,realKernel χ,?_,kernel_real h,hf,hs,?_,?_,?_⟩
  · obtain ⟨cont,ints,eq⟩ := kernel_transform h 0
    apply moments_of_transform
    · exact Complex.continuous_re.comp cont
    · intro j
      simpa only [kernel_real h, Complex.norm_real,Real.norm_eq_abs] using ints j
    · intro t ht
      simpa only [kernel_real h,hf t ht,neg_zero,zero_mul,Real.exp_zero,one_mul,
        Complex.ofReal_one] using eq t
  · intro w
    have hc' := (kernel_transform h w).1
    apply (kernel_transform h w).2.1 0 |>.mono' hc'.aestronglyMeasurable
    exact Eventually.of_forall fun _ => by simp
  · exact fun w => (kernel_transform h w).2.2
  · obtain ⟨C,hC,hU⟩ := uniform_fourier_derivatives h
    obtain ⟨G,hG,hD⟩ := fourier_decay_dominator C hC
    refine ⟨G,hG,?_⟩
    intro w hw
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hU w hw
    exact hD _ h1 h2 h3 h4 h5 h6

end TwistBand
