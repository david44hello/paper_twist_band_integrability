-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltStep
public import TwistBand.ScaledResult
public import TwistBand.PlanTail
public import TwistBand.PlanSizes
public import TwistBand.PlanExponent
public import TwistBand.PlanPower
public import TwistBand.PlanWidth

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Price

/-- The cutoff and margin are powers of a single scale. The polynomial
majorant is independent of the iteration count and the initial width. -/
theorem interior_step (chen : ChenDivision) : CorrectionRule InteriorStep := by
  obtain ⟨p,σ,hσ,hdiv⟩ := chen
  intro F U D γ c α u Ω L leaf
  obtain ⟨_,S,M,ρ,_,_,hsub,ref,hshift⟩ := start_at_leaf leaf
  obtain ⟨C,hC⟩ := total_polynomial ref.size p
  let B := 8*C+1
  have hB : 0 < B := by unfold B; omega
  have hb : 0 < 16*(B:ℝ) := by positivity
  filter_upwards [hshift] with η hη
  obtain ⟨hη0,hρ,_,hmove⟩ := hη
  refine ⟨B,hB,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/1024)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hσ),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.mpr hb))]
    with s hs0 hs1 hsη hsσ hsB
  have hs : 0 < s := hs0
  have ht : s ≤ 1/1024 := (show s < 1/1024 from hs1).le
  have hsmall : 16*(B:ℝ)*s ≤ 1 := by
    have hlt : s < (16*(B:ℝ))⁻¹ := hsB
    rw [← one_div] at hlt
    rw [mul_comm]
    exact ((lt_div_iff₀ hb).mp hlt).le
  intro j V hv hclose herr
  let w := (s⁻¹)^(j+1)
  let δ := (w⁻¹)^4
  let N := ⌈w^6⌉₊
  obtain ⟨hδ,hd,hr,hr₀,hr',hd',hw⟩ :=
    step_width (j:=j) (u:=w) (δ:=δ) hs ht rfl rfl
  obtain ⟨hN,hlo,hP,hhi⟩ := cutoff_size (N:=N) (δ:=δ) hw rfl rfl
  have ht' := tail_limit hs (by linarith only [ht]) hsmall (polynomial_index j) rfl rfl hlo
  obtain ⟨hcost,he,_,htiny⟩ := big_enough (j:=j) hs (by linarith only [ht])
    rfl hP hhi (show 8*C ≤ B by unfold B; omega)
  have hsη' : s < η := hsη
  have hsσ' : s < σ := hsσ
  have margin : 2*δ+Joint.inner (s^2) j ≤ η := by linarith only [hr₀,hr,hd,hδ,hsη']
  have patch := patch_of_close ref hρ hmove margin hv hclose
  exact step_on_boxes hdiv leaf.generates (fun z hz => leaf.band.leaf z (hsub hz)) patch
    (hr₀.trans hsσ'.le) hr hd hδ (by linarith only [hr,hr₀,ht])
    hr' hd' hN rfl he ht' ((hC _ hP).2.trans hcost) htiny herr

end Tilt

/-- Theorem 1.1, with Chen's two Fourier division estimates as the sole
additional input. -/
theorem theorem_1_1 (division : Tilt.ChenDivision) : Theorem11 :=
  chart_of_interior (Tilt.interior_step division)

/-- Corollary 1.2, using the additional rational-leaf result of Chen. -/
theorem band_result (division : Tilt.ChenDivision) (rational : ChenRational) : Corollary12 :=
  band_of_interior (Tilt.interior_step division) rational

end TwistBand
