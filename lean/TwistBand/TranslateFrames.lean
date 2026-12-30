-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Taylor
public import TwistBand.Frame

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private theorem translated_deriv_of_diff {f g : ℝ → ℝ} {x y a b : ℝ}
    (hy : y = x + a)
    (he : ∀ᶠ t in 𝓝 x, f (t + a) = g t + b)
    (hf : DifferentiableAt ℝ f y) :
    deriv g x = deriv f y := by
  subst y
  have ha : HasDerivAt (fun t : ℝ => t + a) 1 x :=
    (hasDerivAt_id' x).add_const a
  have hd : HasDerivAt (fun t : ℝ => f (t + a)) (deriv f (x + a)) x := by
    simpa only [Function.comp_def, mul_one, one_mul] using
      hf.hasDerivAt.comp x ha
  have hg : HasDerivAt g (deriv f (x + a)) x := by
    apply (hd.sub_const b).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    simp only [ht, add_sub_cancel_right]
  exact hg.deriv

private theorem translated_deriv {f g : ℝ → ℝ} {x a b : ℝ}
    (he : ∀ᶠ t in 𝓝 x, f (t + a) = g t + b) :
    deriv f (x + a) = deriv g x := by
  by_cases hf : DifferentiableAt ℝ f (x + a)
  · exact (translated_deriv_of_diff (f := f) (g := g)
      (x := x) (a := a) (b := b) rfl he hf).symm
  by_cases hg : DifferentiableAt ℝ g x
  · have hcancel : x + a + (-a) = x := by ring
    have ht : Tendsto (fun t : ℝ => t + (-a)) (𝓝 (x + a)) (𝓝 x) := by
      have hcont : Continuous (fun t : ℝ => t + (-a)) := by fun_prop
      simpa only [hcancel] using hcont.tendsto (x + a)
    have he' : ∀ᶠ t in 𝓝 (x + a), g (t + (-a)) = f t + (-b) := by
      filter_upwards [ht.eventually he] with t heq
      change f (t + (-a) + a) = g (t + (-a)) + b at heq
      rw [show t + (-a) + a = t by ring] at heq
      rw [heq]
      ring
    exact translated_deriv_of_diff (f := g) (g := f)
      (x := x + a) (a := -a) (b := -b) hcancel.symm he' hg
  rw [deriv_zero_of_not_differentiableAt hf,
    deriv_zero_of_not_differentiableAt hg]

private theorem translate_speed {V : ℝ → ℝ} (hv : Lift V) (y : ℝ) :
    speed V (y + period) = speed V y := by
  unfold speed
  apply translated_deriv (f := V) (g := V) (x := y)
    (a := period) (b := period)
  exact Eventually.of_forall fun t => hv t

private theorem translate_slope {γ V : ℝ → ℝ}
    (hγ : Function.Periodic γ period) (hv : Lift V) (y : ℝ) :
    Motion.slope γ V (y + period) = Motion.slope γ V y := by
  unfold Motion.slope
  rw [hv y]
  apply translated_deriv (f := γ) (g := γ) (x := V y)
    (a := period) (b := 0)
  exact Eventually.of_forall fun t => by rw [hγ t, add_zero]

private theorem translate_dp {F : Plane → Plane} {U : Set Plane}
    (h : Twist F U) {s p : ℝ} (hz : (s, p) ∈ U) :
    dp (Prod.fst ∘ F) (s + period, p) = dp (Prod.fst ∘ F) (s, p) := by
  have hcont : Continuous (fun t : ℝ => (s, t)) := by fun_prop
  have hmem : ∀ᶠ q in 𝓝 (s, p), q ∈ U := h.domain.mem_nhds hz
  have he : ∀ᶠ t in 𝓝 p,
      (F (s + period, t + 0)).1 = (F (s, t)).1 + period := by
    filter_upwards [(hcont.tendsto p).eventually hmem] with t ht
    rw [add_zero]
    exact congrArg Prod.fst (h.equivariant (s, t) ht)
  have hd := translated_deriv
    (f := fun t => (F (s + period, t)).1)
    (g := fun t => (F (s, t)).1)
    (x := p) (a := 0) (b := period) he
  rw [add_zero] at hd
  exact hd

private theorem translate_twistB {F : Plane → Plane} {U : Set Plane}
    {γ V : ℝ → ℝ} (h : Twist F U) (hu : graphIn U γ)
    (hg : InvariantGraph F γ) (hv : Lift V) (α y : ℝ) :
    twistB F γ V α (y + period) = twistB F γ V α y := by
  unfold twistB
  rw [add_right_comm y period α, translate_speed hv y,
    translate_speed hv (y + α)]
  unfold point
  rw [hv y, hg.2.1 (V y), translate_dp h (hu (V y))]

private theorem translate_rem_periodic {F : Plane → Plane} {U : Set Plane}
    {γ V : ℝ → ℝ} (h : Twist F U) (hu : graphIn U γ)
    (hg : InvariantGraph F γ) (hv : Lift V) (α x z : ℝ) (w : Plane) :
    Function.Periodic
      (fun y => point γ V y + frame γ V y x z ∈ U ∧
        rem F γ V α y x z = w) period := by
  intro y
  let d : Plane := (period, 0)
  have hm (p : Plane) : p + d ∈ U ↔ p ∈ U := by
    change (p.1 + period, p.2 + 0) ∈ U ↔ p ∈ U
    rw [add_zero]
    exact h.periodic p
  have hF (p : Plane) (hp : p ∈ U) : F (p + d) = F p + d := by
    change F (p.1 + period, p.2 + 0) =
      ((F p).1 + period, (F p).2 + 0)
    simp only [add_zero]
    exact h.equivariant p hp
  have hp : point γ V (y + period) = point γ V y + d := by
    change (V (y + period), γ (V (y + period))) =
      (V y + period, γ (V y) + 0)
    rw [hv y, hg.2.1 (V y), add_zero]
  have hf : frame γ V (y + period) x z = frame γ V y x z := by
    unfold frame
    rw [translate_speed hv y, translate_slope hg.2.1 hv y]
  have hw : point γ V (y + period) + frame γ V (y + period) x z =
      (point γ V y + frame γ V y x z) + d := by
    rw [hp, hf]
    exact add_right_comm _ _ _
  have hu0 : point γ V y ∈ U := hu (V y)
  have hsub (a b : Plane) : (a + d) - (b + d) = a - b := by
    abel
  have hs (hxy : point γ V y + frame γ V y x z ∈ U) :
      step F γ V α (y + period) x z = step F γ V α y x z := by
    unfold step
    rw [hw, hp, hF _ hxy, hF _ hu0, hsub, add_right_comm y period α]
    unfold Motion.inv
    rw [translate_speed hv (y + α), translate_slope hg.2.1 hv (y + α)]
  have hr (hxy : point γ V y + frame γ V y x z ∈ U) :
      rem F γ V α (y + period) x z = rem F γ V α y x z := by
    unfold rem
    rw [hs hxy, translate_twistB h hu hg hv α y]
  apply propext
  change (point γ V (y + period) + frame γ V (y + period) x z ∈ U ∧
      rem F γ V α (y + period) x z = w) ↔
    (point γ V y + frame γ V y x z ∈ U ∧ rem F γ V α y x z = w)
  rw [hw, hm]
  constructor
  · rintro ⟨hxy, he⟩
    exact ⟨hxy, (hr hxy).symm.trans he⟩
  · rintro ⟨hxy, he⟩
    exact ⟨hxy, (hr hxy).trans he⟩

private theorem translate_rem_integer {F : Plane → Plane} {U : Set Plane}
    {γ V : ℝ → ℝ} (h : Twist F U) (hu : graphIn U γ)
    (hg : InvariantGraph F γ) (hv : Lift V) (α y x z : ℝ) (n : ℤ)
    (hm : point γ V y + frame γ V y x z ∈ U) :
    rem F γ V α (y + n • period) x z = rem F γ V α y x z := by
  have hper := translate_rem_periodic h hu hg hv α x z
    (rem F γ V α y x z)
  have he := hper.zsmul n y
  have hpair : point γ V (y + n • period) + frame γ V (y + n • period) x z ∈ U ∧
      rem F γ V α (y + n • period) x z = rem F γ V α y x z :=
    Eq.mpr he ⟨hm, rfl⟩
  exact hpair.2

theorem translate_quad {F : Plane → Plane} {U : Set Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ) (hv : Lift V)
    (hc : compactQuad F U γ V α) : quadratic F γ V α := by
  obtain ⟨C, r, hC, hr, hcompact⟩ := hc
  have hp : 0 < period := by
    unfold period
    positivity
  let n : ℝ → ℤ := fun y => ⌊y / period⌋
  let t : ℝ → ℝ := fun y => y - (n y : ℝ) * period
  refine ⟨C, r, fun y => quadTerm F γ V α (t y), hC, hr, ?_⟩
  intro y
  have hlo : (n y : ℝ) * period ≤ y :=
    (le_div_iff₀ hp).mp (Int.floor_le (y / period))
  have hhi : y < ((n y : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (y / period))
  have ht : t y ∈ Icc (0 : ℝ) period := by
    change 0 ≤ y - (n y : ℝ) * period ∧ y - (n y : ℝ) * period ≤ period
    constructor
    · exact sub_nonneg.mpr hlo
    · rw [add_mul, one_mul] at hhi
      linarith only [hhi]
  have hy : t y + (n y) • period = y := by
    rw [zsmul_eq_mul]
    exact sub_add_cancel _ _
  obtain ⟨hb, hrest⟩ := hcompact (t y) ht
  refine ⟨hb, ?_⟩
  intro x z hxz
  obtain ⟨hm, hbound⟩ := hrest x z hxz
  have he := translate_rem_integer h hu hg hv α (t y) x z (n y) hm
  rw [hy] at he
  rw [he]
  exact hbound

end TwistBand
