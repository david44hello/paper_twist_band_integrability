-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Trial
public import TwistBand.TubeControl
public import TwistBand.CoefficientTrace
public import TwistBand.GoodCoefficients

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division

private lemma domain_periodic_bounds {x : ℝ → ℝ}
    (hc : Continuous x) (hp : Function.Periodic x period)
    (hx : ∀ y, 0 < x y) :
    ∃ b C : ℝ, 0 < b ∧ ∀ y, x y ∈ Icc b C := by
  have hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ z ∈ strip s,
        ‖Complex.ofReal (x z.re) - Complex.ofReal (x z.re)‖ ≤ ε := by
    intro ε hε
    refine Filter.Eventually.of_forall ?_
    intro s z hz
    rw [sub_self, norm_zero]
    exact hε.le
  obtain ⟨b, C, hb, _, hgood⟩ :=
    uniform_good_perturb (f := fun _ z => Complex.ofReal (x z.re))
      hc hp hx hclose
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hg⟩ := (hpos.and hgood).exists
  refine ⟨b, C, hb, ?_⟩
  intro y
  have hy : (y : ℂ) ∈ strip s := by
    simpa [strip] using hs.le
  have ht : GoodValue b C (Complex.ofReal (x y)) := by
    simpa only [Complex.ofReal_re] using hg (y : ℂ) hy
  constructor
  · simpa only [Complex.ofReal_re] using ht.1
  · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hx y)]
      using ht.2.1

lemma domain_reference {v A : ℝ → ℝ} {α K : ℝ}
    (hv : ∀ y, 0 < v y) (hK : 0 < K)
    (hk : ∀ y, |v y| ≤ K ∧ |A y| ≤ K)
    (hc : Continuous (fun y => v y * v (y+α) * A y))
    (hp : Function.Periodic (fun y => v y * v (y+α) * A y) period)
    (hpos : ∀ y, 0 < v y * v (y+α) * A y) :
    ∃ m B : ℝ, 0 < m ∧ m ≤ B ∧
      (∀ y, v y ∈ Icc m B) ∧
      (∀ y, v y * v (y+α) * A y ∈ Icc m B) ∧
      ∀ y, ‖Complex.ofReal (v y)‖ ≤ B ∧ ‖Complex.ofReal (A y)‖ ≤ B := by
  obtain ⟨b, C, hb, ha⟩ :=
    domain_periodic_bounds (x := fun y => v y * v (y+α) * A y)
      hc hp hpos
  let m := min b (b / (K*K))
  let B := max C K
  have hm : 0 < m := by
    dsimp [m]
    positivity
  have hKB : K ≤ B := le_max_right _ _
  have ha' : ∀ y, v y * v (y+α) * A y ∈ Icc m B := by
    intro y
    exact ⟨(min_le_left _ _).trans (ha y).1,
      (ha y).2.trans (le_max_left _ _)⟩
  have hmB : m ≤ B := (ha' 0).1.trans (ha' 0).2
  refine ⟨m, B, hm, hmB, ?_, ha', ?_⟩
  · intro y
    refine ⟨?_, (le_abs_self _).trans ((hk y).1.trans hKB)⟩
    refine (min_le_right b (b / (K*K))).trans ?_
    apply (div_le_iff₀ (mul_pos hK hK)).mpr
    calc
      b ≤ v y * v (y+α) * A y := (ha y).1
      _ = v y * (v (y+α) * A y) := mul_assoc _ _ _
      _ ≤ v y * (K*K) := by
        apply mul_le_mul_of_nonneg_left _ (hv y).le
        exact (le_abs_self _).trans
          (WeightedEuler.abs_product_bound (hk (y+α)).1 (hk y).2)
  · intro y
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact ⟨(hk y).1.trans hKB, (hk y).2.trans hKB⟩

private lemma domain_lipschitz {u : ℝ → ℝ} (hu : BoundedSlopes u) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, |u x - u y| ≤ K * |x-y| := by
  obtain ⟨m, K, hm, hK, h⟩ := hu
  have hordered : ∀ x y : ℝ, y ≤ x → |u x - u y| ≤ K * |x-y| := by
    intro x y hyx
    have hd : 0 ≤ x-y := sub_nonneg.mpr hyx
    have hd' : 0 ≤ u x - u y :=
      (mul_nonneg hm.le hd).trans (h y x hyx).1
    rw [abs_of_nonneg hd', abs_of_nonneg hd]
    exact (h y x hyx).2
  refine ⟨K, hK, ?_⟩
  intro x y
  rcases le_total y x with hyx | hxy
  · exact hordered x y hyx
  · rw [abs_sub_comm (u x) (u y), abs_sub_comm x y]
    exact hordered y x hxy

private lemma domain_mixed_tube {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {γ u : ℝ → ℝ} {α ε : ℝ}
    (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hc : Continuous (successor F γ)) (hl : Lift (successor F γ))
    (hv : BaseConjugacy (successor F γ) α u) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ ε ∧
      ∀ r : ℝ, ∀ V : Fn, Fixed.near u r d V →
        ∀ z ∈ strip r, ∀ w ∈ strip r, ‖w - (z+α)‖ ≤ d →
          (V z,V w) ∈ Ω ∧
          ‖L₁₂ L (V z) (V w) -
            L₁₂ L (u z.re) (u (z.re+α))‖ ≤ ε := by
  have hreg : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp => (h.periodic p hp).2.2⟩
  have hmix : edgeReg Ω (edgeD₂ (edgeD₁ L)) :=
    edge_reg_second h (edge_reg_first h hreg)
  obtain ⟨ρ, hρ, ht⟩ := complex_tube h he hc hl hmix ε hε
  obtain ⟨K, hK, hLip⟩ := domain_lipschitz hv.2.1
  let d := min ε (ρ / (1+K))
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hdε : d ≤ ε := min_le_left _ _
  have hdK : d * (1+K) ≤ ρ :=
    (le_div_iff₀ (by positivity : 0 < 1+K)).mp (min_le_right _ _)
  have hsum : d + K*d ≤ ρ := by
    calc
      d + K*d = d * (1+K) := by ring
      _ ≤ ρ := hdK
  have hdρ : d ≤ ρ :=
    (le_add_of_nonneg_right (mul_nonneg hK.le hd.le)).trans hsum
  refine ⟨d, hd, hdε, ?_⟩
  intro r V hn z hz w hw hwz
  have hrew : |w.re - (z.re+α)| ≤ d := by
    simpa only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (w - (z + (α : ℂ)))).trans hwz
  have huclose : |u w.re - u (z.re+α)| ≤ K*d :=
    (hLip w.re (z.re+α)).trans
      (mul_le_mul_of_nonneg_left hrew hK.le)
  have hwclose : dist (V w) (u (z.re+α) : ℂ) ≤ ρ := by
    refine (dist_triangle (V w) (u w.re : ℂ) (u (z.re+α) : ℂ)).trans ?_
    rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add (hn w hw).1 huclose).trans hsum
  have hzclose : dist (V z) (u z.re : ℂ) ≤ ρ := by
    rw [dist_eq_norm]
    exact (hn z hz).1.trans hdρ
  have hdist :
      dist (V z,V w) (edgeEmbed (u z.re, successor F γ (u z.re))) ≤ ρ := by
    rw [hv.2.2.2 z.re]
    change max (dist (V z) (u z.re : ℂ))
      (dist (V w) (u (z.re+α) : ℂ)) ≤ ρ
    exact max_le hzclose hwclose
  have hres := ht (u z.re) (V z,V w) hdist
  rw [hv.2.2.2 z.re] at hres
  exact hres

lemma domain_norm_bound {x X : ℂ} {B ε : ℝ}
    (h : ‖X-x‖ ≤ ε) (hx : ‖x‖ ≤ B) (hε : ε ≤ 1) :
    ‖X‖ ≤ B+1 := by
  calc
    ‖X‖ = ‖X-x+x‖ := by rw [sub_add_cancel]
    _ ≤ ‖X-x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ 1+B := add_le_add (h.trans hε) hx
    _ = B+1 := add_comm _ _

private lemma domain_mul_bound {x y : ℂ} {A B : ℝ}
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) :
    ‖x*y‖ ≤ A*B := by
  exact (norm_mul_le x y).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

lemma domain_product {x y t X Y T : ℂ} {B ε : ℝ}
    (hε : ε ≤ 1)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (ht : ‖t‖ ≤ B)
    (hdx : ‖X-x‖ ≤ ε) (hdy : ‖Y-y‖ ≤ ε) (hdt : ‖T-t‖ ≤ ε) :
    ‖X*Y*T - x*y*t‖ ≤ ε * (3 * (B+1)^2) := by
  have hX := domain_norm_bound hdx hx hε
  have hY := domain_norm_bound hdy hy hε
  have hy' : ‖y‖ ≤ B+1 :=
    hy.trans (le_add_of_nonneg_right zero_le_one)
  have ht' : ‖t‖ ≤ B+1 :=
    ht.trans (le_add_of_nonneg_right zero_le_one)
  calc
    ‖X*Y*T - x*y*t‖ =
        ‖X*Y*(T-t) + X*(Y-y)*t + (X-x)*y*t‖ := by
      apply congrArg (fun q : ℂ => ‖q‖)
      ring
    _ ≤ ‖X*Y*(T-t)‖ + ‖X*(Y-y)*t‖ + ‖(X-x)*y*t‖ := by
      exact (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (B+1)*(B+1)*ε + (B+1)*ε*(B+1) + ε*(B+1)*(B+1) := by
      exact add_le_add
        (add_le_add
          (domain_mul_bound (domain_mul_bound hX hY) hdt)
          (domain_mul_bound (domain_mul_bound hX hdy) ht'))
        (domain_mul_bound (domain_mul_bound hdx hy') ht')
    _ = ε * (3 * (B+1)^2) := by ring

lemma domain_constants {m B d : ℝ}
    (hm : 0 < m) (hmB : m ≤ B) (hd : 0 < d) :
    ∃ M : ℝ, 1 ≤ M ∧ M⁻¹ ≤ d ∧ B+1 ≤ M ∧
      ∀ x : ℝ, x ∈ Icc m B → ∀ z : ℂ,
        ‖z - (x : ℂ)‖ ≤ m/2 → GoodValue M⁻¹ M z := by
  have hB : 0 < B := hm.trans_le hmB
  let b := min (m/2) ((m/2)/(2*B)^2)
  let C := max (2*B) (2/m)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  let M := max (max 1 (B+1)) (max C (min b d)⁻¹)
  have hlo : max 1 (B+1) ≤ M := le_max_left _ _
  have hhi : max C (min b d)⁻¹ ≤ M := le_max_right _ _
  have h1 : 1 ≤ M := (le_max_left _ _).trans hlo
  have hBM : B+1 ≤ M := (le_max_right _ _).trans hlo
  have hCM : C ≤ M := (le_max_left _ _).trans hhi
  have hi : (min b d)⁻¹ ≤ M := (le_max_right _ _).trans hhi
  have hmin : 0 < min b d := lt_min hb hd
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one h1
  have hinv : M⁻¹ ≤ min b d := by
    have hi' := (inv_le_inv₀ hM (inv_pos.mpr hmin)).mpr hi
    simpa only [inv_inv] using hi'
  have hib : M⁻¹ ≤ b := hinv.trans (min_le_left _ _)
  have hid : M⁻¹ ≤ d := hinv.trans (min_le_right _ _)
  refine ⟨M, h1, hid, hBM, ?_⟩
  intro x hx z hz
  have hg : GoodValue b C z := good_value_perturb hm hmB x hx z hz
  exact ⟨hib.trans hg.1, hg.2.1.trans hCM,
    hib.trans hg.2.2.1, hg.2.2.2.trans hCM⟩

theorem stable_domain {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ u : ℝ → ℝ} {α : ℝ}
    (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hc : Continuous (successor F γ)) (hl : Lift (successor F γ))
    (hu : PositiveSpeed u) (hv : BaseConjugacy (successor F γ) α u) :
    ∃ M δ : ℝ, 1 ≤ M ∧ 0 < δ ∧
      ∀ r : ℝ, ∀ V : Fn, Fixed.near u r δ V → Bounds L Ω α r M V := by
  let A := fun y : ℝ => Row.r₁₂ L (u y,u (y+α))
  let a := fun y : ℝ => deriv u y * deriv u (y+α) * A y
  obtain ⟨hac, hap, hapos, hreal, K, hK, hk⟩ :=
    coeff_trace_laws h he hv hu
  obtain ⟨m, B, hm, hmB, hspeed, ha, href⟩ :=
    domain_reference (v := deriv u) (A := A) (α := α)
      hu.2 hK hk hac hap hapos
  have hB : 0 < B := hm.trans_le hmB
  let ε := min 1 (min (m/2) ((m/2) / (3*(B+1)^2)))
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεm : ε ≤ m/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεp : ε * (3*(B+1)^2) ≤ m/2 := by
    apply (le_div_iff₀ (by positivity : 0 < 3*(B+1)^2)).mp
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d, hd, hdε, ht⟩ := domain_mixed_tube h he hc hl hv hε
  obtain ⟨M, hM, hMd, hBM, hgood⟩ := domain_constants hm hmB hd
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨M, d, hM, hd, ?_⟩
  intro r V hn
  have hmix : ∀ z ∈ strip r, ∀ w ∈ strip r, ‖w - (z+α)‖ ≤ M⁻¹ →
      (V z,V w) ∈ Ω ∧
      ‖L₁₂ L (V z) (V w) - Complex.ofReal (A z.re)‖ ≤ ε := by
    intro z hz w hw hwz
    have ht' := ht r V hn z hz w hw (hwz.trans hMd)
    rw [hreal z.re] at ht'
    exact ht'
  constructor
  · intro z hz
    exact hgood (deriv u z.re) (hspeed z.re) (deriv V z)
      (((hn z hz).2.trans hdε).trans hεm)
  · intro z hz
    have hw : z + (α : ℂ) ∈ strip r := by
      simpa [strip] using hz
    have hshift : ‖z + (α : ℂ) - (z+α)‖ ≤ M⁻¹ := by
      rw [sub_self, norm_zero]
      exact (inv_pos.mpr hMpos).le
    have h₁ : ‖deriv V z - Complex.ofReal (deriv u z.re)‖ ≤ ε :=
      (hn z hz).2.trans hdε
    have h₂ : ‖deriv V (z+α) -
        Complex.ofReal (deriv u (z.re+α))‖ ≤ ε := by
      simpa only [Complex.add_re, Complex.ofReal_re] using
        ((hn (z+α) hw).2.trans hdε)
    have h₃ := (hmix z hz (z+α) hw hshift).2
    apply hgood (a z.re) (ha z.re) (coeff L V α z)
    change ‖deriv V z * deriv V (z+α) * L₁₂ L (V z) (V (z+α)) -
      Complex.ofReal (deriv u z.re * deriv u (z.re+α) * A z.re)‖ ≤ m/2
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    exact (domain_product hε1 (href z.re).1 (href (z.re+α)).1
      (href z.re).2 h₁ h₂ h₃).trans hεp
  · intro z hz w hw hwz
    obtain ⟨hp, hdiff⟩ := hmix z hz w hw hwz
    exact ⟨hp, (domain_norm_bound hdiff (href z.re).2 hε1).trans hBM⟩

end TwistBand
