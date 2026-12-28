/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.GaussianLaws

/-!
# Sigma-scale population nets and complete CCK bootstrap couplings

Chernozhukov, Chetverikov and Kato (2016), proof of Theorem 2.1, Step 1,
p. 3639, uses class radius `σ/√n` and relative radius `σ/(b√n)`. The selected-net
Gaussian modulus is controlled at scale `σ√(Kₙ/n)`, and the complete coupling
bounds retain that scale. The modulus here is along the chosen net; the literal
all-pairs `𝓕_ε` supremum in source display (11) is not asserted by that statement.
-/

namespace EmpiricalProcess.SupremumCoupling

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric SupremumCoupling
  SupremumGaussianApprox
open scoped ENNReal NNReal Matrix unitInterval


section Net

variable {S T : Type*} [MeasurableSpace S]

/-- The joint population/shift net at source class radius `σ/√n`, following
CCK (2016), Step 1, p. 3639. Its size is at most
`m (3 A b √n/σ)^v`, with shift error `2η`. The zero-envelope-norm case is
included by the finite-net theorem; source `σ>0` remains explicit. The metric
is the library's uncentered L2 distance and A is its packing constant. -/
theorem exists_supremumNet_sigma [Nonempty T] (μ : Measure S) [IsProbabilityMeasure μ]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v)
    (hVC : IsVCType (range f) F A v) {b : ℝ} (hb : 0 < b) (hFb : (eLpNorm F 2 μ).toReal ≤ b)
    {sig : ℝ} (hsig : 0 < sig) (hsigb : sig ≤ b)
    {n : ℕ} (hn : 0 < n) {c : T → ℝ} {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hσ : ∀ t, ∃ j, |c t - c (centers j)| ≤ η) :
    ∃ (p : ℕ) (τ : Fin p → T) (pr : T → Fin p), 0 < p ∧
      (p : ℝ) ≤ m * (3 * (A * b / sig) * √(n : ℝ)) ^ v ∧
      (∀ t, |c t - c (τ (pr t))| ≤ 2 * η) ∧
      ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (sig * (√(n : ℝ))⁻¹) := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  set r := sig * (√(n : ℝ))⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set Fn := (eLpNorm F 2 μ).toReal with hFn
  have hFn0 : 0 ≤ Fn := ENNReal.toReal_nonneg
  set ε := r / (2 * Fn + r) with hεdef
  have hden : 0 < 2 * Fn + r := by positivity
  have hε0 : 0 < ε := div_pos hr0 hden
  have hε1 : ε ≤ 1 := (div_le_one hden).2 (by linarith)
  have hεF : ε * Fn ≤ r / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ hden two_pos]
    nlinarith
  have hAε : A / ε ≤ 3 * (A * b / sig) * √(n : ℝ) := by
    rw [hεdef, div_div_eq_mul_div, div_le_iff₀ hr0]
    have hbr : b = r * (b / sig) * √(n : ℝ) := by
      rw [hr]
      field_simp [hsig.ne', (Real.sqrt_pos.2 hn').ne']
    have h1 : Fn ≤ r * (b / sig) * √(n : ℝ) := hbr ▸ hFb
    have hA0 : 0 ≤ A := by linarith
    have hratio : 1 ≤ (b / sig) * √(n : ℝ) := by
      calc (1 : ℝ) ≤ b / sig := (one_le_div hsig).2 hsigb
        _ ≤ (b / sig) * √(n : ℝ) := le_mul_of_one_le_right (by positivity) hs1
    have h2 : A * r ≤ A * r * ((b / sig) * √(n : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hratio
    have h3 : A * Fn ≤ (A * b / sig) * √(n : ℝ) * r := by
      convert mul_le_mul_of_nonneg_left h1 hA0 using 1; ring
    have h4 : A * r ≤ (A * b / sig) * √(n : ℝ) * r := by
      convert h2 using 1; ring
    calc A * (2 * Fn + r) = 2 * (A * Fn) + A * r := by ring
      _ ≤ 2 * ((A * b / sig) * √(n : ℝ) * r) + (A * b / sig) * √(n : ℝ) * r :=
        add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4
      _ = _ := by ring
  obtain ⟨mf, g, hmf, hmfb, hnet⟩ :=
    exists_fin_net_of_isVCType μ hfm hFm hfF hF2 hA hv hVC hε0 hε1
  choose prf hprf using hnet
  choose prc hprc using hσ
  set rep : Fin mf × Fin m → T := fun ij =>
    if h : ∃ t, prf t = ij.1 ∧ prc t = ij.2 then h.choose else t₀ with hrep
  have hrep_spec : ∀ t, prf (rep (prf t, prc t)) = prf t ∧ prc (rep (prf t, prc t)) = prc t := by
    intro t
    have h : ∃ s, prf s = (prf t, prc t).1 ∧ prc s = (prf t, prc t).2 := ⟨t, rfl, rfl⟩
    simp only [hrep, dite_eq_left h]
    exact h.choose_spec
  refine ⟨mf * m, fun k => rep (finProdFinEquiv.symm k), fun t => finProdFinEquiv (prf t, prc t),
    ?_, ?_, fun t => ?_, fun t => ?_⟩
  · exact Nat.mul_pos hmf (Fin.pos (prc t₀))
  · have h1 : (mf : ℝ) ≤ (3 * (A * b / sig) * √(n : ℝ)) ^ v :=
      hmfb.trans (Real.rpow_le_rpow (by positivity) hAε hv)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · simp only [Equiv.symm_apply_apply]
    obtain ⟨-, h2⟩ := hrep_spec t
    have e1 := hprc t
    have e2 := hprc (rep (prf t, prc t))
    rw [h2] at e2
    calc |c t - c (rep (prf t, prc t))|
        ≤ |c t - c (centers (prc t))| + |c (rep (prf t, prc t)) - c (centers (prc t))| := by
          rw [abs_sub_comm (c (rep _)) _]; exact abs_sub_le _ _ _
      _ ≤ 2 * η := by linarith
  · simp only [Equiv.symm_apply_apply]
    obtain ⟨h1, -⟩ := hrep_spec t
    set s := rep (prf t, prc t)
    have e1 := hprf t
    have e2 := hprf s
    rw [h1] at e2
    calc eLpNorm (f t - f s) 2 μ
        = eLpNorm ((f t - f (g (prf t))) + -(f s - f (g (prf t)))) 2 μ := by
          congr 1; abel
      _ ≤ eLpNorm (f t - f (g (prf t))) 2 μ + eLpNorm (-(f s - f (g (prf t)))) 2 μ :=
          eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal (ε * Fn) + ENNReal.ofReal (ε * Fn) := by
          rw [eLpNorm_neg]; exact add_le_add e1 e2
      _ ≤ ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)

end Net

private lemma log_one_add_le {x : ℝ} (hx : 1 ≤ x) : Real.log (1 + x) ≤ Real.log 2 + Real.log x := by
  rw [← Real.log_mul two_ne_zero (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

/-- The sigma-radius net still has library complexity at most `34 Kₙ`.
The extra `log(b/σ)` in its cardinal bound is already part of `Kₙ`, as defined
by CCK (2016), p. 3636, and used in Step 1, p. 3639. The disclosed packing
constant and numerical factor34 are retained. -/
theorem rateComplexity_sigmaNet_le_vcComplexity {p m n : ℕ} {A b sig v : ℝ} (hm : 0 < m)
    (hn : 0 < n)
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hp : (p : ℝ) ≤ m * (3 * (A * b / sig) * √(n : ℝ)) ^ v) :
    rateComplexity p n A v ≤ 34 * vcComplexity m n A b sig v := by
  have hb : 0 < b := hsig.trans_le hsigb
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ v := by linarith
  set a := Real.log A with hadef
  set ℓ := Real.log n with hldef
  have ha : 1 ≤ a := by
    rw [hadef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hA
  have hl0 : 0 ≤ ℓ := Real.log_natCast_nonneg n
  have hbs : 1 ≤ b / sig := (one_le_div hsig).2 hsigb
  have hlog : Real.log (A * b / sig) = a + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (by positivity)]
  have hbs0 : 0 ≤ Real.log (b / sig) := Real.log_nonneg hbs
  have hm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  set M := max ℓ (Real.log (A * b / sig)) with hMdef
  have hMa : a ≤ M := le_max_of_le_right (by rw [hlog]; linarith)
  have hMl : ℓ ≤ M := le_max_left _ _
  set k := vcComplexity m n A b sig v with hkdef
  have hk : k = Real.log m + v * M := rfl
  have hva : v * a ≤ v * M := mul_le_mul_of_nonneg_left hMa hv0
  have hvl : v * ℓ ≤ v * M := mul_le_mul_of_nonneg_left hMl hv0
  have hv_va : v ≤ v * a := le_mul_of_one_le_right hv0 ha
  have ha_va : a ≤ v * a := le_mul_of_one_le_left (by linarith) hv
  have hl_vl : ℓ ≤ v * ℓ := le_mul_of_one_le_left hl0 hv
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  -- `log p ≤ 4k`
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hR0 : 0 < A * b / sig := by positivity
  have hRM : Real.log (A * b / sig) ≤ M := le_max_right _ _
  have hvR : v * Real.log (A * b / sig) ≤ v * M :=
    mul_le_mul_of_nonneg_left hRM hv0
  have hlogp : Real.log p ≤ Real.log m +
      v * (Real.log 3 + Real.log (A * b / sig) + ℓ / 2) := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · rw [hp0, Nat.cast_zero, Real.log_zero]
      have hR : 0 ≤ Real.log (A * b / sig) := by rw [hlog]; positivity
      have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      positivity
    · have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
      refine (Real.log_le_log hp' hp).trans (le_of_eq ?_)
      rw [Real.log_mul hm'.ne' (by positivity), Real.log_rpow (by positivity),
        Real.log_mul (by positivity) (Real.sqrt_pos.2 hn').ne',
        Real.log_mul (by norm_num) hR0.ne', Real.log_sqrt hn'.le]
  have hmax : max 1 (Real.log p) ≤ 4 * k := by
    refine max_le (by nlinarith) ?_
    have h3v := mul_le_mul_of_nonneg_left hlog3 hv0
    have h2v := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) hv0
    nlinarith
  -- the remaining terms
  have hAv : 1 ≤ A ^ v := Real.one_le_rpow hA1 hv0
  have h2Av : 1 ≤ (2 * A) ^ (2 * v) := Real.one_le_rpow (by linarith) (by linarith)
  have h4Av : 1 ≤ (4 * A) ^ (2 * v) := Real.one_le_rpow (by linarith) (by linarith)
  have t1 : Real.log (1 + A ^ v) ≤ Real.log 2 + v * a := by
    have := log_one_add_le hAv
    rwa [Real.log_rpow hA0] at this
  have t2 : Real.log (1 + (2 * A) ^ (2 * v)) ≤ Real.log 2 + 2 * v * (Real.log 2 + a) := by
    have := log_one_add_le h2Av
    rwa [Real.log_rpow (by positivity), Real.log_mul two_ne_zero hA0.ne'] at this
  have t3 : Real.log (1 + (4 * A) ^ (2 * v)) ≤ Real.log 2 + 2 * v * (2 * Real.log 2 + a) := by
    have := log_one_add_le h4Av
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rwa [Real.log_rpow (by positivity), Real.log_mul (by norm_num) hA0.ne', h4] at this
  unfold rateComplexity
  nlinarith


universe u w

section Modulus

variable {S : Type*} [MeasurableSpace S] {T : Type w} {p : ℕ}

private lemma gaussModulus_sigma_threshold_le {m n : ℕ} (hn : 0 < n)
    {A b sig v K₀ : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hK₀ : 0 ≤ K₀) :
    K₀ * (sig * (√(n : ℝ))⁻¹ * (√(Real.log (1 + A ^ v)) +
      √(v * Real.log (b / (sig * (√(n : ℝ))⁻¹))) + 2 * √v)) +
      sig * (√(n : ℝ))⁻¹ * √(2 * Real.log n) ≤
        (5 * K₀ + 2) * (sig * (√(n : ℝ))⁻¹) * √(vcComplexity m n A b sig v) := by
  set k := vcComplexity m n A b sig v with hk
  have hb : 0 < b := hsig.trans_le hsigb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA
  have ha : 1 ≤ Real.log A := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hA
  have hv0 : 0 ≤ v := by linarith
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hbs : 1 ≤ b / sig := (one_le_div hsig).2 hsigb
  have hlog : Real.log (A * b / sig) = Real.log A + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (div_pos hb hsig).ne']
  have hbs0 : 0 ≤ Real.log (b / sig) := Real.log_nonneg hbs
  set M := max (Real.log n) (Real.log (A * b / sig)) with hM
  have hMa : Real.log A ≤ M := le_max_of_le_right (by rw [hlog]; linarith)
  have hMl : Real.log n ≤ M := le_max_left _ _
  have hkdef : k = Real.log m + v * M := rfl
  have hva : v * Real.log A ≤ k := by
    rw [hkdef]
    nlinarith [mul_le_mul_of_nonneg_left hMa hv0]
  have hvl : v * Real.log n ≤ k := by
    rw [hkdef]
    nlinarith [mul_le_mul_of_nonneg_left hMl hv0]
  have hvk : v ≤ k := by nlinarith
  have hlk : Real.log n ≤ k := by nlinarith
  have hk0 : 0 ≤ k := by linarith
  have hAv : 1 ≤ A ^ v := Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ)]) hv0
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h1 : Real.log (1 + A ^ v) ≤ (9 / 4) * k := by
    have he : Real.log (1 + A ^ v) ≤ Real.log (2 * A ^ v) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_rpow hA0] at he
    nlinarith
  have hsq9 : √((9 / 4) * k) = (3 / 2) * √k := by
    rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have e1 : √(Real.log (1 + A ^ v)) ≤ (3 / 2) * √k :=
    hsq9 ▸ Real.sqrt_le_sqrt h1
  have hratio : b / (sig * (√(n : ℝ))⁻¹) = (b / sig) * √(n : ℝ) := by
    field_simp [hsig.ne', hs.ne']
  have hbsM : Real.log (b / sig) ≤ M := le_max_of_le_right (by rw [hlog]; linarith)
  have hvbs : v * Real.log (b / sig) ≤ k := by
    rw [hkdef]
    nlinarith [mul_le_mul_of_nonneg_left hbsM hv0]
  have e2 : √(v * Real.log (b / (sig * (√(n : ℝ))⁻¹))) ≤ (3 / 2) * √k := by
    refine hsq9 ▸ Real.sqrt_le_sqrt ?_
    rw [hratio, Real.log_mul (div_pos hb hsig).ne' hs.ne', Real.log_sqrt hn'.le]
    nlinarith
  have e3 : 2 * √v ≤ 2 * √k := by gcongr
  have hsq4 : √(4 * k) = 2 * √k := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have e4 : √(2 * Real.log n) ≤ 2 * √k := by
    rw [← hsq4]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsum : √(Real.log (1 + A ^ v)) +
      √(v * Real.log (b / (sig * (√(n : ℝ))⁻¹))) + 2 * √v ≤ 5 * √k := by linarith
  calc _ ≤ K₀ * (sig * (√(n : ℝ))⁻¹ * (5 * √k)) +
      sig * (√(n : ℝ))⁻¹ * (2 * √k) := by gcongr
    _ = _ := by ring

/-- The selected-net Gaussian modulus at source scale `σ√(Kₙ/n)`,
following CCK (2016), Step 2, display (11), p. 3639. The class net has radius
`σ/√n`, while its envelope L2 norm is bounded by b; no false `‖F‖₂≤σ` premise
is introduced. The explicit threshold is `(5K₀+2)σ√(Kₙ/n)` and probability1/n.
This is the modulus ALONG THE CHOSEN NET, not the source's literal all-pairs
`𝓕_ε` supremum. It supplies the complete coupling bounds below. Countability,
the Gaussian/increment assumptions and library packing constants are retained. -/
theorem measureReal_gaussModulus_sigma_gt_vcComplexity_le [Countable T] [NeZero p] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFm : Measurable F) (hfF : ∀ t z, |f t z| ≤ F z) (hF2 : MemLp F 2 μ) {A v : ℝ}
    (hVC : IsVCType (range f) F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) {Ω' : Type u}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {G : Ω' → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hvar : ∀ s t, Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ)
    {b sig : ℝ} (hsig : 0 < sig) (hsigb : sig ≤ b) (hFb : (eLpNorm F 2 μ).toReal ≤ b)
    {n : ℕ} (hn : 0 < n) {τ : Fin p → T} {pr : T → Fin p}
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (sig * (√(n : ℝ))⁻¹))
    (m : ℕ) :
    Q.real {ω | (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹)
        * √(SupremumCoupling.vcComplexity m n A b sig v) < ⨆ t, |G ω t - G ω (τ (pr t))|}
      ≤ (n : ℝ)⁻¹ := by
  have := hG.isProbabilityMeasure
  have hb : 0 < b := hsig.trans_le hsigb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hη : 0 < sig * (√(n : ℝ))⁻¹ := by positivity
  have hησ : sig * (√(n : ℝ))⁻¹ ≤ b :=
    (mul_le_of_le_one_right hsig.le (inv_le_one_of_one_le₀
      (Real.one_le_sqrt.2 (by exact_mod_cast hn)))).trans hsigb
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hx : 0 ≤ sig * (√(n : ℝ))⁻¹ * √(2 * Real.log n) := by positivity
  have h := measureReal_gaussModulus_gt_le_of_isVCType μ hfm hFm hfF hF2 hVC hA1
    (by linarith) hG h0 hvar hη hnet hFb hησ hx
  have hexp : Real.exp (-((sig * (√(n : ℝ))⁻¹ * √(2 * Real.log n)) ^ 2
      / (2 * (sig * (√(n : ℝ))⁻¹) ^ 2))) = (n : ℝ)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt (by have := Real.log_natCast_nonneg n; positivity)]
    rw [show (sig * (√(n : ℝ))⁻¹) ^ 2 * (2 * Real.log n) / (2 * (sig * (√(n : ℝ))⁻¹) ^ 2)
      = Real.log n by field_simp]
    rw [Real.exp_neg, Real.exp_log hn']
  rw [hexp] at h
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans h
  simp only [mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt (gaussModulus_sigma_threshold_le hn hA hv hsig hsigb
    (NNReal.coe_nonneg _)) hω

end Modulus


section Covariance

variable {S Ω T : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
  {μ : Measure S} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]

private theorem variance_increment_le_of_covariance {f : T → S → ℝ} {G : Ω → T → ℝ}
    (hf : ∀ t, MemLp (f t) 2 μ) (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ) (s t : T) :
    Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ := by
  have hcov' : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] = cov[f s, f t; μ] :=
    fun s t => (hcov s t).trans (covariance_eq_sub (hf s) (hf t)).symm
  have hs := (hG.hasGaussianLaw_eval s).memLp_two
  have ht := (hG.hasGaussianLaw_eval t).memLp_two
  have hGdiff : MemLp (fun ω => G ω s - G ω t) 2 Q := hs.sub ht
  have hFdiff : MemLp (fun x => f s x - f t x) 2 μ := (hf s).sub (hf t)
  have he : cov[fun ω => G ω s - G ω t, fun ω => G ω s - G ω t; Q] =
      cov[fun x => f s x - f t x, fun x => f s x - f t x; μ] := by
    rw [covariance_fun_sub_fun_sub hs ht hs ht,
      covariance_fun_sub_fun_sub (hf s) (hf t) (hf s) (hf t)]
    simp_rw [hcov']
  rw [← covariance_self (X := fun ω => G ω s - G ω t) hGdiff.aemeasurable, he,
    covariance_self (X := fun x => f s x - f t x) hFdiff.aemeasurable,
    variance_eq_sub hFdiff]
  exact sub_le_self _ (sq_nonneg _)

end Covariance

private lemma toReal_eLpNorm_two_le_of_integral_rpow_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {F : S → ℝ} (hFm : Measurable F) {q b : ℝ} (hq : 2 ≤ q)
    (hb : 0 ≤ b) (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q) :
    (eLpNorm F 2 μ).toReal ≤ b := by
  have hq0 : 0 < q := by linarith
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hq
  have h1 : eLpNorm F 2 μ ≤ eLpNorm F (ENNReal.ofReal q) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le h2q
  have h2 : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hFm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    have hl : ∫⁻ x, ‖F x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, |F x| ^ q ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFq (Eventually.of_forall fun x => by positivity)]
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
    rw [hl]
    calc ENNReal.ofReal (∫ x, |F x| ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (b ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmq) (by positivity)
      _ = ENNReal.ofReal b := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
            Real.rpow_rpow_inv hb hq0.ne']
  exact ENNReal.toReal_le_of_le_ofReal hb (h1.trans h2)

private lemma multiplierCouplingRate_mono {b sig L L' γ q : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (hsig : 0 ≤ sig) (hγ : 0 < γ) (hL : 0 ≤ L) (hLL : L ≤ L') :
    multiplierCouplingRate b sig L γ q n ≤ multiplierCouplingRate b sig L' γ q n := by
  unfold multiplierCouplingRate
  apply add_le_add
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLL hb) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL hLL (by norm_num))
      (mul_nonneg hb hsig)


section Couplings

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type u} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- Complete CCK (2016), Theorem 2.3 coupling bound (p. 3637) at Gaussian
scale `σ√(Kₙ/n)`, using the source `σ/√n` net of Step 1, p. 3639. The net is
constructed before its Gaussian dimension; centered Gaussian matching covariance,
common-a.e. whole-path repair, countability and actual supremum measurability
are preserved. No B*g law, matrix factor or Gaussian modulus tail is assumed.

The modulus estimate is along this selected net, sufficient for the complete
coupling, not the literal all-pairs `𝓕_ε` assertion of source display (11).
Shift error2η, library packing constants,34Kₙ, explicit rate constants and the
disclosed small-sample probability constant remain. Library q>=3 with explicit
moments differs from source q>=4; the full source approximation condition(A)
is not derived here. -/
theorem exists_efronSup_coupled_sigma_gaussian_ae [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (σc : Fin m → T) {η : ℝ} (hσc : ∀ t, ∃ j, |c t - c (σc j)| ≤ η)
    (hKn : (34 * vcComplexity m n A b sig v) ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (hGbdd : ∀ᵐ ω' ∂Q, BddAbove (range fun t => |G ω' t|))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q) :
    ∃ (p : ℕ) (τ : Fin p → T) (pr : T → Fin p), 0 < p ∧
      (p : ℝ) ≤ m * (3 * (A * b / sig) * √(n : ℝ)) ^ v ∧
      (∀ t, |c t - c (τ (pr t))| ≤ 2 * η) ∧
      (∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (sig * (√(n : ℝ))⁻¹)) ∧
      rateComplexity p n A v ≤ 34 * vcComplexity m n A b sig v ∧
      ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
          (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (efronSpace μ n).real {ω | 4 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹)
                * √(vcComplexity m n A b sig v)
              + 2 * efronTailRateConst.{w} *
                efronCouplingRate b sig (34 * vcComplexity m n A b sig v) γ q n
              < |efronSupMap c f ω.1 - W ω|}
            ≤ (4 + SupremumCoupling.nonnegDevConst 1 (q / 3)) * γ + efronSmallSampleConst / n
              + (n : ℝ)⁻¹ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hv0 : 0 ≤ v := by linarith
  have hFb := toReal_eLpNorm_two_le_of_integral_rpow_le hFm (by linarith) hb.le hFq hmq
  obtain ⟨p, τ, pr, hp, hpb, hc, hnet⟩ :=
    exists_supremumNet_sigma μ hfm hFm hfF hF2 hA1 hv0 hVC hb hFb hsig hsigb hn σc hσc
  have hm : 0 < m := by
    obtain ⟨t₀⟩ := ‹Nonempty T›
    exact Fin.pos (hσc t₀).choose
  have hL := rateComplexity_sigmaNet_le_vcComplexity hm hn hA hv hsig hsigb hpb
  have : NeZero p := ⟨hp.ne'⟩
  have hfL2 : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))
  have hGvar : ∀ s t, Var[fun ω' => G ω' s - G ω' t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ :=
    variance_increment_le_of_covariance hfL2 hG hGcov
  have h11 := measureReal_gaussModulus_sigma_gt_vcComplexity_le μ hfm hFm hfF hF2 hVC
    hA hv hG hG0 hGvar hsig hsigb hFb hn hnet m
  have hD' : ∀ᵐ ω' ∂Q, ∀ t, |G ω' t - G ω' (τ (pr t))| ≤
      ⨆ t, |G ω' t - G ω' (τ (pr t))| := by
    filter_upwards [hGbdd] with ω' hω t
    obtain ⟨M, hM⟩ := hω
    refine le_ciSup (f := fun t => |G ω' t - G ω' (τ (pr t))|) ⟨M + M, ?_⟩ t
    rintro _ ⟨s, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hM ⟨s, rfl⟩) (hM ⟨τ (pr s), rfl⟩))
  have hL0 : 0 ≤ rateComplexity p n A v :=
    le_trans zero_le_one (one_le_rateComplexity (zero_le_one.trans hA1) hv0)
  have hL3 : rateComplexity p n A v ^ 3 ≤ n := (pow_le_pow_left₀ hL0 hL 3).trans hKn
  have hnetb : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤
      ENNReal.ofReal (b * (√(n : ℝ))⁻¹) := fun t => (hnet t).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsigb (by positivity)))
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_efronCouplingRate_gaussian_ae
    hfm hFm hF0 hfF hF2 hq hb hFq hmq hsig.le hsigb hf2 hf3 hf4i hf4 hA1 hv0 hVC hc
    (hG.comp_right τ) (fun j => hG0 (τ j)) (fun j k => hGcov (τ j) (τ k)) hZ hD'
    (by positivity) h11 hnetb hL3 hγ hγ1
  refine ⟨p, τ, pr, hp, hpb, hc, hnet, hL, W, hW, hlaw, ?_⟩
  apply le_trans (measureReal_mono ?_) hbad
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have hmono := SupremumCoupling.efronCouplingRate_mono (q := q) (n := n) hb.le hsig.le hγ hL0 hL
  have hnonneg := mul_nonneg zero_le_two SupremumCoupling.efronTailRateConst_nonneg.{w}
  have hrate := mul_le_mul_of_nonneg_left hmono hnonneg
  linarith

/-- Complete CCK (2016), Theorem 2.2 multiplier coupling bound (p. 3637)
with selected-net Gaussian term at source scale `σ√(Kₙ/n)`, from the `σ/√n`
net of Step 1, p. 3639. The target is an arbitrary centered Gaussian process
with the data covariance, a.s. bounded whole paths and the stated measurable
supremum. The Gaussian factor law and actual modulus bound are derived.

The disclosed sufficient sample condition etaConst*34Kₙ<=n is retained from the
fixed-net multiplier theorem. Library q>=2, packing/34Kₙ and explicit constants
also remain distinct from source (A)-(C), p. 3635. This controls the selected
net increments and the COMPLETE coupling output, not the source's literal
all-pairs display (11). No uncountable nonseparable assertion is made. -/
theorem exists_multiplierSup_coupled_sigma_gaussian_ae [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 2 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (σc : Fin m → T) {η : ℝ} (hσc : ∀ t, ∃ j, |c t - c (σc j)| ≤ η)
    (hSample : etaConst * (34 * vcComplexity m n A b sig v) ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (hGbdd : ∀ᵐ ω' ∂Q, BddAbove (range fun t => |G ω' t|))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q) :
    ∃ (p : ℕ) (τ : Fin p → T) (pr : T → Fin p), 0 < p ∧
      (p : ℝ) ≤ m * (3 * (A * b / sig) * √(n : ℝ)) ^ v ∧
      (∀ t, |c t - c (τ (pr t))| ≤ 2 * η) ∧
      (∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (sig * (√(n : ℝ))⁻¹)) ∧
      rateComplexity p n A v ≤ 34 * vcComplexity m n A b sig v ∧
      ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
          (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (multiplierSpace μ n).real {ω | 2 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹)
                * √(vcComplexity m n A b sig v)
              + envMultRateConst.{w} *
                multiplierCouplingRate b sig (34 * vcComplexity m n A b sig v) γ q n
              < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
            ≤ 2 * γ + 4 / n
              + (n : ℝ)⁻¹ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hv0 : 0 ≤ v := by linarith
  have hFb := toReal_eLpNorm_two_le_of_integral_rpow_le hFm (by linarith) hb.le hFq hmq
  obtain ⟨p, τ, pr, hp, hpb, hc, hnet⟩ :=
    exists_supremumNet_sigma μ hfm hFm hfF hF2 hA1 hv0 hVC hb hFb hsig hsigb hn σc hσc
  have hm : 0 < m := by
    obtain ⟨t₀⟩ := ‹Nonempty T›
    exact Fin.pos (hσc t₀).choose
  have hL := rateComplexity_sigmaNet_le_vcComplexity hm hn hA hv hsig hsigb hpb
  have : NeZero p := ⟨hp.ne'⟩
  have hfL2 : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))
  have hGvar : ∀ s t, Var[fun ω' => G ω' s - G ω' t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ :=
    variance_increment_le_of_covariance hfL2 hG hGcov
  have h11 := measureReal_gaussModulus_sigma_gt_vcComplexity_le μ hfm hFm hfF hF2 hVC
    hA hv hG hG0 hGvar hsig hsigb hFb hn hnet m
  have hD' : ∀ᵐ ω' ∂Q, ∀ t, |G ω' t - G ω' (τ (pr t))| ≤
      ⨆ t, |G ω' t - G ω' (τ (pr t))| := by
    filter_upwards [hGbdd] with ω' hω t
    obtain ⟨M, hM⟩ := hω
    refine le_ciSup (f := fun t => |G ω' t - G ω' (τ (pr t))|) ⟨M + M, ?_⟩ t
    rintro _ ⟨s, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hM ⟨s, rfl⟩) (hM ⟨τ (pr s), rfl⟩))
  have hL0 : 0 ≤ rateComplexity p n A v :=
    le_trans zero_le_one (one_le_rateComplexity (zero_le_one.trans hA1) hv0)
  have hSampleL : etaConst * rateComplexity p n A v ≤ n :=
    (mul_le_mul_of_nonneg_left hL (zero_le_one.trans one_le_etaConst)).trans hSample
  have hnetb : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤
      ENNReal.ofReal (b * (√(n : ℝ))⁻¹) := fun t => (hnet t).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsigb (by positivity)))
  obtain ⟨W, hW, hlaw, hbad⟩ :=
      SupremumCoupling.exists_multiplierSup_coupled_multiplierCouplingRate_gaussian_ae
    hfm hFm hF0 hfF hF2 hq hb hFq hmq hsig.le hsigb hf2 hf4i hf4 hA1 hv0 hVC hc
    (hG.comp_right τ) (fun j => hG0 (τ j)) (fun j k => hGcov (τ j) (τ k)) hZ hD'
    (by positivity) h11 hn hnetb hSampleL hγ hγ1
  refine ⟨p, τ, pr, hp, hpb, hc, hnet, hL, W, hW, hlaw, ?_⟩
  apply le_trans (measureReal_mono ?_) hbad
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have hmono := multiplierCouplingRate_mono (q := q) (n := n) hb.le hsig.le hγ hL0 hL
  have hC : 0 ≤ envMultRateConst.{w} := by unfold envMultRateConst; positivity
  have hrate := mul_le_mul_of_nonneg_left hmono hC
  linarith

end Couplings

end

end EmpiricalProcess.SupremumCoupling
