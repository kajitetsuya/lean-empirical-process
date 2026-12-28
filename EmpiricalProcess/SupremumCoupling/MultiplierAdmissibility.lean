/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.MultiplierMoments
import EmpiricalProcess.SupremumCoupling.MultiplierDataMoments

/-!
# Original source complexity for CCK multiplier coupling

CCK (2016), Theorem 2.2, p. 3637, uses K<=n. Net constants are absorbed
into the radius. A proper second-moment fallback handles the complementary
coarse linear regime and preserves the original bootstrap joint law.
-/

namespace EmpiricalProcess.SupremumCoupling

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric SupremumCoupling
  GaussianComparison SupremumGaussianApprox
open scoped ENNReal NNReal unitInterval

universe u w

private theorem ordinaryCouplingRate_scales {b K γ q c : ℝ} {n : ℕ}
    (hb : 0 < b) (hK : 1 ≤ K) (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hq : 0 < q) (hc : 1 ≤ c) (hnK : (n : ℝ) ≤ c * K) :
    let D := b * K / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))
    b * √(n : ℝ) ≤ c * √γ * D ∧ b * √K ≤ √c * √γ * D := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hrootn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hrootg : 0 < √γ := Real.sqrt_pos.2 hγ
  have hrootc : 0 < √c := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hc)
  have hrootK : 0 < √K := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hK)
  have hγq : γ ^ (1 / q) ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by positivity)
  have hγroot : γ ≤ √γ := by
    apply (Real.le_sqrt hγ.le hγ.le).2
    nlinarith
  have hdenγ : γ ^ (1 + 1 / q) ≤ √γ := by
    rw [Real.rpow_add hγ, Real.rpow_one]
    exact (mul_le_of_le_one_right hγ.le hγq).trans hγroot
  have hdenn : (n : ℝ) ^ (1 / 2 - 1 / q) ≤ √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have hqinv := one_div_pos.2 hq
    linarith
  have hden := mul_le_mul hdenγ hdenn (by positivity) (Real.sqrt_nonneg γ)
  have hD : b * K / (√γ * √(n : ℝ)) ≤
      b * K / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q)) :=
    div_le_div_of_nonneg_left (mul_nonneg hb.le hK0) (by positivity) hden
  have hnSq := Real.mul_self_sqrt hn0.le
  have hKSq := Real.mul_self_sqrt hK0
  have hcK : √(n : ℝ) ≤ √c * √K := by
    calc _ ≤ √(c * K) := Real.sqrt_le_sqrt hnK
      _ = _ := Real.sqrt_mul (zero_le_one.trans hc) _
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity))
    have hcn := mul_le_mul_of_nonneg_left hnK hb.le
    field_simp
    nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity))
    have h := mul_le_mul_of_nonneg_left hcK
      (by positivity : 0 ≤ b * √K)
    field_simp
    nlinarith

private theorem integral_sq_cap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 P) {a : ℝ} (ha : 0 ≤ a)
    (hNorm : eLpNorm X 2 P ≤ ENNReal.ofReal a) :
    (∫ ω, X ω ^ 2 ∂P) ≤ a ^ 2 := by
  rw [eLpNorm_two_eq_ofReal_sqrt hX] at hNorm
  have hs := (ENNReal.ofReal_le_ofReal_iff ha).1 hNorm
  have hsq := Real.sq_sqrt (integral_nonneg (μ := P) fun ω => sq_nonneg (X ω))
  have hs0 := Real.sqrt_nonneg (∫ ω, X ω ^ 2 ∂P)
  nlinarith

private theorem square_markov_comparison {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X W : Ω → ℝ} {c0 b K γ q c B : ℝ} {n : ℕ}
    (hX : MemLp (fun ω => X ω - c0) 2 P) (hW : MemLp (fun ω => W ω - c0) 2 P)
    (hb : 0 < b) (hK : 1 ≤ K) (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hq : 0 < q) (hc : 1 ≤ c) (hnK : (n : ℝ) ≤ c * K) (hB : 0 ≤ B)
    (hNX : eLpNorm (fun ω => X ω - c0) 2 P ≤ ENNReal.ofReal (2 * b * √(n : ℝ)))
    (hNW : eLpNorm (fun ω => W ω - c0) 2 P ≤ ENNReal.ofReal (B * b * √K)) :
    P.real {ω | (1 + 4 * c + 2 * B * √c) *
      (b * K / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))) < |X ω - W ω|} ≤ γ := by
  let D := b * K / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))
  let R := 1 + 4 * c + 2 * B * √c
  have hD : 0 < D := by dsimp [D]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hS1, hS2⟩ := ordinaryCouplingRate_scales hb hK hn hγ hγ1 hq hc hnK
  change b * √(n : ℝ) ≤ c * √γ * D at hS1
  change b * √K ≤ √c * √γ * D at hS2
  have hZMem : MemLp (fun ω => X ω - W ω) 2 P := by
    convert hX.sub hW using 1
    funext ω
    simp only [Pi.sub_apply]
    ring
  have hIX := integral_sq_cap hX (by positivity) hNX
  have hIW := integral_sq_cap hW (by positivity) hNW
  have hPoint : ∀ ω, (X ω - W ω) ^ 2 ≤
      2 * (X ω - c0) ^ 2 + 2 * (W ω - c0) ^ 2 := by
    intro ω
    nlinarith [sq_nonneg ((X ω - c0) + (W ω - c0))]
  have hI := integral_mono hZMem.integrable_sq
    ((hX.integrable_sq.const_mul 2).add (hW.integrable_sq.const_mul 2)) hPoint
  have hI' := hI.trans_eq (integral_add (hX.integrable_sq.const_mul 2)
    (hW.integrable_sq.const_mul 2))
  rw [integral_const_mul, integral_const_mul] at hI' 
  have hs1 := pow_le_pow_left₀ (by positivity : 0 ≤ b * √(n : ℝ)) hS1 2
  have hs2 := pow_le_pow_left₀ (by positivity : 0 ≤ b * √K) hS2 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hIX hs1
  rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hK)] at hIW hs2
  simp only [mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt (zero_le_one.trans hc)] at hs1 hs2
  have hConst : 8 * c ^ 2 + 2 * B ^ 2 * c ≤ R ^ 2 := by
    dsimp [R]
    have hs := Real.sq_sqrt (zero_le_one.trans hc)
    nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * c) (by positivity : 0 ≤ 2 * B * √c)]
  have hCap : (∫ ω, (X ω - W ω) ^ 2 ∂P) ≤ γ * (R * D) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hConst (by positivity : 0 ≤ γ * D ^ 2)
    have hs1mul := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 8)
    have hs2mul := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 2 * B ^ 2)
    nlinarith
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω => sq_nonneg (X ω - W ω)) hZMem.integrable_sq ((R * D) ^ 2)
  have hRD0 : 0 ≤ R * D := (mul_pos hR hD).le
  have hEvent : {ω | R * D < |X ω - W ω|} ⊆ {ω | (R * D) ^ 2 ≤ (X ω - W ω) ^ 2} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have hs := sq_abs (X ω - W ω)
    nlinarith [abs_nonneg (X ω - W ω)]
  have hMono : P.real {ω | R * D < |X ω - W ω|} ≤
      P.real {ω | (R * D) ^ 2 ≤ (X ω - W ω) ^ 2} := measureReal_mono hEvent
  have hMul := mul_le_mul_of_nonneg_left hMono (sq_nonneg (R * D))
  have hPos : 0 < (R * D) ^ 2 := pow_pos (mul_pos hR hD) 2
  change P.real {ω | R * D < |X ω - W ω|} ≤ γ
  have hFinal : (R * D) ^ 2 * P.real {ω | R * D < |X ω - W ω|} ≤
      (R * D) ^ 2 * γ := by
    calc _ ≤ ∫ ω, (X ω - W ω) ^ 2 ∂P := hMul.trans hMarkov
      _ ≤ γ * (R * D) ^ 2 := hCap
      _ = (R * D) ^ 2 * γ := mul_comm _ _
  exact le_of_mul_le_mul_left hFinal hPos

private theorem exists_multiplier_indep_of_law {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω)) =
        (Measure.pi fun _ : Fin n => μ).prod ν := by
  obtain ⟨g, hg, hgν⟩ := Measure.exists_measurable_map_eq ν
  refine ⟨fun ω => g ω.2, hg.comp measurable_snd, ?_⟩
  have hfst : ((Measure.pi fun _ : Fin n => μ).prod (gaussPi (Fin n))).map Prod.fst =
      Measure.pi fun _ : Fin n => μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h := Measure.map_prod_map ((Measure.pi fun _ : Fin n => μ).prod (gaussPi (Fin n)))
    (volume : Measure I) measurable_fst hg
  rw [hfst, hgν] at h
  rw [h]
  rfl

private theorem le_vcComplexity {A b sig v : ℝ} {m n : ℕ}
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b) :
    v ≤ vcComplexity m n A b sig v ∧ Real.log n ≤ vcComplexity m n A b sig v := by
  let M := max (Real.log n) (Real.log (A * b / sig))
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hb : 0 < b := hsig.trans_le hsigb
  have hlogA : 1 ≤ Real.log A := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hA
  have hlogRatio : 0 ≤ Real.log (b / sig) :=
    Real.log_nonneg ((one_le_div hsig).2 hsigb)
  have he : Real.log (A * b / sig) = Real.log A + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (div_pos hb hsig).ne']
  have hM1 : 1 ≤ M := le_max_of_le_right (by rw [he]; linarith)
  have hM0 : 0 ≤ M := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hVM : v * M ≤ vcComplexity m n A b sig v := by
    dsimp [M, vcComplexity]
    exact le_add_of_nonneg_left (Real.log_natCast_nonneg m)
  refine ⟨(le_mul_of_one_le_right hv0 hM1).trans hVM, ?_⟩
  exact (le_max_left _ _).trans ((le_mul_of_one_le_left hM0 hv).trans hVM)

private theorem vcComplexity_two_A_le {A b sig v : ℝ} {m n : ℕ}
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b) :
    vcComplexity m n (2 * A) b sig v ≤ 2 * vcComplexity m n A b sig v := by
  let M := max (Real.log n) (Real.log (A * b / sig))
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hb : 0 < b := hsig.trans_le hsigb
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hv0 : 0 ≤ v := by linarith
  have hKvar := (le_vcComplexity (m := m) (n := n) hA hv hsig hsigb).1
  have he : Real.log (2 * A * b / sig) = Real.log 2 + Real.log (A * b / sig) := by
    rw [show 2 * A * b / sig = 2 * (A * b / sig) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hm : max (Real.log n) (Real.log 2 + Real.log (A * b / sig)) ≤ Real.log 2 + M := by
    apply max_le
    · have h := le_max_left (Real.log n) (Real.log (A * b / sig))
      change Real.log n ≤ Real.log 2 + max (Real.log n) (Real.log (A * b / sig))
      linarith
    · have hbM : Real.log (A * b / sig) ≤ M :=
        le_max_right (Real.log n) (Real.log (A * b / sig))
      linarith
  have ht := mul_le_mul_of_nonneg_left hm hv0
  have hvlog : v * Real.log 2 ≤ v := mul_le_of_le_one_right hv0 hl21
  dsimp [vcComplexity]
  rw [he]
  change Real.log m + v * max (Real.log n) (Real.log 2 + Real.log (A * b / sig)) ≤
    2 * (Real.log m + v * M)
  change v ≤ Real.log m + v * M at hKvar
  nlinarith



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


private theorem delta2_scale {b sig K C γ q : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (hsig : 0 ≤ sig) (hK : 0 < K) (hC : 1 ≤ C) (hγ : 0 < γ) :
    multiplierCouplingRate b sig (C * K) γ q n ≤ C * multiplierCouplingRate b sig K γ q n := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hpow : C ^ (3 / 2 : ℝ) ≤ C ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hC (by norm_num)
  have hinside : b * sig * (C * K) ^ (3 / 2 : ℝ) ≤
      C ^ 2 * (b * sig * K ^ (3 / 2 : ℝ)) := by
    rw [Real.mul_rpow hC0 hK.le]
    have h := mul_le_mul_of_nonneg_right hpow
      (by positivity : 0 ≤ b * sig * K ^ (3 / 2 : ℝ))
    convert h using 1; ring
  have hs : √(b * sig * (C * K) ^ (3 / 2 : ℝ)) ≤
      C * √(b * sig * K ^ (3 / 2 : ℝ)) := by
    calc _ ≤ √(C ^ 2 * (b * sig * K ^ (3 / 2 : ℝ))) := Real.sqrt_le_sqrt hinside
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0]
  unfold multiplierCouplingRate
  have h := div_le_div_of_nonneg_right hs
    (by positivity : 0 ≤ γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 4 : ℝ))
  calc _ ≤ b * (C * K) / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q)) +
      C * √(b * sig * K ^ (3 / 2 : ℝ)) /
        (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 4 : ℝ)) := add_le_add le_rfl h
    _ = _ := by ring

private theorem sigmaModulus_le_delta2 {b sig K γ q : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (_hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hK : 1 ≤ K)
    (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 < q) :
    sig * (√(n : ℝ))⁻¹ * √K ≤ multiplierCouplingRate b sig K γ q n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hroot : √K ≤ K := Real.sqrt_le_iff.2 ⟨hK0, by nlinarith⟩
  have hnum : sig * √K ≤ b * K := mul_le_mul hsigb hroot (Real.sqrt_nonneg _) hb
  have hγpow : γ ^ (1 + 1 / q) ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by positivity)
  have hnpow : (n : ℝ) ^ (1 / 2 - 1 / q) ≤ √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have h := one_div_pos.2 hq
    linarith
  have hd : 0 < γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q) := by positivity
  have hden : γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q) ≤ √(n : ℝ) :=
    (mul_le_mul_of_nonneg_right hγpow (by positivity)).trans (by simpa using hnpow)
  have hfirst : sig * (√(n : ℝ))⁻¹ * √K ≤
      b * K / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q)) := by
    calc _ = (sig * √K) / √(n : ℝ) := by ring
      _ ≤ b * K / √(n : ℝ) := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hb hK0) hd hden
  apply hfirst.trans
  unfold multiplierCouplingRate
  exact le_add_of_nonneg_right (by positivity)

/-- A sufficient universal coefficient in the source-K multiplier bound,
CCK (2016), Theorem 2.2, p. 3637. The coarse linear branch uses proper
second moments; net conversion constants enter the radius, not the sample
condition. A universal coefficient is in particular permitted by the
source's q-only constant statement. No optimal constant is asserted. -/
noncomputable def multiplierAdmissibleConst : ℝ :=
  max (4 + 2 * (5 * (subGaussianConst.{u, w} : ℝ) + 2) +
      68 * envMultRateConst.{w})
    (max 5 (1 + 4 * (68 * etaConst) +
      2 * gaussianNormConst.{u, w} * √(68 * etaConst)))

/-- The rate form of CCK (2016), Theorem 2.2, p. 3637, extended to
EVERY positive n and finite native minimal STRICT N_B(eta), p. 3635.
No upper K bound is needed: the good linear regime uses the existing
constructor, and the complementary large-K regime uses proper L2 Markov.
The original source K<=n version is an immediate corollary below.
The actual full multiplier statistic
and original data-times-original-full-target JOINT law are retained. Native
covers/q>=4 norms, sharp caps2/3/4, compatible shifts, mean/FULL covariance,
source(A), common regular version and StandardBorel data remain explicit.
No strengthened net-complexity sample condition or extra independent seed
is imposed. A sufficient universal constant absorbs the coarse branch;
there is no gamma/n, optimized-constant or arbitrary nonseparable claim. -/
theorem exists_multiplierSup_coupled_of_minimalShift_pos
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {Ω : Type u} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig A v : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hMom : ∀ t, (∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2) ∧
      (∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b) ∧ (∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2))
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hVC : HasInternalVCType (range f) F A v) {c : T → ℝ}
    (hcompat : ∀ s t, f s = f t → c s = c t) (ha : HasJointApproximation f c)
    {η : ℝ} (hfinite : shiftCoveringNumber c η ≠ ⊤)
    {G : Ω → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hCov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : HasUniformL2ContinuousPaths μ f G Q) {n : ℕ}
    (hn : 0 < n)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω)) =
        (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω => shiftedSup c (G ω)) ∧
      (multiplierSpace μ n).real {ω | multiplierAdmissibleConst.{u, w} *
        (η + multiplierCouplingRate b sig
          (vcComplexity (shiftCoveringNumber c η).toNat n A b sig v) γ q n) <
            |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|} ≤
        multiplierAdmissibleConst.{u, w} * (γ + (n : ℝ)⁻¹) := by
  classical
  let K := vcComplexity (shiftCoveringNumber c η).toNat n A b sig v
  let C := multiplierAdmissibleConst.{u, w}
  let D := 5 * (subGaussianConst.{u, w} : ℝ) + 2
  let B := gaussianNormConst.{u, w}
  let cLarge := 68 * etaConst
  have hK : 1 ≤ K := one_le_vcComplexity hA hv hsig hsigb
  have : NeZero n := ⟨hn.ne'⟩
  have hq0 : 0 < q := by linarith
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hη : 0 ≤ η := (pos_of_shiftCoveringNumber_ne_top c hfinite).le
  have hDelta : 0 ≤
      multiplierCouplingRate b sig K γ q n := by unfold multiplierCouplingRate; positivity
  have hCgood : 4 + 2 * D + 68 * envMultRateConst.{w} ≤ C := le_max_left _ _
  have hCprob : 5 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCbad : 1 + 4 * cLarge + 2 * B * √cLarge ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := by linarith
  have hB0 : 0 ≤ B := by dsimp [B, gaussianNormConst]; positivity
  have hEta0 : 0 ≤ etaConst := zero_le_one.trans one_le_etaConst
  have hcLarge : 1 ≤ cLarge := by
    have h := one_le_etaConst
    dsimp [cLarge]
    linarith
  have hFunctional := exists_shiftOnRange (f := f) hcompat η
  obtain ⟨centers, hcS⟩ := exists_strictShiftCover_toNat c η hfinite
  have hc : ∀ t, ∃ j, |c t - c (centers j)| ≤ η := fun t =>
    ⟨(hcS t).choose, (hcS t).choose_spec.le⟩
  by_cases hGood : cLarge * K ≤ n
  · have hKcomp := vcComplexity_two_A_le (m := (shiftCoveringNumber c η).toNat)
      (n := n) hA hv hsig hsigb
    have hS : etaConst * (34 * vcComplexity (shiftCoveringNumber c η).toNat
        n (2 * A) b sig v) ≤ n := by
      have h := mul_le_mul_of_nonneg_left hKcomp
        (by positivity : 0 ≤ 34 * etaConst)
      dsimp [cLarge, K] at hGood
      nlinarith
    obtain ⟨W, hW, hLaw, hBad⟩ := exists_multiplierSup_coupled_of_hasInternalVCType
      hfm hFm hF0 hfF hq hb hFb hsig hsigb (fun t => (hMom t).1)
      (fun t => (hMom t).2.2) hA hv hVC centers hc hS hγ hγ1 hG h0 hCov ha huc
    have hKlib0 : 0 ≤ vcComplexity (shiftCoveringNumber c η).toNat n (2 * A) b sig v := by
      have hA2 : Real.exp 1 ≤ 2 * A := by linarith [Real.exp_pos 1]
      exact zero_le_one.trans (one_le_vcComplexity hA2 hv hsig hsigb)
    have hL : 34 * vcComplexity (shiftCoveringNumber c η).toNat n (2 * A) b sig v ≤ 68 * K := by
      dsimp [K]
      linarith
    have hDM := multiplierCouplingRate_mono (q := q) (n := n) hb.le hsig.le hγ (by positivity) hL
    have hDS := delta2_scale (γ := γ) (q := q) (n := n) hb.le hsig.le
      (zero_lt_one.trans_le hK) (by norm_num : (1 : ℝ) ≤ 68) hγ
    have hRate := hDM.trans hDS
    have hroot : √(vcComplexity (shiftCoveringNumber c η).toNat n (2 * A) b sig v) ≤ 2 * √K := by
      apply (Real.sqrt_le_left (by positivity)).2
      rw [mul_pow, Real.sq_sqrt hK0]
      linarith
    have hMod := sigmaModulus_le_delta2 hb.le hsig.le hsigb hK hn hγ hγ1 hq0
    have hD0 : 0 ≤ D := by dsimp [D]; positivity
    have hEnv : 0 ≤ envMultRateConst.{w} := by unfold envMultRateConst; positivity
    refine ⟨W, hW, hLaw, (measureReal_mono ?_).trans (hBad.trans ?_)⟩
    · intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have h1 := mul_le_mul_of_nonneg_left hroot
        (mul_nonneg hD0 (by positivity : 0 ≤ sig * (√(n : ℝ))⁻¹))
      have h2 := mul_le_mul_of_nonneg_left hMod (mul_nonneg zero_le_two hD0)
      have h3 := mul_le_mul_of_nonneg_left hRate hEnv
      have h4 := mul_le_mul_of_nonneg_right hCgood (add_nonneg hη hDelta)
      dsimp [D] at h1 h2 h4
      nlinarith
    · have h1 := mul_le_mul_of_nonneg_right hCprob hγ.le
      have h2 := mul_le_mul_of_nonneg_right hCprob
        (by positivity : 0 ≤ (n : ℝ)⁻¹)
      change _ ≤ C * (γ + (n : ℝ)⁻¹)
      simp only [div_eq_mul_inv] at h1 h2 ⊢
      nlinarith
  · obtain ⟨hZm, _, _, hGmem, hGnorm⟩ := gaussian_shiftedSup_memLp_two
      hfm hFm hfF hq hb hFb hsig hsigb (fun t => (hMom t).1) hA hv hVC
      ha hfinite hG h0 hCov huc n
    have hF2 := (lowerMoments_of_envelopeNorm μ hq hFb).1
    have hF2b := (lowerMoments_of_envelopeNorm μ hq hFb).2.2.2
    obtain ⟨hXm, hXmem, hXnorm⟩ := multiplier_shiftedSup_memLp_two μ hn
      hfm hFm hF0 hfF hF2 hb.le hF2b ha hfinite
    let ν := Q.map fun ω => shiftedSup c (G ω)
    have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZm).2 inferInstance
    obtain ⟨W, hW, hLaw⟩ := exists_multiplier_indep_of_law μ n ν
    have hPair : Measurable (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I =>
        (ω.1.1, W ω)) :=
      (measurable_fst.comp measurable_fst).prodMk hW
    have hWlaw : (multiplierSpace μ n).map W = ν := by
      have h := congrArg (fun P : Measure ((Fin n → S) × ℝ) => P.map Prod.snd) hLaw
      rw [Measure.map_map measurable_snd hPair, Measure.map_snd_prod,
        measure_univ, one_smul] at h
      exact h
    let c0 : ℝ := ⨆ t, c t
    have hg : AEStronglyMeasurable (fun z : ℝ => z - c0) ν := by fun_prop
    have hνmem : MemLp (fun z : ℝ => z - c0) 2 ν :=
      (memLp_map_measure_iff hg hZm).2 hGmem
    have hWP : MeasurePreserving W (multiplierSpace μ n) ν := ⟨hW, hWlaw⟩
    have hWmem := hνmem.comp_measurePreserving hWP
    have hWnorm : eLpNorm (fun ω => W ω - c0) 2 (multiplierSpace μ n) ≤
        ENNReal.ofReal (B * b * √K) := by
      calc _ = eLpNorm (fun z : ℝ => z - c0) 2 ν :=
            eLpNorm_comp_measurePreserving hg hWP
        _ = eLpNorm (fun ω => shiftedSup c (G ω) - c0) 2 Q := eLpNorm_map_measure hg hZm
        _ ≤ _ := hGnorm
    have hnK : (n : ℝ) ≤ cLarge * K := le_of_lt (lt_of_not_ge hGood)
    have hMarkov := square_markov_comparison (multiplierSpace μ n) hXmem hWmem hb hK hn
      hγ hγ1 hq0 hcLarge hnK hB0 hXnorm hWnorm
    have hRf0 : 0 ≤ 1 + 4 * cLarge + 2 * B * √cLarge := by positivity
    have hFirst : 0 ≤ b * K / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q)) := by
      positivity
    have hFirstRate : b * K / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q)) ≤
        multiplierCouplingRate b sig K γ q n := by unfold multiplierCouplingRate;
                                                     exact le_add_of_nonneg_right (by positivity)
    refine ⟨W, hW, hLaw, (measureReal_mono ?_).trans (hMarkov.trans ?_)⟩
    · intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have h1 := mul_le_mul_of_nonneg_left hFirstRate hRf0
      have h2 := mul_le_mul_of_nonneg_right hCbad hDelta
      have h3 : C * multiplierCouplingRate b sig K γ q n ≤
          C * (η + multiplierCouplingRate b sig K γ q n) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hη) hC0
      nlinarith
    · have h1 : γ ≤ C * γ := by nlinarith
      have h2 : 0 ≤ C * (n : ℝ)⁻¹ := mul_nonneg hC0 (by positivity)
      nlinarith

/-- The ORIGINAL source K<=n interface of CCK (2016), Theorem 2.2,
p. 3637, at finite native minimal STRICT N_B(eta), p. 3635. Positive n
follows from K>=1. All native norms/sharp caps, compatible shifts, full
covariance/mean, source(A), common regular version and standard Borel data
are retained; the original full statistic and data-times-target JOINT law
are preserved. Sufficient universal constants are not optimized. -/
theorem exists_multiplierSup_coupled_of_minimalShift
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {Ω : Type u} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig A v : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hMom : ∀ t, (∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2) ∧
      (∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b) ∧ (∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2))
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hVC : HasInternalVCType (range f) F A v) {c : T → ℝ}
    (hcompat : ∀ s t, f s = f t → c s = c t) (ha : HasJointApproximation f c)
    {η : ℝ} (hfinite : shiftCoveringNumber c η ≠ ⊤)
    {G : Ω → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hCov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : HasUniformL2ContinuousPaths μ f G Q) {n : ℕ}
    (hSample : vcComplexity (shiftCoveringNumber c η).toNat n A b sig v ≤ n)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω)) =
        (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω => shiftedSup c (G ω)) ∧
      (multiplierSpace μ n).real {ω | multiplierAdmissibleConst.{u, w} *
        (η + multiplierCouplingRate b sig
          (vcComplexity (shiftCoveringNumber c η).toNat n A b sig v) γ q n) <
            |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|} ≤
        multiplierAdmissibleConst.{u, w} * (γ + (n : ℝ)⁻¹) := by
  have hK : 1 ≤ vcComplexity (shiftCoveringNumber c η).toNat n A b sig v :=
    one_le_vcComplexity hA hv hsig hsigb
  have hn : 0 < n := by
    have h := (zero_lt_one.trans_le hK).trans_le hSample
    exact_mod_cast h
  exact exists_multiplierSup_coupled_of_minimalShift_pos μ hfm hFm hF0 hfF hq hb hFb
    hsig hsigb hMom hA hv hVC hcompat ha hfinite hG h0 hCov huc hn hγ hγ1

end

end EmpiricalProcess.SupremumCoupling
