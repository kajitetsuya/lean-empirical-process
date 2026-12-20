/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Rademacher
import EmpiricalProcess.Donsker.UniformEntropy
import EmpiricalProcess.Donsker.Reduction
import EmpiricalProcess.Donsker.ULLN

/-!
# Asymptotic equicontinuity of VC-subgraph classes

van der Vaart and Wellner (2023), proof of Theorem 2.5.2 (pp. 192–193) for VC-subgraph classes
(Theorems 2.6.7–2.6.8).

## The per-sample bound

At a fixed sample `y` and for any set `S` of pairs from a VC-subgraph class whose sample vectors
are within `θ`, the expected Rademacher supremum is at most `C₁ θ + C₂ √(‖F‖ₙ θ)`, with constants
depending only on the VC-dimension (`exists_lintegral_rademacher_pairs_le`). This combines
Hoeffding's inequality and Corollary 2.2.9 (`exists_lintegral_rademacher_increment_le`), the
uniform entropy bound of Theorem 2.6.7 at the empirical measure
(`exists_packingNumber_evalVec_le`), and the explicit covering-integral bound
(`coveringIntegral_psiExp_two_le`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- If the empirical second moment of the envelope vanishes, all sample vectors vanish. -/
theorem evalVec_eq_zero_of_integral_eq_zero {n : ℕ} (y : Fin n → 𝒳) {F f : 𝒳 → ℝ}
    (hn : 0 < n) (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hfF : ∀ z, |f z| ≤ F z)
    (h0 : ∫ z, F z ^ (2 : ℝ) ∂(empiricalMeasure y) = 0) : evalVec y f = 0 := by
  rw [integral_empiricalMeasure y (hFm.pow_const _)] at h0
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  have hsum : ∑ i, F (y i) ^ (2 : ℝ) = 0 := (mul_eq_zero.1 h0).resolve_left hn'
  have hterm : ∀ i, F (y i) ^ (2 : ℝ) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Real.rpow_nonneg (hF0 _) _).1 hsum i
      (Finset.mem_univ i)
  ext i
  have hFi : F (y i) = 0 := by
    have := hterm i
    rwa [Real.rpow_eq_zero (hF0 _) (by norm_num)] at this
  have : f (y i) = 0 := abs_nonpos_iff.1 ((hfF (y i)).trans hFi.le)
  simp [evalVec_apply, this]

/-- **The per-sample bound** in the proof of Theorem 2.5.2 (p. 193): the expected supremum of the
Rademacher process over pairs whose sample vectors are within `θ` is at most
`C₁ θ + C₂ √(‖F‖ₙ θ)`, with constants depending only on the VC-dimension. -/
theorem exists_lintegral_rademacher_pairs_le (V : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {n : ℕ} (y : Fin n → 𝒳) (𝓖 : Set (𝒳 → ℝ))
      (F : 𝒳 → ℝ), 0 < n → Measurable F → (∀ z, 0 ≤ F z) → (∀ f ∈ 𝓖, Measurable f) →
      (∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z) →
      (∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V) →
      ∀ (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ))), (∀ p ∈ S, p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖) →
      ∀ θ : ℝ≥0, 0 < θ → (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure n) ≤
        ENNReal.ofReal (C₁ * θ + C₂ * Real.sqrt (empEnvNorm y F) * Real.sqrt θ) := by
  obtain ⟨K, hK⟩ := exists_lintegral_rademacher_increment_le
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_packingNumber_evalVec_le (𝒳 := 𝒳) V
  set c : ℝ := (2 : ℝ) * (V + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  set a₀ : ℝ := Real.sqrt (Real.log (1 + K₁) + 2 * c)
  refine ⟨K * a₀, K * 2 * Real.sqrt c, by positivity, by positivity,
    fun {n} y 𝓖 F hn hFm hF0 h𝓖m hF hV S hS θ hθ hθS => ?_⟩
  set A := evalVec y '' 𝓖 with hA
  have hpt : ∀ e : Fin n → Bool,
      (⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ) ≤
        ⨆ a ∈ A, ⨆ b ∈ A, ⨆ (_ : edist a b ≤ θ), ‖∑ i, boolSign (e i) * (a i - b i)‖ₑ :=
    fun e => iSup₂_le fun p hp =>
      le_iSup₂_of_le (evalVec y p.1) ⟨p.1, (hS p hp).1, rfl⟩
        (le_iSup₂_of_le (evalVec y p.2) ⟨p.2, (hS p hp).2, rfl⟩
          (le_iSup_of_le (hθS p hp) le_rfl))
  have hstep := (lintegral_mono hpt).trans (hK n A θ hθ)
  rcases (integral_nonneg fun z => Real.rpow_nonneg (hF0 z) (2 : ℝ) :
      0 ≤ ∫ z, F z ^ (2 : ℝ) ∂(empiricalMeasure y)).eq_or_lt with h0 | hpos
  · -- the envelope vanishes on the sample: every sample vector is `0`
    have hzero : ∀ e : Fin n → Bool,
        (⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ) = 0 := by
      intro e
      refine le_antisymm (iSup₂_le fun p hp => ?_) zero_le
      rw [evalVec_eq_zero_of_integral_eq_zero y hn hFm hF0 (hF _ (hS p hp).1) h0.symm,
        evalVec_eq_zero_of_integral_eq_zero y hn hFm hF0 (hF _ (hS p hp).2) h0.symm]
      simp
    rw [lintegral_congr hzero, lintegral_zero]
    exact zero_le
  · have hN : 0 < empEnvNorm y F := Real.rpow_pos_of_pos hpos _
    have hcov := coveringIntegral_psiExp_two_le (A := A) hN hK₁0.le hc0
      (fun u hu0 hu1 => hK₁ y 𝓖 F hn hFm hF0 h𝓖m hF hV hpos u hu0 hu1) θ
    refine hstep.trans ((mul_le_mul_of_nonneg_left hcov zero_le).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg, Real.sqrt_mul hc0]
    congr 1
    ring

/-! ### Elementary inequalities -/

/-- `C₁ θ + C₂ √N √θ ≤ (C₁ + C₂/(2t)) θ + (C₂ t / 4)(N² + 1)` (two AM-GM steps). -/
theorem amgm_bound {C₁ C₂ N θ t : ℝ} (hC₂ : 0 ≤ C₂) (hN : 0 ≤ N) (hθ : 0 ≤ θ) (ht : 0 < t) :
    C₁ * θ + C₂ * Real.sqrt N * Real.sqrt θ ≤
      (C₁ + C₂ / (2 * t)) * θ + C₂ * t / 4 * (N ^ 2 + 1) := by
  set a := Real.sqrt N
  set b := Real.sqrt θ
  have ha : a ^ 2 = N := Real.sq_sqrt hN
  have hb : b ^ 2 = θ := Real.sq_sqrt hθ
  have h1 : a * b ≤ (t * a ^ 2 + b ^ 2 / t) / 2 := by
    have key : 2 * t * (a * b) ≤ t ^ 2 * a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (t * a - b)]
    have e : (t * a ^ 2 + b ^ 2 / t) / 2 = (t ^ 2 * a ^ 2 + b ^ 2) / (2 * t) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h2 : N ≤ (N ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (N - 1)]
  have h3 : C₂ * (a * b) ≤ C₂ * t / 4 * (N ^ 2 + 1) + C₂ / (2 * t) * θ := by
    calc C₂ * (a * b) ≤ C₂ * ((t * a ^ 2 + b ^ 2 / t) / 2) := mul_le_mul_of_nonneg_left h1 hC₂
      _ = C₂ * t / 2 * N + C₂ / (2 * t) * θ := by rw [ha, hb]; field_simp
      _ ≤ C₂ * t / 4 * (N ^ 2 + 1) + C₂ / (2 * t) * θ := by
          have : C₂ * t / 2 * N ≤ C₂ * t / 2 * ((N ^ 2 + 1) / 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
  calc C₁ * θ + C₂ * a * b = C₁ * θ + C₂ * (a * b) := by ring
    _ ≤ C₁ * θ + (C₂ * t / 4 * (N ^ 2 + 1) + C₂ / (2 * t) * θ) := by linarith
    _ = (C₁ + C₂ / (2 * t)) * θ + C₂ * t / 4 * (N ^ 2 + 1) := by ring

/-- `√D ≤ (D/s + s)/2` on `[0, ∞]`, for `0 < s < ∞`. -/
theorem ennreal_rpow_half_le (D : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    D ^ (1 / 2 : ℝ) ≤ (D / ENNReal.ofReal s + ENNReal.ofReal s) / 2 := by
  by_cases hD : D = ⊤
  · subst hD
    rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_add,
      ENNReal.top_div_of_ne_top (by norm_num)]
    exact le_top
  have hd : 0 ≤ D.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hD, ENNReal.ofReal_rpow_of_nonneg hd (by norm_num),
    ← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_add (by positivity) hs.le,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow]
  have hsq := Real.sq_sqrt hd
  have := sq_nonneg (Real.sqrt D.toReal - s)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_add' _ _ _ hs.ne', le_div_iff₀ hs]
  nlinarith

/-! ### Sample vectors of pairs close in `L₂(P)` -/

/-- If `‖f − g‖_{P,2} < δ`, the sample vectors are within `δ + |ℙₙ(f−g)² − P(f−g)²|^{1/2}`. -/
theorem edist_evalVec_le_of_eLpNorm_lt {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}
    (y : Fin n → 𝒳) {f g : 𝒳 → ℝ} (hfg : MemLp (f - g) 2 P) {δ : ℝ} (hδ : 0 < δ)
    (hlt : eLpNorm (f - g) 2 P < ENNReal.ofReal δ) :
    edist (evalVec y f) (evalVec y g) ≤ ENNReal.ofReal δ +
      ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ ^ (1 / 2 : ℝ) := by
  set m := (n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2
  set I := ∫ z, (f z - g z) ^ 2 ∂P
  -- `I < δ²`
  have hI : I < δ ^ 2 := by
    rw [hfg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hlt
    have h1 := (ENNReal.ofReal_lt_ofReal_iff hδ).1 hlt
    simp only [Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat] at h1
    have hI' : ∫ z, |f z - g z| ^ (2 : ℝ) ∂P = I := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Real.rpow_two, sq_abs]
    rw [hI'] at h1
    have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
    have := Real.rpow_lt_rpow (Real.rpow_nonneg hI0 _) h1 (by norm_num : (0 : ℝ) < 2)
    rwa [← Real.rpow_mul hI0, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two] at this
  -- the squared distance of the sample vectors
  have hdist : dist (evalVec y f) (evalVec y g) = Real.sqrt m := by
    rw [EuclideanSpace.dist_eq]
    congr 1
    simp only [evalVec_apply, Real.dist_eq, sq_abs, m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      exact (Fin.elim0 i)
    rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hm : m ≤ δ ^ 2 + |m - I| := by
    have := le_abs_self (m - I)
    linarith
  have hsqrt : Real.sqrt m ≤ δ + Real.sqrt |m - I| := by
    calc Real.sqrt m ≤ Real.sqrt (δ ^ 2 + |m - I|) := Real.sqrt_le_sqrt hm
      _ ≤ Real.sqrt (δ ^ 2) + Real.sqrt |m - I| :=
          sqrt_add_le_add_sqrt (sq_nonneg _) (abs_nonneg _)
      _ = δ + Real.sqrt |m - I| := by rw [Real.sqrt_sq hδ.le]
  rw [edist_dist, hdist]
  calc ENNReal.ofReal (Real.sqrt m) ≤ ENNReal.ofReal (δ + Real.sqrt |m - I|) :=
        ENNReal.ofReal_le_ofReal hsqrt
    _ = ENNReal.ofReal δ + ‖m - I‖ₑ ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_add hδ.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.eNorm_eq_ofReal_abs]

/-! ### The bound at a fixed sample -/

/-- The uniform deviation of the squared differences, `sup_{f,g} |ℙₙ(f−g)² − P(f−g)²|`. -/
noncomputable def sqDev (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) {n : ℕ} (y : Fin n → 𝒳) : ℝ≥0∞ :=
  ⨆ f ∈ 𝓖, ⨆ g ∈ 𝓖, ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ

/-- The pairs of the class within `δ` in `L₂(P)`. -/
def closePairs (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) (δ : ℝ) : Set ((𝒳 → ℝ) × (𝒳 → ℝ)) :=
  {p | p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖 ∧ eLpNorm (p.1 - p.2) 2 P < ENNReal.ofReal δ}

/-- The class `𝓖_δ` of differences of pairs within `δ`. -/
def closeDiffs (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) (δ : ℝ) : Set (𝒳 → ℝ) :=
  (fun p => p.1 - p.2) '' closePairs P 𝓖 δ

omit [MeasurableSpace 𝒳] in
/-- Rescaling the symmetrized empirical process to sample vectors. -/
theorem ofReal_sqrt_mul_symmetrizedSup_le {n : ℕ} (hn : 0 < n) (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ)))
    (y : Fin n → 𝒳) (e : Fin n → Bool) :
    ENNReal.ofReal (Real.sqrt n) * symmetrizedSup ((fun p => p.1 - p.2) '' S) n (y, e) ≤
      ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ := by
  rw [symmetrizedSup, ENNReal.mul_iSup]
  refine iSup_le fun h => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hh => ?_
  obtain ⟨p, hp, rfl⟩ := hh
  refine le_iSup₂_of_le p hp (le_of_eq ?_)
  rw [← Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← eNorm_mul]
  congr 1
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  simp only [evalVec_apply, Pi.sub_apply, Finset.mul_sum]
  have hinv : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by rw [← mul_inv, hsq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hinv]
  field_simp

/-- **The bound at a fixed sample** (p. 193). Given the per-sample Rademacher bound at `y`
(constants `C₁, C₂`), for `δ, t > 0`:
`√n E_ε ‖ℙₙ°‖_{𝓖_δ} ≤ M₁ (2δ + (Dₙ/δ + δ)/2) + (C₂ t/4)(ℙₙF² + 1)`, with
`M₁ = C₁ + C₂/(2t) + 1` and `Dₙ` the uniform deviation of the squared differences. -/
theorem ofReal_sqrt_mul_lintegral_symmetrizedSup_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (hmem : ∀ f ∈ 𝓖, ∀ g ∈ 𝓖, MemLp (f - g) 2 P) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hper : ∀ (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ))), (∀ p ∈ S, p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖) →
      ∀ θ : ℝ≥0, 0 < θ → (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure n) ≤
        ENNReal.ofReal (C₁ * θ + C₂ * Real.sqrt (empEnvNorm y F) * Real.sqrt θ))
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    ENNReal.ofReal (Real.sqrt n) *
        ∫⁻ e, symmetrizedSup (closeDiffs P 𝓖 δ) n (y, e) ∂(rademacherMeasure n) ≤
      ENNReal.ofReal (C₁ + C₂ / (2 * t) + 1) *
          (2 * ENNReal.ofReal δ + (sqDev P 𝓖 y / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
        ENNReal.ofReal (C₂ * t / 4) *
          (ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, F (y i) ^ 2) + 1) := by
  set S := closePairs P 𝓖 δ with hSdef
  set M₁ := C₁ + C₂ / (2 * t) + 1 with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  set D := sqDev P 𝓖 y
  set R := ENNReal.ofReal M₁ * (2 * ENNReal.ofReal δ + (D / ENNReal.ofReal δ +
    ENNReal.ofReal δ) / 2) + ENNReal.ofReal (C₂ * t / 4) *
      (ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, F (y i) ^ 2) + 1) with hR
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono fun e => ofReal_sqrt_mul_symmetrizedSup_le hn S y e).trans ?_
  set θy := ⨆ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) with hθy
  have hθyD : θy ≤ ENNReal.ofReal δ + D ^ (1 / 2 : ℝ) := by
    refine iSup₂_le fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := hp
    refine (edist_evalVec_le_of_eLpNorm_lt y (hmem _ h1 _ h2) hδ h3).trans
      (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
    exact le_iSup₂_of_le p.1 h1 (le_iSup₂_of_le p.2 h2 le_rfl)
  have hhalf := ennreal_rpow_half_le D hδ
  by_cases htop : θy = ⊤
  · -- then `D = ∞` and the right side is `∞`
    have hD : D = ⊤ := by
      by_contra hD
      have hfin : ENNReal.ofReal δ + D ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
          ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD⟩
      exact hfin (top_le_iff.1 (htop ▸ hθyD))
    have hRtop : R = ⊤ := by
      rw [hR, hD, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_add,
        ENNReal.top_div_of_ne_top (by norm_num), add_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hM₁0).ne', top_add]
    rw [hRtop]
    exact le_top
  -- the radius `θ = θ_y + δ`
  set θ : ℝ≥0 := θy.toNNReal + δ.toNNReal with hθ
  have hθpos : 0 < θ := lt_of_lt_of_le (Real.toNNReal_pos.2 hδ) le_add_self
  have hedist : ∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ := by
    intro p hp
    calc edist (evalVec y p.1) (evalVec y p.2) ≤ θy := le_iSup₂_of_le p hp le_rfl
      _ = (θy.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
      _ ≤ θ := by exact_mod_cast le_self_add
  have hS : ∀ p ∈ S, p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖 := fun p hp => ⟨hp.1, hp.2.1⟩
  set N := empEnvNorm y F with hN
  have hint0 : 0 ≤ ∫ z, F z ^ (2 : ℝ) ∂(empiricalMeasure y) :=
    integral_nonneg fun z => Real.rpow_nonneg (hF0 z) _
  have hN0 : 0 ≤ N := Real.rpow_nonneg hint0 _
  have hN2 : N ^ 2 = (n : ℝ)⁻¹ * ∑ i, F (y i) ^ 2 := by
    rw [hN, empEnvNorm, ← Real.sqrt_eq_rpow, Real.sq_sqrt hint0,
      integral_empiricalMeasure y (hFm.pow_const _)]
    simp only [Real.rpow_two]
  have hθreal : ((θ : ℝ≥0) : ℝ) = θy.toReal + δ := by
    rw [hθ, NNReal.coe_add, ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal _ hδ.le]
  calc ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure n)
      ≤ ENNReal.ofReal (C₁ * θ + C₂ * Real.sqrt N * Real.sqrt θ) := hper S hS θ hθpos hedist
    _ ≤ ENNReal.ofReal (M₁ * θ + C₂ * t / 4 * (N ^ 2 + 1)) := by
        refine ENNReal.ofReal_le_ofReal ((amgm_bound hC₂ hN0 θ.coe_nonneg ht).trans ?_)
        have : (C₁ + C₂ / (2 * t)) * θ ≤ M₁ * θ :=
          mul_le_mul_of_nonneg_right (by rw [hM₁]; linarith) θ.coe_nonneg
        linarith
    _ = ENNReal.ofReal M₁ * (θy + ENNReal.ofReal δ) + ENNReal.ofReal (C₂ * t / 4) *
          (ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, F (y i) ^ 2) + 1) := by
        have hc4 : 0 ≤ C₂ * t / 4 := by positivity
        have e1 : ENNReal.ofReal (M₁ * θ + C₂ * t / 4 * (N ^ 2 + 1)) =
            ENNReal.ofReal M₁ * ENNReal.ofReal θ +
              ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal (N ^ 2) + 1) := by
          rw [ENNReal.ofReal_add (mul_nonneg hM₁0.le θ.coe_nonneg)
              (mul_nonneg hc4 (by positivity)), ENNReal.ofReal_mul hM₁0.le,
            ENNReal.ofReal_mul hc4, ENNReal.ofReal_add (sq_nonneg N) zero_le_one,
            ENNReal.ofReal_one]
        rw [e1, hN2, hθreal, ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,
          ENNReal.ofReal_toReal htop]
    _ ≤ R := by
        rw [hR]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le) le_rfl
        calc θy + ENNReal.ofReal δ ≤ ENNReal.ofReal δ + D ^ (1 / 2 : ℝ) + ENNReal.ofReal δ :=
              add_le_add hθyD le_rfl
          _ ≤ ENNReal.ofReal δ + (D / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2 +
                ENNReal.ofReal δ := by gcongr
          _ = 2 * ENNReal.ofReal δ + (D / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2 := by ring

/-! ### Measurability and expectations -/

theorem measurable_boolSign : Measurable boolSign := measurable_of_countable _

theorem measurable_sqDev (P : Measure 𝒳) {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ f ∈ 𝓖, Measurable f) (n : ℕ) :
    Measurable fun y : Fin n → 𝒳 => sqDev P 𝓖 y := by
  refine Measurable.biSup _ h𝓖c fun f hf => Measurable.biSup _ h𝓖c fun g hg => ?_
  refine ((Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _).sub_const _).enorm
  exact (((h𝓖m f hf).comp (measurable_pi_apply i)).sub
    ((h𝓖m g hg).comp (measurable_pi_apply i))).pow_const 2

/-- `E ℙₙF² = P F²` under the product measure. -/
theorem lintegral_ofReal_empirical_sq {P : Measure 𝒳} [IsProbabilityMeasure P] {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF2 : MemLp F 2 P) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, F (y i) ^ 2) ∂(Measure.pi fun _ : Fin n => P) =
      ENNReal.ofReal (∫ z, F z ^ 2 ∂P) := by
  have hint : Integrable (fun z => F z ^ 2) P := hF2.integrable_sq
  have hterm : ∀ i : Fin n, ∫⁻ y, ENNReal.ofReal (F (y i) ^ 2) ∂(Measure.pi fun _ : Fin n => P)
      = ENNReal.ofReal (∫ z, F z ^ 2 ∂P) := by
    intro i
    have hm : Measurable fun z => ENNReal.ofReal (F z ^ 2) :=
      ENNReal.measurable_ofReal.comp (hFm.pow_const 2)
    rw [show (∫⁻ y, ENNReal.ofReal (F (y i) ^ 2) ∂(Measure.pi fun _ : Fin n => P)) =
        ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂P from
        (measurePreserving_eval (μ := fun _ : Fin n => P) i).lintegral_comp hm,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => sq_nonneg _)]
  have hpt : ∀ y : Fin n → 𝒳, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, F (y i) ^ 2) =
      ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i, ENNReal.ofReal (F (y i) ^ 2) := fun y => by
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  simp_rw [hpt]
  have hmi : ∀ i : Fin n, Measurable fun y : Fin n → 𝒳 => ENNReal.ofReal (F (y i) ^ 2) :=
    fun i => ENNReal.measurable_ofReal.comp ((hFm.pow_const 2).comp (measurable_pi_apply i))
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmi i),
    lintegral_finsetSum _ fun i _ => hmi i]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by exact_mod_cast hn.ne'), ENNReal.ofReal_one, one_mul]

/-! ### The expected modulus -/

/-- The modulus `sup {|𝔾ₙ(f − g)| : f, g ∈ 𝓖, ‖f − g‖_{P,2} < δ}` at a sample. -/
noncomputable def empModulus (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) (δ : ℝ) {n : ℕ}
    (y : Fin n → 𝒳) : ℝ≥0∞ :=
  ⨆ f ∈ 𝓖, ⨆ g ∈ 𝓖, ⨆ (_ : eLpNorm (f - g) 2 P < ENNReal.ofReal δ), ‖empProc P (f - g) y‖ₑ

theorem empModulus_le (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) (δ : ℝ) {n : ℕ} (y : Fin n → 𝒳) :
    empModulus P 𝓖 δ y ≤
      ENNReal.ofReal (Real.sqrt n) * empiricalSup P (closeDiffs P 𝓖 δ) n y := by
  refine iSup₂_le fun f hf => iSup₂_le fun g hg => iSup_le fun hfg => ?_
  have hmem : f - g ∈ closeDiffs P 𝓖 δ :=
    Set.mem_image_of_mem (fun p => p.1 - p.2)
      (show (f, g) ∈ closePairs P 𝓖 δ by
        simp only [closePairs, Set.mem_ofPred_eq]; exact ⟨hf, hg, hfg⟩)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_iSup₂_of_le (f - g) hmem le_rfl) zero_le)
  rw [← Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← eNorm_mul, empProc]
  congr 1
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hinv : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by rw [← mul_inv, hsq]
  have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  rw [hinv]
  field_simp

theorem measurable_empModulus (P : Measure 𝒳) {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ f ∈ 𝓖, Measurable f) (δ : ℝ) (n : ℕ) :
    Measurable fun y : Fin n → 𝒳 => empModulus P 𝓖 δ y := by
  refine Measurable.biSup _ h𝓖c fun f hf => Measurable.biSup _ h𝓖c fun g hg => ?_
  refine Measurable.iSup fun _ => ?_
  refine (Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _).enorm
  exact (((h𝓖m f hf).sub (h𝓖m g hg)).comp (measurable_pi_apply i)).sub_const _

theorem closeDiffs_countable (P : Measure 𝒳) {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (δ : ℝ) :
    (closeDiffs P 𝓖 δ).Countable :=
  ((h𝓖c.prod h𝓖c).mono fun p (hp : p ∈ closePairs P 𝓖 δ) =>
    Set.mem_prod.2 ⟨hp.1, hp.2.1⟩).image _

/-- **The expected modulus** (proof of Theorem 2.5.2, pp. 192–193), for a countable class and
`n ≥ 1`: symmetrization (Lemma 2.3.1), Fubini, and the bound at a fixed sample. The Rademacher
bound at a fixed sample is the hypothesis `hper`, supplied by
`exists_lintegral_rademacher_pairs_le`; `t > 0` is the free parameter of the AM-GM step
`√(ab) ≤ a/(2t)·… + t·…` that turns the square-root term into an affine bound. -/
theorem lintegral_empModulus_le {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hper : ∀ {n : ℕ} (y : Fin n → 𝒳), 0 < n → ∀ (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ))),
      (∀ p ∈ S, p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖) →
      ∀ θ : ℝ≥0, 0 < θ → (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure n) ≤
        ENNReal.ofReal (C₁ * θ + C₂ * Real.sqrt (empEnvNorm y F) * Real.sqrt θ))
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, empModulus P 𝓖 δ y ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * (ENNReal.ofReal (C₁ + C₂ / (2 * t) + 1) *
          (2 * ENNReal.ofReal δ + ((∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P)) /
            ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
        ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal (∫ z, F z ^ 2 ∂P) + 1)) := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set ρ := rademacherMeasure n
  set 𝓗 := closeDiffs P 𝓖 δ
  have hmemL2 : ∀ f ∈ 𝓖, MemLp f 2 P := fun f hf =>
    hF2.of_le (h𝓖m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hF0 z)] using hF f hf z)
  have hmem : ∀ f ∈ 𝓖, ∀ g ∈ 𝓖, MemLp (f - g) 2 P := fun f hf g hg =>
    (hmemL2 f hf).sub (hmemL2 g hg)
  have h𝓗m : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h𝓖m _ hp.1).sub (h𝓖m _ hp.2.1)
  have h𝓗i : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hmem _ hp.1 _ hp.2.1).integrable one_le_two
  have h𝓗c := closeDiffs_countable P h𝓖c δ
  have hsym := outerLIntegral_empiricalSup_le P h𝓗m h𝓗i n
  have hsymm : Measurable (symmetrizedSup 𝓗 n) := measurable_symmetrizedSup h𝓗c h𝓗m n
  set M₁ := C₁ + C₂ / (2 * t) + 1
  set c := ENNReal.ofReal δ
  set D := fun y : Fin n → 𝒳 => sqDev P 𝓖 y
  set G := fun y : Fin n → 𝒳 => ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, F (y i) ^ 2)
  have hDm : Measurable D := measurable_sqDev P h𝓖c h𝓖m n
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp
    (Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      (hFm.comp (measurable_pi_apply i)).pow_const 2) _)
  calc ∫⁻ y, empModulus P 𝓖 δ y ∂Pn
      ≤ ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓗 n y ∂Pn :=
        lintegral_mono fun y => empModulus_le P 𝓖 δ y
    _ = ENNReal.ofReal (Real.sqrt n) * ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.sqrt n) * (2 * outerLIntegral (Pn.prod ρ) (symmetrizedSup 𝓗 n)) :=
        mul_le_mul_of_nonneg_left ((lintegral_le_outerLIntegral _ _).trans hsym) zero_le
    _ = 2 * ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * ∫⁻ e, symmetrizedSup 𝓗 n (y, e) ∂ρ ∂Pn := by
        rw [outerLIntegral_of_measurable hsymm, lintegral_prod _ hsymm.aemeasurable,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ 2 * ∫⁻ y, (ENNReal.ofReal M₁ * (2 * c + (D y / c + c) / 2) +
          ENNReal.ofReal (C₂ * t / 4) * (G y + 1)) ∂Pn := by
        gcongr with y
        exact ofReal_sqrt_mul_lintegral_symmetrizedSup_le hmem hn y hFm hF0 hC₁ hC₂
          (hper y hn) hδ ht
    _ = 2 * (ENNReal.ofReal M₁ * (2 * c + ((∫⁻ y, D y ∂Pn) / c + c) / 2) +
          ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal (∫ z, F z ^ 2 ∂P) + 1)) := by
        set a := ENNReal.ofReal M₁
        set d := ENNReal.ofReal (C₂ * t / 4)
        have hpt : ∀ y, a * (2 * c + (D y / c + c) / 2) + d * (G y + 1) =
            (a * (2 * c) + a * (c * 2⁻¹) + d) + a * (c⁻¹ * 2⁻¹) * D y + d * G y := by
          intro y
          simp only [div_eq_mul_inv]
          ring
        have hG : ∫⁻ y, G y ∂Pn = ENNReal.ofReal (∫ z, F z ^ 2 ∂P) :=
          lintegral_ofReal_empirical_sq hFm hF2 hn
        have hm1 : Measurable fun y => (a * (2 * c) + a * (c * 2⁻¹) + d) +
            a * (c⁻¹ * 2⁻¹) * D y := measurable_const.add (hDm.const_mul _)
        have hm0 : Measurable fun _ : Fin n → 𝒳 => a * (2 * c) + a * (c * 2⁻¹) + d :=
          measurable_const
        rw [lintegral_congr hpt, lintegral_add_left hm1, lintegral_add_left hm0, lintegral_const,
          measure_univ, mul_one, lintegral_const_mul _ hDm, lintegral_const_mul _ hGm, hG]
        simp only [div_eq_mul_inv]
        ring

/-! ### Asymptotic equicontinuity for a countable class -/

/-- Converting the bound of `lintegral_empModulus_le` to a real number. -/
theorem ennreal_bound_eq_ofReal {a b d k δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hk : 0 ≤ k) (hδ : 0 < δ) :
    2 * (ENNReal.ofReal a * (2 * ENNReal.ofReal δ +
        (ENNReal.ofReal k / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
      ENNReal.ofReal d * (ENNReal.ofReal b + 1)) =
      ENNReal.ofReal (2 * (a * (2 * δ + (k / δ + δ) / 2) + d * (b + 1))) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [← ENNReal.ofReal_div_of_pos hδ, ← ENNReal.ofReal_add (by positivity) hδ.le, h2,
    ← ENNReal.ofReal_div_of_pos two_pos, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hb zero_le_one, ← ENNReal.ofReal_mul hd,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul zero_le_two]

/-- **Asymptotic equicontinuity for a countable VC-subgraph class** (proof of Theorem 2.5.2,
p. 193), given the uniform law of large numbers for the squared differences: for every `x > 0`
and `η > 0` there is `δ > 0` such that eventually
`Pⁿ(sup_{f, g ∈ 𝓖, ‖f − g‖_{P,2} < δ} |𝔾ₙ(f − g)| > x) ≤ η`. -/
theorem eventually_measure_empModulus_le {P : Measure 𝒳} [IsProbabilityMeasure P] (V : ℕ)
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V)
    (hF2 : MemLp F 2 P)
    (hULLN : Tendsto (fun n : ℕ => ∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0))
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal x < empModulus P 𝓖 δ y} ≤ η := by
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n => hηt ▸ le_top⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hper⟩ := exists_lintegral_rademacher_pairs_le (𝒳 := 𝒳) V
  have hper' : ∀ {n : ℕ} (y : Fin n → 𝒳), 0 < n → _ := fun {n} y hn =>
    hper y 𝓖 F hn hFm hF0 h𝓖m hF hV
  set ηr := η.toReal
  have hηr : 0 < ηr := ENNReal.toReal_pos hη.ne' hηt
  set ε := ηr * x with hε
  have hε0 : 0 < ε := mul_pos hηr hx
  set B := ∫ z, F z ^ 2 ∂P
  have hB : 0 ≤ B := integral_nonneg fun z => sq_nonneg _
  set t := ε / (3 * (C₂ * (B + 1) + 1)) with ht
  have ht0 : 0 < t := div_pos hε0 (by positivity)
  set M₁ := C₁ + C₂ / (2 * t) + 1 with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  set δ := ε / (15 * M₁) with hδ
  have hδ0 : 0 < δ := div_pos hε0 (by positivity)
  set κ := ε * δ / (3 * M₁) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨δ, hδ0, ?_⟩
  have hev : ∀ᶠ n in atTop, (∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P)) ≤
      ENNReal.ofReal κ :=
    (ENNReal.tendsto_nhds_zero.1 hULLN) _ (ENNReal.ofReal_pos.2 hκ0)
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  set Pn := Measure.pi fun _ : Fin n => P
  -- the expectation of the modulus is at most `ε`
  have hreal : 2 * (M₁ * (2 * δ + (κ / δ + δ) / 2) + C₂ * t / 4 * (B + 1)) ≤ ε := by
    have e1 : M₁ * δ = ε / 15 := by rw [hδ]; field_simp
    have e2 : M₁ * (κ / δ) = ε / 3 := by rw [hκ]; field_simp
    have e3 : C₂ * t * (B + 1) ≤ ε / 3 := by
      have : C₂ * t * (B + 1) ≤ (C₂ * (B + 1) + 1) * t := by nlinarith
      rw [ht] at this ⊢
      calc C₂ * (ε / (3 * (C₂ * (B + 1) + 1))) * (B + 1)
          ≤ (C₂ * (B + 1) + 1) * (ε / (3 * (C₂ * (B + 1) + 1))) := this
        _ = ε / 3 := by field_simp
    nlinarith
  have hint : ∫⁻ y, empModulus P 𝓖 δ y ∂Pn ≤ ENNReal.ofReal ε := by
    refine (lintegral_empModulus_le h𝓖c h𝓖m hFm hF0 hF hF2 hC₁ hC₂ hper' hδ0 ht0 hn0).trans ?_
    calc 2 * (ENNReal.ofReal M₁ * (2 * ENNReal.ofReal δ + ((∫⁻ y, sqDev P 𝓖 y ∂Pn) /
            ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
          ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal B + 1))
        ≤ 2 * (ENNReal.ofReal M₁ * (2 * ENNReal.ofReal δ + (ENNReal.ofReal κ /
            ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
          ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal B + 1)) := by gcongr
      _ = ENNReal.ofReal (2 * (M₁ * (2 * δ + (κ / δ + δ) / 2) + C₂ * t / 4 * (B + 1))) :=
          ennreal_bound_eq_ofReal hM₁0.le hB (by positivity) hκ0.le hδ0
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hreal
  -- Markov's inequality
  have hZm := measurable_empModulus P h𝓖c h𝓖m δ n
  calc Pn {y | ENNReal.ofReal x < empModulus P 𝓖 δ y}
      ≤ Pn {y | ENNReal.ofReal x ≤ empModulus P 𝓖 δ y} :=
        measure_mono fun y (hy : ENNReal.ofReal x < empModulus P 𝓖 δ y) =>
          show ENNReal.ofReal x ≤ empModulus P 𝓖 δ y from hy.le
    _ ≤ (∫⁻ y, empModulus P 𝓖 δ y ∂Pn) / ENNReal.ofReal x :=
        meas_ge_le_lintegral_div hZm.aemeasurable (ENNReal.ofReal_pos.2 hx).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ε / ENNReal.ofReal x := by gcongr
    _ = η := by
        rw [← ENNReal.ofReal_div_of_pos hx, hε, mul_div_cancel_right₀ _ hx.ne',
          ENNReal.ofReal_toReal hηt]

/-- **Asymptotic equicontinuity for a countable VC-subgraph class with square-integrable
envelope** (proof of Theorem 2.5.2, p. 192, proof pp. 192–193, for a countable class on the
product space). -/
theorem eventually_measure_empModulus_le_of_countable {P : Measure 𝒳} [IsProbabilityMeasure P]
    (V : ℕ) {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V)
    (hF2 : MemLp F 2 P) {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal x < empModulus P 𝓖 δ y} ≤ η :=
  eventually_measure_empModulus_le V h𝓖c h𝓖m hFm hF0 hF hV hF2
    (tendsto_lintegral_sup_sq_sub P h𝓖c h𝓖m hV hFm hF0 hF hF2) hx hη

end EmpiricalProcess
