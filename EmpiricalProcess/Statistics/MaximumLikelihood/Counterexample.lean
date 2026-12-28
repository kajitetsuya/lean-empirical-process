/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MaximumLikelihood.WeakLaw
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.HasLawExists

/-!
# Maximum likelihood: a one-radius entropy bound does not give the rate

The annular entropy-tail condition (D) (`AnnularTailCondition`) cannot be replaced by a bound on the
localized bracketing integral at the single radius `δₙ`.

**Theorem** (`not_oneRadiusRateStatement`). `OneRadiusRateStatement` is false. It asserts: for
i.i.d. observations with density `p₀`, sieves `Sₙ` of probability densities, `pₙ ∈ Sₙ`, a
uniformly bounded ratio `p₀ ≤ K pₙ` (the book's setting, van der Vaart and Wellner 2023,
§3.4.4), an exact likelihood maximizer `p̂ₙ` over `Sₙ`, `δₙ ≥ 0`, `h(p₀, pₙ) ≤ D δₙ`, squared
log tail `≤ m δₙ²`, `P₀(pₙ = 0) = 0`, and the one-radius bound
`J̃_[](δₙ, Sₙ ∩ {h(pₙ, ·) ≤ δₙ}, h) ≤ δₙ² √n` for every `n` (the ball is centered at `pₙ` as in
the remark after Lemma 3.4.10, p. 441; the closed ball contains the book's open ball
`{h(·, pₙ) < δₙ}`, so this bound implies the book's), one has
`h(p₀, p̂ₙ) = O*_P(max(δₙ, n^{-1/2}))`.

**Counterexample.** `μ` = Lebesgue measure on `[0, 1)`, `p₀ ≡ 1`, `δₙ = n^{-1/2}` (Lean's value
at `n = 0` is `0`), `pₙ = p₀`, `K = 1`, `D = m = 0`. Below a fixed threshold `Sₙ = {p₀}`; from
it on `Sₙ` consists of `p₀` and of every density equal to
`3/2` on exactly `n` of the `2n` cells `[k/2n, (k+1)/2n)` and `1/2` on the others. Each such
density is at the fixed Hellinger distance `gap`, `gap² = 2 − √(3/2) − √(1/2)`, from `p₀`, so for
`δₙ < gap` the localized class is `{p₀}` and its bracketing integral is `≤ δₙ = δₙ² √n`. A sample of
size `n` meets at most `n` cells; the density with value `3/2` on cells holding all observations
has likelihood `(3/2)^n`, the largest possible, so it is an exact maximizer. Its Hellinger error
is `gap` at every sample point, hence not `O*_P(n^{-1/2})`. The shells at radii `2^{j/2} δₙ`
reaching `gap` carry the entropy that (D) sees and the one-radius bound misses.

The file also shows that the hypotheses of the main theorems are jointly satisfiable, by
applying each theorem to explicit data (uniform i.i.d. observations from `exists_iid`):
`comparator_nonvacuous`, `sieveMLE_annular_nonvacuous`, `vdvw_isMLE_nonvacuous`,
`weakLaw_nonvacuous`, and `powerEnvelope_beta_zero_nonvacuous` (condition (H) with `β = 0`).
-/

namespace EmpiricalProcess.MaximumLikelihood

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The one-radius form of the sieve-MLE rate theorem (false; `not_oneRadiusRateStatement`). -/
def OneRadiusRateStatement : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] (μ : Measure 𝒳) (Ω : Type) [MeasurableSpace Ω]
    (Pr : Measure Ω) (X : ℕ → Ω → 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : ℕ → Set (𝒳 → ℝ≥0))
    (pn : ℕ → 𝒳 → ℝ≥0) (phat : ℕ → Ω → 𝒳 → ℝ≥0) (δ : ℕ → ℝ) (D m : ℝ),
    IIDDensityModel μ Pr X p₀ → (∀ n, ∀ p ∈ S n, IsProbDensity μ p) →
    (∀ n ω, phat n ω ∈ S n) → (∀ n, pn n ∈ S n) →
    (∃ K : ℝ, ∀ n x, (p₀ x : ℝ) ≤ K * pn n x) →
    (∀ n ω, ∀ p ∈ S n,
      likelihood (fun i : Fin n ↦ X i ω) p ≤ likelihood (fun i : Fin n ↦ X i ω) (phat n ω)) →
    (∀ n, 0 ≤ δ n) → 0 ≤ D → 0 ≤ m →
    (∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n)) →
    (∃ N, ∀ n ≥ N, sqLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (m * δ n ^ 2)) →
    (∃ N, ∀ n ≥ N, law μ p₀ {x | pn n x = 0} = 0) →
    (∀ n, hBracketingIntegral μ (δ n) (hBall μ (pn n) (S n) (δ n)) ≤
      ENNReal.ofReal (δ n ^ 2 * Real.sqrt n)) →
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) (mleRate δ)

section Generic

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

theorem hellingerFunSq_self (μ : Measure 𝒳) (f : 𝒳 → ℝ≥0) : hellingerFunSq μ f f = 0 := by
  simp [hellingerFunSq]

theorem hdist_self (μ : Measure 𝒳) (f : 𝒳 → ℝ≥0) : hdist μ f f = 0 := by
  rw [hdist, hellingerFunSq_self, ENNReal.zero_rpow_of_pos (by norm_num)]

theorem entropyIntegrand_le_one {N : ℕ∞} (hN : N ≤ 1) : entropyIntegrand N ≤ 1 := by
  have hne : N ≠ ⊤ := ne_top_of_le_ne_top ENat.one_ne_top hN
  have hle : N.toNat ≤ 1 := by
    have := ENat.toNat_le_toNat hN ENat.one_ne_top
    simpa using this
  have hlog : Real.log (N.toNat : ℝ) = 0 := by
    interval_cases h : N.toNat <;> simp
  simp [entropyIntegrand, hne, hlog]

/-- A class inside a singleton `{f}` of finite mass has bracketing integral at most `r`. -/
theorem hBracketingIntegral_le_of_subset_singleton (μ : Measure 𝒳) {f : 𝒳 → ℝ≥0}
    (hf : Measurable f) (hfin : ∫⁻ x, (f x : ℝ≥0∞) ∂μ < ∞) {F : Set (𝒳 → ℝ≥0)}
    (hF : F ⊆ {f}) (r : ℝ) : hBracketingIntegral μ r F ≤ ENNReal.ofReal r := by
  have hN : ∀ ε ∈ Ioc (0 : ℝ) r,
      entropyIntegrand (hBracketingNumber μ (ENNReal.ofReal ε) F) ≤ 1 := by
    intro ε hε
    apply entropyIntegrand_le_one
    refine iInf₂_le_of_le 1 ⟨fun _ ↦ (f, f), ?_, ?_⟩ (by simp)
    · intro _
      refine ⟨⟨hf, hf, hfin, hfin⟩, le_rfl, ?_⟩
      rw [hdist_self]; exact ENNReal.ofReal_pos.mpr hε.1
    · intro g hg
      rw [mem_singleton_iff.mp (hF hg)]
      exact ⟨0, le_rfl, le_rfl⟩
  calc hBracketingIntegral μ r F
      ≤ ∫⁻ _ in Ioc (0 : ℝ) r, 1 := setLIntegral_mono measurable_const hN
    _ = ENNReal.ofReal r := by simp [Real.volume_Ioc]

omit [MeasurableSpace 𝒳] in
theorem logLikDeficit_self {n : ℕ} (x : Fin n → 𝒳) (p : 𝒳 → ℝ≥0) :
    logLikDeficit x p p = 0 := by
  unfold logLikDeficit; split_ifs <;> simp

theorem sqLogTail_self (μ : Measure 𝒳) (p : 𝒳 → ℝ≥0) : sqLogTail μ p p = 0 := by
  unfold sqLogTail
  have : ∀ x, ¬ (4 * (p x : ℝ) < p x) := fun x ↦ by
    have := (p x).coe_nonneg; linarith
  simp [this]

/-- `x⁻¹² x = x⁻¹`, including at `x = 0`. -/
theorem inv_sq_mul_self (x : ℝ) : x⁻¹ ^ 2 * x = x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

end Generic

namespace OneRadius

/-! ### The reference measure and the cells -/

/-- Lebesgue measure on `[0, 1)`. -/
noncomputable def ref : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure ref := ⟨by simp [ref, Real.volume_Ico]⟩

/-- The uniform density `p₀ ≡ 1`. -/
def unitDensity : ℝ → ℝ≥0 := fun _ ↦ 1

theorem unitDensity_isProbDensity : IsProbDensity ref unitDensity :=
  ⟨measurable_const, by simp [unitDensity, ref, Real.volume_Ico]⟩

theorem law_unitDensity : law ref unitDensity = ref := by
  simp [law, unitDensity]

/-- The cell index `⌊m x⌋`. -/
noncomputable def cell (m : ℕ) (x : ℝ) : ℕ := ⌊(m : ℝ) * x⌋₊

theorem measurable_cell (m : ℕ) : Measurable (cell m) :=
  Nat.measurable_floor.comp (measurable_const.mul measurable_id)

theorem mem_cellIco_iff {m : ℕ} (hm : 0 < m) (x : ℝ) (k : ℕ) :
    x ∈ Ico ((k : ℝ) / m) ((k + 1) / m) ↔ 0 ≤ x ∧ cell m x = k := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · rintro ⟨h1, h2⟩
    have hx : 0 ≤ x := le_trans (by positivity) h1
    refine ⟨hx, ?_⟩
    rw [cell, Nat.floor_eq_iff (by positivity)]
    constructor
    · rwa [div_le_iff₀ hm', mul_comm] at h1
    · rwa [lt_div_iff₀ hm', mul_comm] at h2
  · rintro ⟨hx, h⟩
    rw [cell, Nat.floor_eq_iff (by positivity)] at h
    constructor
    · rw [div_le_iff₀ hm', mul_comm]; exact h.1
    · rw [lt_div_iff₀ hm', mul_comm]; exact h.2

theorem Ico_eq_biUnion_cells {m : ℕ} (hm : 0 < m) :
    Ico (0 : ℝ) 1 = ⋃ k ∈ Finset.range m, Ico ((k : ℝ) / m) ((k + 1) / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  ext x
  simp only [mem_iUnion, Finset.mem_range, exists_prop, mem_cellIco_iff hm]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨cell m x, ?_, h0, rfl⟩
    rw [cell, Nat.floor_lt (by positivity)]
    calc (m : ℝ) * x < m * 1 := mul_lt_mul_of_pos_left h1 hm'
      _ = m := mul_one _
  · rintro ⟨k, hk, hx, hck⟩
    refine ⟨hx, ?_⟩
    have h2 : (m : ℝ) * x < m := by
      calc (m : ℝ) * x < (cell m x : ℝ) + 1 := Nat.lt_floor_add_one _
        _ = k + 1 := by rw [hck]
        _ ≤ m := by exact_mod_cast hk
    nlinarith

/-- A function of the cell index integrates over `[0, 1)` to the average of its values. -/
theorem lintegral_cells {m : ℕ} (hm : 0 < m) (g : ℝ → ℝ≥0∞) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hg : ∀ x ∈ Ico (0 : ℝ) 1, g x = ENNReal.ofReal (f (cell m x))) :
    ∫⁻ x in Ico (0 : ℝ) 1, g x = ENNReal.ofReal ((∑ k ∈ Finset.range m, f k) / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcell : ∀ k ∈ Finset.range m,
      ∫⁻ x in Ico ((k : ℝ) / m) ((k + 1) / m), g x = ENNReal.ofReal (f k / m) := by
    intro k hk
    rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ ENNReal.ofReal (f k)) ?_]
    · rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (hf k)]
      congr 1
      field_simp
      ring
    · intro x hx
      have hmem : x ∈ Ico (0 : ℝ) 1 := by
        rw [Ico_eq_biUnion_cells hm]
        exact mem_biUnion (Finset.mem_coe.mpr hk) hx
      rw [hg x hmem, ((mem_cellIco_iff hm x k).1 hx).2]
  rw [Ico_eq_biUnion_cells hm, lintegral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ico),
    Finset.sum_congr rfl hcell,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ div_nonneg (hf k) hm'.le), Finset.sum_div]
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  exact hij (((mem_cellIco_iff hm x i).1 hi).2.symm.trans ((mem_cellIco_iff hm x j).1 hj).2)

/-! ### The cell densities -/

/-- `3/2` on the cells in `A`, `1/2` on the others. -/
noncomputable def cellValue (A : Finset ℕ) (k : ℕ) : ℝ := if k ∈ A then 3 / 2 else 1 / 2

theorem cellValue_nonneg (A : Finset ℕ) (k : ℕ) : 0 ≤ cellValue A k := by
  unfold cellValue; split_ifs <;> norm_num

/-- The density equal to `3/2` on the cells in `A` and `1/2` on the other cells of `[0, 1)`, and
`3/2` off `[0, 1)` (a `μ`-null set, so that likelihood comparisons hold at every point). -/
noncomputable def cellDensity (m : ℕ) (A : Finset ℕ) (x : ℝ) : ℝ≥0 :=
  if x ∈ Ico (0 : ℝ) 1 then (cellValue A (cell m x)).toNNReal else (3 / 2 : ℝ).toNNReal

theorem measurable_cellDensity (m : ℕ) (A : Finset ℕ) : Measurable (cellDensity m A) :=
  Measurable.ite measurableSet_Ico
    ((measurable_from_nat (f := fun k ↦ (cellValue A k).toNNReal)).comp (measurable_cell m))
    measurable_const

theorem sum_cellValue (φ : ℝ → ℝ) {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range (2 * n))
    (hcard : A.card = n) :
    ∑ k ∈ Finset.range (2 * n), φ (cellValue A k) = n * φ (3 / 2) + n * φ (1 / 2) := by
  have hsplit : ∀ k, φ (cellValue A k) = if k ∈ A then φ (3 / 2) else φ (1 / 2) := by
    intro k; unfold cellValue; split_ifs <;> rfl
  simp_rw [hsplit]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (Finset.range (2 * n)).filter (fun k ↦ k ∈ A) = A := by
    ext k
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA h, h⟩⟩
  have h2 : ((Finset.range (2 * n)).filter (fun k ↦ k ∉ A)).card = n := by
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.range (2 * n)) (fun k ↦ k ∈ A)
    rw [h1, hcard, Finset.card_range] at this
    omega
  rw [h1, hcard, h2]

theorem cellDensity_isProbDensity {n : ℕ} (hn : 0 < n) {A : Finset ℕ}
    (hA : A ⊆ Finset.range (2 * n)) (hcard : A.card = n) :
    IsProbDensity ref (cellDensity (2 * n) A) := by
  refine ⟨measurable_cellDensity _ _, ?_⟩
  unfold ref
  rw [lintegral_cells (m := 2 * n) (by omega) _ (cellValue A) (cellValue_nonneg A)]
  · rw [sum_cellValue (fun t ↦ t) hA hcard, ← ENNReal.ofReal_one]
    congr 1
    have hn' : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · intro x hx
    simp only [cellDensity, hx, ↓reduceIte]
    rfl

/-! ### The Hellinger gap -/

/-- `gap²`, the squared Hellinger distance from `p₀` to every other sieve member. -/
noncomputable def gapSq : ℝ := ((1 - Real.sqrt (3 / 2)) ^ 2 + (1 - Real.sqrt (1 / 2)) ^ 2) / 2

/-- The Hellinger distance from `p₀` to every other sieve member. -/
noncomputable def gap : ℝ := Real.sqrt gapSq

theorem gapSq_eq : gapSq = 2 - Real.sqrt (3 / 2) - Real.sqrt (1 / 2) := by
  have ha := Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  have hb := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  unfold gapSq
  rw [sub_sq, sub_sq, ha, hb]
  ring

theorem gapSq_pos : 0 < gapSq := by
  have hlt : Real.sqrt (1 / 2) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  have h2 : 0 < (1 - Real.sqrt (1 / 2)) ^ 2 := pow_pos (by linarith) 2
  have h1 := sq_nonneg (1 - Real.sqrt (3 / 2))
  unfold gapSq
  linarith

theorem gap_pos : 0 < gap := Real.sqrt_pos.mpr gapSq_pos

theorem hellingerFunSq_cellDensity {n : ℕ} (hn : 0 < n) {A : Finset ℕ}
    (hA : A ⊆ Finset.range (2 * n)) (hcard : A.card = n) :
    hellingerFunSq ref unitDensity (cellDensity (2 * n) A) = ENNReal.ofReal gapSq := by
  unfold hellingerFunSq ref
  rw [lintegral_cells (m := 2 * n) (by omega) _ (fun k ↦ (1 - Real.sqrt (cellValue A k)) ^ 2)
    (fun _ ↦ sq_nonneg _)]
  · rw [sum_cellValue (fun t ↦ (1 - Real.sqrt t) ^ 2) hA hcard]
    congr 1
    have hn' : (n : ℝ) ≠ 0 := by positivity
    unfold gapSq
    push_cast
    field_simp
  · intro x hx
    simp [unitDensity, cellDensity, hx, Real.coe_toNNReal _ (cellValue_nonneg _ _)]

theorem hdist_cellDensity {n : ℕ} (hn : 0 < n) {A : Finset ℕ}
    (hA : A ⊆ Finset.range (2 * n)) (hcard : A.card = n) :
    hdist ref unitDensity (cellDensity (2 * n) A) = ENNReal.ofReal gap := by
  rw [hdist, hellingerFunSq_cellDensity hn hA hcard,
    ENNReal.ofReal_rpow_of_nonneg gapSq_pos.le (by norm_num), gap, Real.sqrt_eq_rpow]

/-! ### The sieve and the estimator -/

/-- From this sample size on, `n^{-1/2} < gap`. -/
noncomputable def threshold : ℕ := ⌈gapSq⁻¹⌉₊ + 1

theorem threshold_pos : 0 < threshold := Nat.succ_pos _

theorem invSqrt_lt_gap {n : ℕ} (hn : threshold ≤ n) : (Real.sqrt n)⁻¹ < gap := by
  unfold threshold at hn
  have hlt : gapSq⁻¹ < n := by
    have h1 := Nat.le_ceil gapSq⁻¹
    have h2 : ((⌈gapSq⁻¹⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (inv_nonneg.mpr gapSq_pos.le) hlt
  have hinv : (n : ℝ)⁻¹ < gapSq := by rwa [inv_lt_comm₀ hnpos gapSq_pos]
  rw [gap, Real.lt_sqrt (by positivity), inv_pow, Real.sq_sqrt hnpos.le]
  exact hinv

/-- The sieve: `{p₀}` below the threshold; from it on, `p₀` together with every density equal
to `3/2` on exactly `n` of the `2n` cells and `1/2` on the others. -/
def sieve (n : ℕ) : Set (ℝ → ℝ≥0) :=
  {p | p = unitDensity ∨ (threshold ≤ n ∧ ∃ A : Finset ℕ, A ⊆ Finset.range (2 * n) ∧
    A.card = n ∧ p = cellDensity (2 * n) A)}

theorem sieve_density (n : ℕ) : ∀ p ∈ sieve n, IsProbDensity ref p := by
  rintro p (rfl | ⟨hn, A, hA, hcard, rfl⟩)
  · exact unitDensity_isProbDensity
  · exact cellDensity_isProbDensity (threshold_pos.trans_le hn) hA hcard

/-- `n` observations meet at most `n` of the `2n` cells. -/
theorem exists_cover (n : ℕ) (x : Fin n → ℝ) :
    ∃ A : Finset ℕ, A ⊆ Finset.range (2 * n) ∧ A.card = n ∧
      ∀ i, x i ∈ Ico (0 : ℝ) 1 → cell (2 * n) (x i) ∈ A := by
  classical
  let B := (Finset.univ.filter (fun i ↦ x i ∈ Ico (0 : ℝ) 1)).image
    (fun i ↦ cell (2 * n) (x i))
  have hB : B ⊆ Finset.range (2 * n) := by
    intro k hk
    simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
      have : 0 < n := Fin.pos i
      positivity
    rw [Finset.mem_range, cell, Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hi.1)]
    calc ((2 * n : ℕ) : ℝ) * x i < ((2 * n : ℕ) : ℝ) * 1 := mul_lt_mul_of_pos_left hi.2 hpos
      _ = _ := mul_one _
  have hcardB : B.card ≤ n :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  obtain ⟨A, hBA, hA, hcard⟩ := Finset.exists_subsuperset_card_eq hB hcardB (by simp; omega)
  exact ⟨A, hA, hcard, fun i hi ↦ hBA (Finset.mem_image.mpr ⟨i, by simpa using hi, rfl⟩)⟩

/-- The estimator: from the threshold on, `3/2` on `n` cells holding every observation. -/
noncomputable def estimator {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ → ℝ≥0 :=
  if threshold ≤ n then cellDensity (2 * n) (exists_cover n fun i ↦ X i ω).choose
  else unitDensity

theorem estimator_mem {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    estimator X n ω ∈ sieve n := by
  unfold estimator
  split_ifs with h
  · have hspec := (exists_cover n fun i ↦ X i ω).choose_spec
    exact Or.inr ⟨h, _, hspec.1, hspec.2.1, rfl⟩
  · exact Or.inl rfl

/-- The Hellinger error of the estimator is `gap` at every sample point. -/
theorem hdist_estimator {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : threshold ≤ n) (ω : Ω) :
    hdist ref unitDensity (estimator X n ω) = ENNReal.ofReal gap := by
  have hspec := (exists_cover n fun i ↦ X i ω).choose_spec
  simp only [estimator, hn, ↓reduceIte]
  exact hdist_cellDensity (threshold_pos.trans_le hn) hspec.1 hspec.2.1

theorem cellDensity_of_cover {n : ℕ} {A : Finset ℕ} {x : Fin n → ℝ}
    (hcov : ∀ i, x i ∈ Ico (0 : ℝ) 1 → cell (2 * n) (x i) ∈ A) (i : Fin n) :
    cellDensity (2 * n) A (x i) = (3 / 2 : ℝ).toNNReal := by
  unfold cellDensity
  split_ifs with h
  · simp only [cellValue, hcov i h, ↓reduceIte]
  · rfl

/-- No sieve density exceeds `3/2`. -/
theorem le_three_halves (n : ℕ) : ∀ p ∈ sieve n, ∀ x, p x ≤ (3 / 2 : ℝ).toNNReal := by
  rintro p (rfl | ⟨-, A, -, -, rfl⟩) x
  · show (1 : ℝ≥0) ≤ _
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (by norm_num)
  · unfold cellDensity cellValue
    split_ifs
    · exact le_rfl
    · exact Real.toNNReal_le_toNNReal (by norm_num)
    · exact le_rfl

/-- The estimator is an exact likelihood maximizer over the sieve. -/
theorem estimator_isMLE {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∀ p ∈ sieve n, likelihood (fun i : Fin n ↦ X i ω) p ≤
      likelihood (fun i : Fin n ↦ X i ω) (estimator X n ω) := by
  intro p hp
  unfold estimator
  split_ifs with h
  · have hspec := (exists_cover n fun i ↦ X i ω).choose_spec
    unfold likelihood
    rw [Finset.prod_congr rfl (fun i _ ↦ cellDensity_of_cover hspec.2.2 i)]
    exact Finset.prod_le_prod (fun i _ ↦ le_three_halves n p hp _)
  · rcases hp with rfl | ⟨hn, -⟩
    · exact le_rfl
    · exact absurd hn h

theorem hBall_subset (n : ℕ) :
    hBall ref unitDensity (sieve n) (Real.sqrt n)⁻¹ ⊆ {unitDensity} := by
  rintro p ⟨hp, hd⟩
  rcases hp with rfl | ⟨hn, A, hA, hcard, rfl⟩
  · exact mem_singleton _
  · exfalso
    rw [hdist_cellDensity (threshold_pos.trans_le hn) hA hcard,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hd
    exact absurd hd (not_le.mpr (invSqrt_lt_gap hn))

/-- The one-radius entropy bound holds for every `n`. -/
theorem oneRadius_entropy (n : ℕ) :
    hBracketingIntegral ref (Real.sqrt n)⁻¹ (hBall ref unitDensity (sieve n) (Real.sqrt n)⁻¹) ≤
      ENNReal.ofReal ((Real.sqrt n)⁻¹ ^ 2 * Real.sqrt n) := by
  rw [inv_sq_mul_self]
  refine hBracketingIntegral_le_of_subset_singleton ref unitDensity_isProbDensity.measurable ?_
    (hBall_subset n) _
  rw [unitDensity_isProbDensity.lintegral_eq_one]
  exact ENNReal.one_lt_top

theorem law_unitDensity_zero : law ref unitDensity {x | unitDensity x = 0} = 0 := by
  simp [unitDensity]

/-- An i.i.d. uniform sequence exists. -/
theorem exists_iidModel : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω)
    (X : ℕ → Ω → ℝ), IIDDensityModel ref Pr X unitDensity := by
  obtain ⟨Ω, mΩ, Pr, X, hXm, hlaw, hind, hprob⟩ := exists_iid ℕ ref
  exact ⟨Ω, mΩ, Pr, X, ⟨hprob, unitDensity_isProbDensity, hXm, hind,
    fun i ↦ by rw [law_unitDensity]; exact (hlaw i).map_eq⟩⟩

end OneRadius

open OneRadius in
/-- **The one-radius form of the sieve-MLE rate theorem is false.** In the cell counterexample
every hypothesis holds, including the one-radius entropy bound for every `n` and exact
likelihood maximization, but the Hellinger error stays equal to `gap > 0`. -/
theorem not_oneRadiusRateStatement : ¬ OneRadiusRateStatement := by
  intro hstmt
  obtain ⟨Ω, mΩ, Pr, X, hM⟩ := exists_iidModel
  have := hM.probability
  have hrate := hstmt ℝ ref Ω Pr X unitDensity sieve (fun _ ↦ unitDensity) (estimator X)
    (fun n ↦ (Real.sqrt n)⁻¹) 0 0 hM sieve_density (estimator_mem X) (fun _ ↦ Or.inl rfl)
    ⟨1, fun n x ↦ by simp [unitDensity]⟩ (estimator_isMLE X)
    (fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)) le_rfl le_rfl
    ⟨0, fun n _ ↦ by rw [hdist_self]; exact zero_le⟩
    ⟨0, fun n _ ↦ by rw [sqLogTail_self]; exact zero_le⟩
    ⟨0, fun n _ ↦ law_unitDensity_zero⟩ oneRadius_entropy
  obtain ⟨K, hK, N, hN⟩ := hrate (1 / 2) (by norm_num)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((K / gap) ^ 2)
  set n := max (max N threshold) n₁
  have hNn : N ≤ n := le_max_of_le_left (le_max_left _ _)
  have hTn : threshold ≤ n := le_max_of_le_left (le_max_right _ _)
  have hn₁n : n₁ ≤ n := le_max_right _ _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast threshold_pos.trans_le hTn
  have hsmall : K * mleRate (fun n ↦ (Real.sqrt n)⁻¹) n < gap := by
    simp only [mleRate, max_self]
    rw [← div_eq_mul_inv, div_lt_iff₀ (Real.sqrt_pos.mpr hnpos)]
    have hK' : K / gap < Real.sqrt n := by
      rw [Real.lt_sqrt (div_nonneg hK.le gap_pos.le)]
      exact hn₁.trans_le (by exact_mod_cast hn₁n)
    rw [div_lt_iff₀ gap_pos] at hK'
    linarith
  have hall : {ω | ENNReal.ofReal (K * mleRate (fun n ↦ (Real.sqrt n)⁻¹) n) <
      hdist ref unitDensity (estimator X n ω)} = univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    rw [hdist_estimator X hTn ω, ENNReal.ofReal_lt_ofReal_iff gap_pos]
    exact hsmall
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) :=
    calc (1 : ℝ≥0∞) = Pr univ := measure_univ.symm
      _ = Pr {ω | ENNReal.ofReal (K * mleRate (fun n ↦ (Real.sqrt n)⁻¹) n) <
            hdist ref unitDensity (estimator X n ω)} := by rw [hall]
      _ ≤ ENNReal.ofReal (1 / 2) := hN n hNn
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  norm_num at hle

/-! ### Satisfiability of the hypotheses of the main theorems -/

section Satisfiable

open OneRadius

theorem mixLog_self {𝒳 : Type*} (p : 𝒳 → ℝ≥0) (x : 𝒳) : mixLog p p x = 0 := by
  unfold mixLog
  split_ifs with h
  · rfl
  · have hp : (p x : ℝ) ≠ 0 := by exact_mod_cast h
    rw [show ((p x : ℝ) + p x) / (2 * p x) = 1 by field_simp; ring, Real.log_one]

theorem annularTail_singleton {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    (p : 𝒳 → ℝ≥0) (a : ℕ → ℝ) : AnnularTailCondition μ p (fun _ ↦ {p}) a := by
  intro ε _
  refine ⟨0, 0, fun n _ ↦ ?_⟩
  have hzero : ∀ j, shellTerm μ p {p} n (a n) j = 0 := by
    intro j
    have : annulus μ p {p} (shellScale (a n) j) = ∅ := by
      ext q
      simp only [annulus, mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h, -⟩
      rw [hdist_self] at h
      exact absurd h (not_lt.2 zero_le)
    simp [shellTerm, annulusEntropy, this]
  simp [shellTail, shellSum, hzero]

/-- **Non-vacuity of `outerBigO_hdist_of_comparator`**: applied to uniform i.i.d. data,
`Sₙ = {p₀}`, `p̂ₙ = p₀`, `aₙ = n^{-1/2}`, `Zₙ = 0`, `Gₙ = ∅`. -/
theorem comparator_nonvacuous : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω)
    (_X : ℕ → Ω → ℝ), OuterBigO Pr (fun _ _ ↦ hdist ref unitDensity unitDensity)
      fun n ↦ (Real.sqrt n)⁻¹ := by
  obtain ⟨Ω, mΩ, Pr, X, hM⟩ := exists_iidModel
  exact ⟨Ω, mΩ, Pr, X, outerBigO_hdist_of_comparator hM
    (S := fun _ ↦ {unitDensity}) (phat := fun _ _ ↦ unitDensity)
    (fun _ p hp ↦ (mem_singleton_iff.1 hp) ▸ unitDensity_isProbDensity)
    (fun _ _ ↦ mem_singleton _)
    ⟨1, fun n hn ↦ inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))⟩
    (fun _ _ ↦ 0) (fun _ ↦ ∅)
    ⟨0, fun n _ ↦ Filter.Eventually.of_forall fun ω _ _ ↦ by simp [sampleMean, mixLog_self]⟩
    (fun ε _ ↦ ⟨0, fun n _ ↦ by simp⟩)
    (OuterBigO.of_le (fun n ↦ sq_nonneg _) le_rfl ⟨0, fun n _ ω ↦ zero_le⟩)
    (annularTail_singleton _ _ _)⟩

/-- **Non-vacuity of `outerBigO_hdist_sieveMLE_annular`**: applied to uniform i.i.d. data,
`Sₙ = {p₀}`, `p̂ₙ = pₙ = p₀`, `δₙ = n^{-1/2}`, `D = m = 0`. -/
theorem sieveMLE_annular_nonvacuous : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω)
    (_X : ℕ → Ω → ℝ), OuterBigO Pr (fun _ _ ↦ hdist ref unitDensity unitDensity)
      (mleRate fun n ↦ (Real.sqrt n)⁻¹) := by
  obtain ⟨Ω, mΩ, Pr, X, hM⟩ := exists_iidModel
  exact ⟨Ω, mΩ, Pr, X, outerBigO_hdist_sieveMLE_annular hM
    (S := fun _ ↦ {unitDensity}) (phat := fun _ _ ↦ unitDensity)
    (fun _ p hp ↦ (mem_singleton_iff.1 hp) ▸ unitDensity_isProbDensity)
    (fun _ _ ↦ mem_singleton _) (pn := fun _ ↦ unitDensity)
    (fun _ ↦ unitDensity_isProbDensity) (fun n ↦ inv_nonneg.2 (Real.sqrt_nonneg _))
    (D := 0) (m := 0) le_rfl le_rfl
    ⟨0, fun n _ ↦ by rw [hdist_self]; exact zero_le⟩
    ⟨0, fun n _ ↦ by rw [sqLogTail_self]; exact zero_le⟩
    ⟨0, fun n _ ↦ law_unitDensity_zero⟩
    (OuterBigO.of_le (fun n ↦ sq_nonneg _) le_rfl
      ⟨0, fun n _ ω ↦ by rw [logLikDeficit_self]; exact zero_le⟩)
    (annularTail_singleton _ _ _)⟩

/-- **Non-vacuity of `boundedOuterProb_hdist_vdvw_of_isMLE`** (van der Vaart and Wellner 2023,
Theorem 3.4.12): applied to uniform i.i.d. data, `Sₙ = {p₀}`, `p̂ₙ = pₙ = p₀`,
`δₙ = n^{-1/2}`, `N₀ = 1`, `K = 1`, `D = 0`, `C = 1`. -/
theorem vdvw_isMLE_nonvacuous : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω)
    (_X : ℕ → Ω → ℝ), MEstimators.BoundedOuterProb (fun _ : ℕ ↦ Pr)
      fun n _ ↦ (hdist ref unitDensity unitDensity).toReal / (Real.sqrt n)⁻¹ := by
  obtain ⟨Ω, mΩ, Pr, X, hM⟩ := exists_iidModel
  refine ⟨Ω, mΩ, Pr, X, boundedOuterProb_hdist_vdvw_of_isMLE hM
    (S := fun _ ↦ {unitDensity}) (phat := fun _ _ ↦ unitDensity)
    (fun _ p hp ↦ (mem_singleton_iff.1 hp) ▸ unitDensity_isProbDensity)
    (fun _ _ ↦ mem_singleton _)
    (fun n ω p hp ↦ by rw [mem_singleton_iff.1 hp]) (pn := fun _ ↦ unitDensity)
    (fun _ ↦ mem_singleton _) (N₀ := 1)
    (fun n hn ↦ inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))) (K := 1) (D := 0) (C := 1)
    le_rfl one_pos (fun n x ↦ by rw [one_mul])
    (fun n _ ↦ by rw [hdist_self]; exact zero_le) (fun n _ ↦ ?_)⟩
  rw [one_mul, mul_comm, inv_sq_mul_self]
  refine hBracketingIntegral_le_of_subset_singleton ref unitDensity_isProbDensity.measurable ?_
    subset_rfl _
  rw [unitDensity_isProbDensity.lintegral_eq_one]
  exact ENNReal.one_lt_top

/-- **Non-vacuity of `outerBigO_hdist_of_weakLawTruncation`**: applied to uniform i.i.d. data,
`Sₙ = {p₀}`, `p̂ₙ = pₙ = p₀`, `aₙ = n^{-1/2}`, `c = 1`, `D = 0`, and (W) with `Lₙ = ⊤`,
`M = 0`. -/
theorem weakLaw_nonvacuous : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω)
    (_X : ℕ → Ω → ℝ), OuterBigO Pr (fun _ _ ↦ hdist ref unitDensity unitDensity)
      fun n ↦ (Real.sqrt n)⁻¹ := by
  obtain ⟨Ω, mΩ, Pr, X, hM⟩ := exists_iidModel
  have hW : WeakLawTruncation ref unitDensity (fun _ ↦ unitDensity)
      fun n ↦ (Real.sqrt n)⁻¹ := by
    refine ⟨fun _ ↦ ⊤, 0, fun ε _ ↦ ⟨0, fun n _ ↦ by simp⟩, 0, fun n _ ↦ ?_⟩
    have h0 : ∀ x, logTailAt 4 unitDensity unitDensity x = 0 := by
      intro x
      simp [logTailAt, unitDensity]
    simp [h0]
  exact ⟨Ω, mΩ, Pr, X, outerBigO_hdist_of_weakLawTruncation hM
    (S := fun _ ↦ {unitDensity}) (phat := fun _ _ ↦ unitDensity)
    (fun _ p hp ↦ (mem_singleton_iff.1 hp) ▸ unitDensity_isProbDensity)
    (fun _ _ ↦ mem_singleton _)
    ⟨1, fun n hn ↦ inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))⟩
    (fun _ ↦ unitDensity_isProbDensity) (c := 1) (D := 0) le_rfl
    ⟨0, fun n _ ↦ by rw [one_mul]⟩
    ⟨0, fun n _ ↦ by rw [hdist_self]; exact zero_le⟩ hW
    (OuterBigO.of_le (fun n ↦ sq_nonneg _) le_rfl
      ⟨0, fun n _ ω ↦ by rw [logLikDeficit_self]; exact zero_le⟩)
    (annularTail_singleton _ _ _)⟩

/-- **Condition (H) with `β = 0 < 1` is satisfiable**: for any probability density `p₀`, the
model `Sₙ = {p₀}` satisfies the power envelope with `C = 2`, `β = 0`, `aₙ = n^{-1/4}`. -/
theorem powerEnvelope_beta_zero_nonvacuous {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {p₀ : 𝒳 → ℝ≥0} (hp₀ : IsProbDensity μ p₀) :
    PowerEnvelopeCondition μ p₀ (fun _ ↦ {p₀}) fun n ↦ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  refine ⟨2, 0, two_pos, by norm_num, 1, fun n hn r _ hr2 ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hval : 2 * Real.sqrt n * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ (2 - 0 : ℝ) * r ^ (0 : ℝ) = 2 := by
    rw [Real.rpow_zero, mul_one, ← Real.rpow_mul hn0.le, Real.sqrt_eq_rpow, mul_assoc,
      ← Real.rpow_add hn0]
    norm_num
  rw [hval]
  refine (hBracketingIntegral_le_of_subset_singleton μ hp₀.measurable ?_
    (by exact fun _ hp ↦ hp.1) r).trans (ENNReal.ofReal_le_ofReal hr2)
  rw [hp₀.lintegral_eq_one]
  exact ENNReal.one_lt_top

end Satisfiable

end EmpiricalProcess.MaximumLikelihood
