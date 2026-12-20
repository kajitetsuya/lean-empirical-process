/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MaximumLikelihood.Rate

/-!
# Maximum likelihood: the weak-law (truncated log-tail) form of the rate theorem

The rate theorems `outerBigO_hdist_mle_of_moments` and `outerBigO_hdist_sieveMLE_annular`
control the comparator `(ℙₙ log(p₀/pₙ))⁺` through a *squared*
log-tail moment. This file replaces it by a weak-law truncation condition that needs no second
moment, and not even absolute continuity of `P₀` with respect to `Pₙ = pₙ · μ`.

## Main results

* `outerBigO_hdist_mle_of_dominated`: **dominated comparator.** If `log(p₀/pₙ) ≤ gₙ` at every
  point where `p₀, pₙ > 0` outside a measurable set `Bₙ`, `n P₀(Bₙ ∪ {pₙ = 0}) → 0`, the
  likelihood deficit and `(ℙₙ gₙ)⁺` are `O*_P(aₙ²)`, and (D) holds at `aₙ`, then
  `h(p₀, p̂ₙ) = O*_P(aₙ)`.
* `outerBigO_hdist_of_weakLawTruncation`: **weak-law form.** With the extended log tail `Tₙ = extTail p₀ pₙ`
  (`⊤` on the singular set `{p₀ > 0 = pₙ}`, `log(p₀/pₙ)` on `{p₀ > 4pₙ > 0}`, `0` elsewhere),
  condition (W) (`WeakLawTruncation`): thresholds `Lₙ ∈ [0, ∞]` with `n P₀(Tₙ > Lₙ) → 0` and
  `P₀[Tₙ 1{Tₙ ≤ Lₙ}] ≤ M aₙ²` eventually; together with `h(p₀, pₙ) ≤ D aₙ`, `n^{-1/2} ≤ c aₙ`, a
  likelihood deficit `O*_P(aₙ²)` and (D), `h(p₀, p̂ₙ) = O*_P(aₙ)`.
* `weakLawTruncation_of_firstLogTail`: the first-moment log tail
  `P₀[log(p₀/pₙ); p₀ > 4pₙ] ≤ M aₙ²` plus `P₀(pₙ = 0) = 0` gives (W) with `Lₙ = ⊤`;
  `firstLogTail_le_of_sqLogTail`: the squared log tail bounds the first-moment one.
* `outerBigO_hdist_of_firstLogTail`, and the sieve-MLE forms at `aₙ = max(δₙ, n^{-1/2})`:
  `outerBigO_hdist_sieveMLE_of_weakLawTruncation` (with `_of_powerEnvelope`, `_of_wholeSieve`) and
  `outerBigO_hdist_sieveMLE_of_firstLogTail`.

## Proof idea

On `{p₀ ≤ 4pₙ}`, `log(p₀/pₙ) ≤ 2wₙ + 4wₙ²` with `wₙ = 1 − √(pₙ/p₀)` (`log_div_le_dev`), and
`P₀ wₙ² ≤ h²`, `P₀ wₙ ≤ h²/2`; on the tail, off the event `{Tₙ > Lₙ}`, the log ratio is the
truncated tail. Chebyshev handles `ℙₙ wₙ`, Markov handles the nonnegative `ℙₙ wₙ²` and the
truncated tail, and the observations avoid `{Tₙ > Lₙ} ∪ {pₙ = 0}` with probability
`≥ 1 − 2n P₀(Tₙ > Lₙ)`. The constants are the library's own. All hypotheses are eventual.
-/

namespace EmpiricalProcess.MaximumLikelihood

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The dominated comparator -/

/-- `½ (Eₙ + (ℙₙ gₙ)⁺)`, `Eₙ` the likelihood deficit of `p̂ₙ` relative to `pₙ`. -/
noncomputable def dominatedComparator {Ω : Type*} (X : ℕ → Ω → 𝒳) (pn : ℕ → 𝒳 → ℝ≥0)
    (phat : ℕ → Ω → 𝒳 → ℝ≥0) (g : ℕ → 𝒳 → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  2⁻¹ * (logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω) +
    ENNReal.ofReal (sampleMean X n (g n) ω))

/-- The event that one of the first `n` observations falls in `Cₙ`. -/
def badEvent {Ω : Type*} (X : ℕ → Ω → 𝒳) (C : ℕ → Set 𝒳) (n : ℕ) : Set Ω :=
  {ω | ∃ i : Fin n, X i ω ∈ C n}

section Dominated

variable {μ : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ℕ → Ω → 𝒳}
  {p₀ : 𝒳 → ℝ≥0} {S : ℕ → Set (𝒳 → ℝ≥0)} {phat : ℕ → Ω → 𝒳 → ℝ≥0} {a : ℕ → ℝ}

theorem measure_badEvent_le (hM : IIDDensityModel μ Pr X p₀) {C : ℕ → Set 𝒳}
    (hC : ∀ n, MeasurableSet (C n)) (n : ℕ) :
    Pr (badEvent X C n) ≤ n * law μ p₀ (C n) := by
  calc Pr (badEvent X C n) = Pr (⋃ i : Fin n, X i ⁻¹' C n) := by
        congr 1; ext ω; simp [badEvent]
    _ ≤ ∑ i : Fin n, Pr (X i ⁻¹' C n) := measure_iUnion_fintype_le _ _
    _ = ∑ _i : Fin n, law μ p₀ (C n) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hM.law_obs i, Measure.map_apply (hM.measurable_obs i) (hC n)]
    _ = n * law μ p₀ (C n) := by simp

/-- **Rate under a dominated comparator** (see the module docstring). -/
theorem outerBigO_hdist_mle_of_dominated (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    (ha : ∃ N, ∀ n ≥ N, 0 < a n) {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, Measurable (pn n))
    {g : ℕ → 𝒳 → ℝ} {B : ℕ → Set 𝒳} (hB : ∀ n, MeasurableSet (B n))
    (hdom : ∀ n x, 0 < p₀ x → 0 < pn n x → x ∉ B n → logRatio p₀ (pn n) x ≤ g n x)
    (hbad : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (n : ℝ≥0∞) * law μ p₀ (B n ∪ {x | pn n x = 0}) ≤ ENNReal.ofReal ε)
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ a n ^ 2)
    (hg : OuterBigO Pr (fun n ω ↦ ENNReal.ofReal (sampleMean X n (g n) ω)) fun n ↦ a n ^ 2)
    (hD : AnnularTailCondition μ p₀ S a) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) a := by
  have hC : ∀ n, MeasurableSet (B n ∪ {x | pn n x = 0}) := fun n ↦
    (hB n).union (measurableSet_eq_fun (hpn n) measurable_const)
  refine outerBigO_hdist_of_comparator hM hS hphat ha (dominatedComparator X pn phat g)
    (badEvent X fun n ↦ B n ∪ {x | pn n x = 0}) ⟨0, fun n _ ↦ ?_⟩ ?_ ?_ hD
  · have hpos : ∀ᵐ ω ∂Pr, ∀ i : Fin n, 0 < p₀ (X i ω) := by
      rw [ae_all_iff]
      intro i
      have h1 : ∀ᵐ y ∂(Pr.map (X i)), 0 < p₀ y := by
        rw [hM.law_obs i]; exact ae_law_pos hM.density.measurable
      exact ae_of_ae_map (hM.measurable_obs i).aemeasurable h1
    filter_upwards [hpos] with ω hω hG hZ
    have hω' : ∀ i : Fin n, 0 < pn n (X i ω) ∧ X i ω ∉ B n := by
      intro i
      refine ⟨pos_iff_ne_zero.2 fun h0 ↦ hG ⟨i, ?_⟩, fun hb ↦ hG ⟨i, ?_⟩⟩
      · exact Or.inr h0
      · exact Or.inl hb
    have hmean : sampleMean X n (logRatio p₀ (pn n)) ω ≤ sampleMean X n (g n) ω :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        hdom n _ (hω i) (hω' i).1 (hω' i).2) (inv_nonneg.2 (Nat.cast_nonneg _))
    have hle : likelihoodComparator X p₀ pn phat n ω ≤ dominatedComparator X pn phat g n ω := by
      unfold likelihoodComparator dominatedComparator
      gcongr
    have hZ0 := ne_top_of_le_ne_top hZ hle
    have h1 := neg_toReal_likelihoodComparator_le (fun i ↦ ⟨hω i, (hω' i).1⟩) hZ0
    have h2 := ENNReal.toReal_mono hZ hle
    linarith
  · intro ε hε
    obtain ⟨N, hN⟩ := hbad ε hε
    exact ⟨N, fun n hn ↦ (measure_badEvent_le hM hC n).trans (hN n hn)⟩
  · have h := (hdef.add hg fun n ↦ sq_nonneg _).const_mul 2⁻¹
    refine h.mono ⟨0, fun n _ ω ↦ ?_⟩
    have e : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by simp
    simp only [dominatedComparator, Pi.add_apply, e, le_refl]

end Dominated

/-! ### Markov's bound for sample means of nonnegative functions -/

/-- If `fₙ ≥ 0` and `P₀ fₙ ≤ C bₙ` eventually (`bₙ > 0`), then `ℙₙ fₙ = O*_P(bₙ)`. Only identical
distribution of the observations is used. -/
theorem outerBigO_sampleMean_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : ℕ → Ω → 𝒳} {P : Measure 𝒳} (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, Pr.map (X i) = P) {f : ℕ → 𝒳 → ℝ} (hfm : ∀ n, Measurable (f n))
    (hf0 : ∀ n x, 0 ≤ f n x) {b : ℕ → ℝ} (hb : ∃ N, ∀ n ≥ N, 0 < b n) {C : ℝ}
    (hbound : ∃ N, ∀ n ≥ N, ∫⁻ x, ENNReal.ofReal (f n x) ∂P ≤ ENNReal.ofReal (C * b n)) :
    OuterBigO Pr (fun n ω ↦ ENNReal.ofReal (sampleMean X n (f n) ω)) b := by
  obtain ⟨N₁, hN₁⟩ := hb
  obtain ⟨N₂, hN₂⟩ := hbound
  intro ε hε
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set K : ℝ := (C' + 1) / ε with hKdef
  have hK : 0 < K := by positivity
  refine ⟨K, hK, max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn' := hn
  simp only [ge_iff_le, max_le_iff] at hn'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn'
  have hbn := hN₁ n h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
  have hsum : Measurable fun ω ↦ ∑ i : Fin n, f n (X i ω) :=
    Finset.measurable_sum _ fun i _ ↦ (hfm n).comp (hX i)
  have hYm : Measurable fun ω ↦ ENNReal.ofReal (sampleMean X n (f n) ω) :=
    (show Measurable fun ω ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : Fin n, f n (X i ω)) from
      (measurable_const.mul hsum).ennreal_ofReal)
  have hmi : ∀ i : Fin n, Measurable fun ω ↦ ENNReal.ofReal (f n (X i ω)) := fun i ↦
    ((hfm n).comp (hX i)).ennreal_ofReal
  have hs' : Measurable fun ω ↦ ∑ i : Fin n, ENNReal.ofReal (f n (X i ω)) :=
    Finset.measurable_sum _ fun i _ ↦ hmi i
  have hE : ∫⁻ ω, ENNReal.ofReal (sampleMean X n (f n) ω) ∂Pr =
      ∫⁻ x, ENNReal.ofReal (f n x) ∂P := by
    have hpt : ∀ ω, ENNReal.ofReal (sampleMean X n (f n) ω) =
        ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (f n (X i ω)) := by
      intro ω
      rw [sampleMean, ENNReal.ofReal_mul (inv_nonneg.2 hn0.le),
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf0 n _]
    simp_rw [hpt]
    rw [lintegral_const_mul _ hs', lintegral_finsetSum _ fun i _ ↦ hmi i]
    have hi : ∀ i : Fin n, ∫⁻ ω, ENNReal.ofReal (f n (X i ω)) ∂Pr =
        ∫⁻ x, ENNReal.ofReal (f n x) ∂P := by
      intro i
      rw [← hlaw i, lintegral_map (hfm n).ennreal_ofReal (hX i)]
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n),
      one_mul]
  have hKb : 0 < K * b n := mul_pos hK hbn
  calc Pr {ω | ENNReal.ofReal (K * b n) < ENNReal.ofReal (sampleMean X n (f n) ω)}
      ≤ Pr {ω | ENNReal.ofReal (K * b n) ≤ ENNReal.ofReal (sampleMean X n (f n) ω)} :=
        measure_mono fun ω hω ↦ by
          simp only [mem_ofPred_eq] at hω ⊢; exact hω.le
    _ ≤ (∫⁻ ω, ENNReal.ofReal (sampleMean X n (f n) ω) ∂Pr) / ENNReal.ofReal (K * b n) :=
        meas_ge_le_lintegral_div hYm.aemeasurable (ENNReal.ofReal_pos.2 hKb).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C' * b n) / ENNReal.ofReal (K * b n) := by
        rw [hE]
        refine ENNReal.div_le_div_right ((hN₂ n h2).trans (ENNReal.ofReal_le_ofReal ?_)) _
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hbn.le
    _ = ENNReal.ofReal (C' * b n / (K * b n)) := (ENNReal.ofReal_div_of_pos hKb).symm
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_mul_right _ _ hbn.ne', div_le_iff₀ hK,
          show ε * K = C' + 1 by rw [hKdef]; field_simp]
        linarith

/-! ### The truncated log tail -/

/-- Extended log tail at cutoff c, for the weak-law variant of VW (2023),
Theorem 3.4.12, p. 443. At c = 4 this is extTail. -/
noncomputable def logTailAt (c : ℝ) (p q : 𝒳 → ℝ≥0) (x : 𝒳) : ℝ≥0∞ :=
  if 0 < p x ∧ q x = 0 then ⊤
  else if c * (q x : ℝ) < p x then ENNReal.ofReal (logRatio p q x) else 0

/-- The extended log tail: `⊤` where `p₀ > 0 = q`, `log(p₀/q)` where `p₀ > 4q > 0`, and `0`
otherwise. -/
noncomputable def extTail (p₀ q : 𝒳 → ℝ≥0) (x : 𝒳) : ℝ≥0∞ :=
  logTailAt 4 p₀ q x

/-- The truncated tail `T 1{T ≤ L}`. -/
noncomputable def truncTail (p₀ q : 𝒳 → ℝ≥0) (L : ℝ≥0∞) (x : 𝒳) : ℝ≥0∞ :=
  if extTail p₀ q x ≤ L then extTail p₀ q x else 0

/-- The truncation condition from the weak-law version of VW (2023), Theorem 3.4.12,
p. 443, at arbitrary fixed cutoff c. The condition at 4 is WeakLawTruncation. -/
def WeakLawTruncationAt (c : ℝ) (μ : Measure 𝒳) (p : 𝒳 → ℝ≥0) (q : ℕ → 𝒳 → ℝ≥0) (a : ℕ → ℝ) : Prop :=
  ∃ L : ℕ → ℝ≥0∞, ∃ M : ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (n : ℝ≥0∞) * law μ p {x | L n < logTailAt c p (q n) x} ≤ ENNReal.ofReal ε) ∧
    ∃ N : ℕ, ∀ n ≥ N,
      ∫⁻ x, (if logTailAt c p (q n) x ≤ L n then logTailAt c p (q n) x else 0)
        ∂law μ p ≤ ENNReal.ofReal (M * a n ^ 2)

/-- Condition (W), the weak-law truncation of the log tail at the rates `aₙ`: thresholds
`Lₙ ∈ [0, ∞]` and a constant `M` with `n P₀(Tₙ > Lₙ) → 0` and, eventually,
`P₀[Tₙ 1{Tₙ ≤ Lₙ}] ≤ M aₙ²`, where `Tₙ = extTail p₀ pₙ`. -/
def WeakLawTruncation (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (pn : ℕ → 𝒳 → ℝ≥0) (a : ℕ → ℝ) :
    Prop :=
  WeakLawTruncationAt 4 μ p₀ pn a

/-- The first-moment log tail `∫ p₀ log(p₀/q) 1{p₀ > 4q} dμ` (Lean's `log(p₀/0) = 0`). -/
noncomputable def firstLogTail (μ : Measure 𝒳) (p₀ q : 𝒳 → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal
    (if 4 * (q x : ℝ) < p₀ x then (p₀ x : ℝ) * logRatio p₀ q x else 0) ∂μ

/-- `w = 1 − √(q/p₀)` on `{p₀ ≤ 4q}`, `0` on `{p₀ > 4q}`. -/
noncomputable def sqrtRatioDev (p₀ q : 𝒳 → ℝ≥0) (x : 𝒳) : ℝ :=
  if 4 * (q x : ℝ) < p₀ x then 0 else 1 - Real.sqrt (q x) / Real.sqrt (p₀ x)

/-- The real truncated tail `log(p₀/q) 1{p₀ > 4q, T ≤ L}`. -/
noncomputable def truncLogTail (p₀ q : 𝒳 → ℝ≥0) (L : ℝ≥0∞) (x : 𝒳) : ℝ :=
  if 4 * (q x : ℝ) < p₀ x ∧ extTail p₀ q x ≤ L then logRatio p₀ q x else 0

section Pointwise

variable {p₀ q : 𝒳 → ℝ≥0}

theorem measurable_extTail (hp₀ : Measurable p₀) (hq : Measurable q) :
    Measurable (extTail p₀ q) := by
  have hp₀r := measurable_coe_nnreal_real.comp hp₀
  have hqr := measurable_coe_nnreal_real.comp hq
  exact Measurable.ite ((measurableSet_lt (measurable_const (a := 0)) hp₀).inter
      (measurableSet_eq_fun hq (measurable_const (a := 0)))) measurable_const
    (Measurable.ite (measurableSet_lt (measurable_const.mul hqr) hp₀r)
      (measurable_logRatio hp₀ hq).ennreal_ofReal measurable_const)

theorem measurable_sqrtRatioDev (hp₀ : Measurable p₀) (hq : Measurable q) :
    Measurable (sqrtRatioDev p₀ q) := by
  have hp₀r := measurable_coe_nnreal_real.comp hp₀
  have hqr := measurable_coe_nnreal_real.comp hq
  exact Measurable.ite (measurableSet_lt (measurable_const.mul hqr) hp₀r) measurable_const
    (by fun_prop)

theorem measurable_truncLogTail (hp₀ : Measurable p₀) (hq : Measurable q) (L : ℝ≥0∞) :
    Measurable (truncLogTail p₀ q L) := by
  have hp₀r := measurable_coe_nnreal_real.comp hp₀
  have hqr := measurable_coe_nnreal_real.comp hq
  exact Measurable.ite ((measurableSet_lt (measurable_const.mul hqr) hp₀r).inter
      (measurableSet_le (measurable_extTail hp₀ hq) measurable_const))
    (measurable_logRatio hp₀ hq) measurable_const

/-- `log(a/b) ≤ 2w + 4w²`, `w = 1 − √b/√a`, for `0 < a ≤ 4b`. -/
theorem log_div_le_dev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ 4 * b) :
    Real.log (a / b) ≤ 2 * (1 - Real.sqrt b / Real.sqrt a) +
      4 * (1 - Real.sqrt b / Real.sqrt a) ^ 2 := by
  set x := Real.sqrt a with hxdef
  set y := Real.sqrt b with hydef
  have hx : 0 < x := Real.sqrt_pos.2 ha
  have hy : 0 < y := Real.sqrt_pos.2 hb
  have hxa : x ^ 2 = a := Real.sq_sqrt ha.le
  have hyb : y ^ 2 = b := Real.sq_sqrt hb.le
  have hxy : x ≤ 2 * y := by nlinarith
  have hl : Real.log (a / b) = 2 * Real.log (x / y) := by
    rw [show a / b = (x / y) ^ 2 by rw [div_pow, hxa, hyb], Real.log_pow]; push_cast; ring
  have hlr : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  set t := y / x with ht
  have ht0 : 0 < t := div_pos hy hx
  have ht2 : 2⁻¹ ≤ t := by rw [ht, le_div_iff₀ hx]; linarith
  have hinv : x / y = t⁻¹ := by rw [ht, inv_div]
  have hu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
  have key : t⁻¹ - 1 = (1 - t) + (1 - t) ^ 2 * t⁻¹ := by
    linear_combination (2 - t) * hu
  have hti : t⁻¹ ≤ 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2⁻¹) ht2
    simpa using this
  have h3 : (1 - t) ^ 2 * t⁻¹ ≤ (1 - t) ^ 2 * 2 := mul_le_mul_of_nonneg_left hti (sq_nonneg _)
  have hlr' : Real.log (x / y) ≤ t⁻¹ - 1 := hlr.trans_eq (by rw [hinv])
  rw [hl]
  nlinarith

omit [MeasurableSpace 𝒳] in
/-- Off `{p₀ > 4q, T > L}`, where `p₀, q > 0`: `log(p₀/q) ≤ 2w + 4w² + τ`. -/
theorem logRatio_le_dev (L : ℝ≥0∞) {x : 𝒳} (hp : 0 < p₀ x) (hq : 0 < q x)
    (hL : extTail p₀ q x ≤ L) :
    logRatio p₀ q x ≤ 2 * sqrtRatioDev p₀ q x + 4 * sqrtRatioDev p₀ q x ^ 2 +
      truncLogTail p₀ q L x := by
  unfold sqrtRatioDev truncLogTail
  by_cases h4 : 4 * (q x : ℝ) < p₀ x
  · rw [ite_eq_left h4, ite_eq_left ⟨h4, hL⟩]; simp
  · rw [ite_eq_right h4, ite_eq_right (fun h ↦ h4 h.1), add_zero]
    exact log_div_le_dev (by exact_mod_cast hp) (by exact_mod_cast hq) (not_lt.1 h4)

omit [MeasurableSpace 𝒳] in
theorem truncLogTail_nonneg (L : ℝ≥0∞) (x : 𝒳) : 0 ≤ truncLogTail p₀ q L x := by
  unfold truncLogTail
  split_ifs with h
  · unfold logRatio
    rcases (q x).coe_nonneg.eq_or_lt with h0 | hq
    · rw [← h0, div_zero, Real.log_zero]
    · exact Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith [h.1])
  · exact le_rfl

omit [MeasurableSpace 𝒳] in
theorem ofReal_truncLogTail_le (L : ℝ≥0∞) (x : 𝒳) :
    ENNReal.ofReal (truncLogTail p₀ q L x) ≤ truncTail p₀ q L x := by
  unfold truncLogTail truncTail
  split_ifs with h1 h2
  · unfold extTail logTailAt
    split_ifs with h3 h4
    · exact le_top
    · exact le_rfl
    · exact absurd h1.1 h4
  · exact absurd h1.2 h2
  · simp
  · simp

omit [MeasurableSpace 𝒳] in
/-- `p₀ w² ≤ (√p₀ − √q)²`. -/
theorem mul_sqrtRatioDev_sq_le (x : 𝒳) :
    (p₀ x : ℝ) * sqrtRatioDev p₀ q x ^ 2 ≤ (Real.sqrt (p₀ x) - Real.sqrt (q x)) ^ 2 := by
  unfold sqrtRatioDev
  split_ifs
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  rcases (p₀ x).coe_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; positivity
  set s := Real.sqrt (p₀ x) with hs_def
  set y := Real.sqrt (q x) with hy_def
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have hp : (p₀ x : ℝ) = s ^ 2 := (Real.sq_sqrt hpos.le).symm
  have hu : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  rw [hp, div_eq_mul_inv]
  refine le_of_eq ?_
  linear_combination (-2 * s * y + y ^ 2 * (s * s⁻¹ + 1)) * hu

omit [MeasurableSpace 𝒳] in
/-- `p₀ w ≤ ((√p₀ − √q)² + (p₀ − q))/2`. -/
theorem mul_sqrtRatioDev_le (x : 𝒳) :
    (p₀ x : ℝ) * sqrtRatioDev p₀ q x ≤
      ((Real.sqrt (p₀ x) - Real.sqrt (q x)) ^ 2 + ((p₀ x : ℝ) - q x)) / 2 := by
  have hp := Real.sq_sqrt (p₀ x).coe_nonneg
  have hq := Real.sq_sqrt (q x).coe_nonneg
  have hs0 := Real.sqrt_nonneg (p₀ x : ℝ)
  have hy0 := Real.sqrt_nonneg (q x : ℝ)
  unfold sqrtRatioDev
  split_ifs with h4
  · rw [mul_zero]
    have hlt : Real.sqrt (q x) < Real.sqrt (p₀ x) := by nlinarith
    nlinarith
  rcases (p₀ x).coe_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, Real.sqrt_zero]
    nlinarith
  set s := Real.sqrt (p₀ x) with hs_def
  set y := Real.sqrt (q x) with hy_def
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have hu : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  rw [← hp, ← hq, div_eq_mul_inv]
  refine le_of_eq ?_
  linear_combination (-s * y) * hu

end Pointwise

/-! ### Moments -/

section Moments

variable {μ : Measure 𝒳} {p₀ q : 𝒳 → ℝ≥0}

/-- `P₀ w² ≤ h²`, `w ∈ L²(P₀)` and `P₀ w ≤ h²/2`. -/
theorem sqrtRatioDev_moments (hp₀ : IsProbDensity μ p₀) (hq : IsProbDensity μ q) :
    ∫⁻ x, ENNReal.ofReal (sqrtRatioDev p₀ q x ^ 2) ∂(law μ p₀) ≤ hellingerFunSq μ p₀ q ∧
      MemLp (sqrtRatioDev p₀ q) 2 (law μ p₀) ∧
      ∫ x, sqrtRatioDev p₀ q x ∂(law μ p₀) ≤ (hellingerFunSq μ p₀ q).toReal / 2 := by
  have : IsProbabilityMeasure (law μ p₀) := isProbabilityMeasure_law hp₀
  have hwm := measurable_sqrtRatioDev hp₀.measurable hq.measurable
  have hp₀r := measurable_coe_nnreal_real.comp hp₀.measurable
  have hqr := measurable_coe_nnreal_real.comp hq.measurable
  set d : 𝒳 → ℝ := fun x ↦ (Real.sqrt (p₀ x) - Real.sqrt (q x)) ^ 2 with hd
  have hdm : Measurable d := by simp only [hd]; fun_prop
  have L2 : ∫⁻ x, ENNReal.ofReal (sqrtRatioDev p₀ q x ^ 2) ∂(law μ p₀) ≤
      hellingerFunSq μ p₀ q := by
    rw [lintegral_law hp₀.measurable (g := fun x ↦ ENNReal.ofReal (sqrtRatioDev p₀ q x ^ 2))
      (hwm.pow_const 2).ennreal_ofReal]
    unfold hellingerFunSq
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p₀ x).coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_sqrtRatioDev_sq_le x)
  have hsqint : Integrable (fun x ↦ sqrtRatioDev p₀ q x ^ 2) (law μ p₀) :=
    ⟨(hwm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg _)).2
        (lt_of_le_of_lt L2 (hellingerFunSq_ne_top μ hp₀ hq).lt_top)⟩
  have hmem : MemLp (sqrtRatioDev p₀ q) 2 (law μ p₀) :=
    (memLp_two_iff_integrable_sq hwm.aestronglyMeasurable).2 hsqint
  refine ⟨L2, hmem, ?_⟩
  have hint : Integrable (sqrtRatioDev p₀ q) (law μ p₀) := hmem.integrable one_le_two
  have hpm : Integrable (fun x ↦ (p₀ x : ℝ) * sqrtRatioDev p₀ q x) μ := by
    have := (integrable_withDensity_iff_integrable_smul hp₀.measurable).1 hint
    simpa [NNReal.smul_def, smul_eq_mul] using this
  have hint0 := integrable_coe_of_isProbDensity hp₀
  have hintq := integrable_coe_of_isProbDensity hq
  have hdint : Integrable d μ :=
    (hint0.add hintq).mono' hdm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [hd]; positivity)]
        simp only [hd, Pi.add_apply]
        have h1 := Real.sq_sqrt (p₀ x).coe_nonneg
        have h2 := Real.sq_sqrt (q x).coe_nonneg
        nlinarith [mul_nonneg (Real.sqrt_nonneg (p₀ x : ℝ)) (Real.sqrt_nonneg (q x : ℝ))])
  have hlaw : ∫ x, sqrtRatioDev p₀ q x ∂(law μ p₀) =
      ∫ x, (p₀ x : ℝ) * sqrtRatioDev p₀ q x ∂μ := by
    rw [law, integral_withDensity_eq_integral_smul hp₀.measurable]; rfl
  have hA : Integrable (fun x ↦ d x + ((p₀ x : ℝ) - q x)) μ := hdint.add (hint0.sub hintq)
  rw [hlaw]
  calc ∫ x, (p₀ x : ℝ) * sqrtRatioDev p₀ q x ∂μ
      ≤ ∫ x, (d x + ((p₀ x : ℝ) - q x)) / 2 ∂μ :=
        integral_mono hpm (hA.div_const 2) fun x ↦ mul_sqrtRatioDev_le x
    _ = (∫ x, d x ∂μ + (∫ x, (p₀ x : ℝ) ∂μ - ∫ x, (q x : ℝ) ∂μ)) / 2 := by
        rw [integral_div, integral_add (f := d) (g := fun x ↦ (p₀ x : ℝ) - q x) hdint
          (hint0.sub hintq), integral_sub hint0 hintq]
    _ = (hellingerFunSq μ p₀ q).toReal / 2 := by
        rw [integral_coe_of_isProbDensity hp₀, integral_coe_of_isProbDensity hq, sub_self,
          add_zero, integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun x ↦ by simp only [hd]; positivity) hdm.aestronglyMeasurable]
        rfl

/-- On the singular set the extended tail is `⊤`, so a finite truncated tail forces
`P₀(q = 0) ≤ P₀(T > L)`. -/
theorem law_zero_le_of_truncTail (hp₀ : IsProbDensity μ p₀) (hq : Measurable q) {L : ℝ≥0∞}
    (hfin : ∫⁻ x, truncTail p₀ q L x ∂(law μ p₀) ≠ ⊤) :
    law μ p₀ {x | q x = 0} ≤ law μ p₀ {x | L < extTail p₀ q x} := by
  have hT := measurable_extTail hp₀.measurable hq
  have hB : MeasurableSet {x | L < extTail p₀ q x} := measurableSet_lt measurable_const hT
  have hSg : MeasurableSet {x | 0 < p₀ x ∧ q x = 0} :=
    (measurableSet_lt (measurable_const (a := 0)) hp₀.measurable).inter
      (measurableSet_eq_fun hq (measurable_const (a := 0)))
  have hz : MeasurableSet {x | p₀ x = 0} := measurableSet_eq_fun hp₀.measurable measurable_const
  have h0 : law μ p₀ {x | p₀ x = 0} = 0 := by
    rw [law_apply _ _ hz]
    refine le_antisymm ?_ zero_le
    calc ∫⁻ x in {x | p₀ x = 0}, (p₀ x : ℝ≥0∞) ∂μ ≤ ∫⁻ _ in {x | p₀ x = 0}, 0 ∂μ :=
          setLIntegral_mono' hz fun x hx ↦ by
            simp [show p₀ x = 0 from hx]
      _ = 0 := lintegral_zero
  have hSB : law μ p₀ ({x | 0 < p₀ x ∧ q x = 0} \ {x | L < extTail p₀ q x}) = 0 := by
    by_contra hne
    have hle : ⊤ * law μ p₀ ({x | 0 < p₀ x ∧ q x = 0} \ {x | L < extTail p₀ q x}) ≤
        ∫⁻ x, truncTail p₀ q L x ∂(law μ p₀) := by
      rw [← lintegral_indicator_const (hSg.diff hB)]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ {x | 0 < p₀ x ∧ q x = 0} \ {x | L < extTail p₀ q x}
      · rw [indicator_of_mem hx]
        have hTx : extTail p₀ q x = ⊤ := by
          unfold extTail logTailAt; rw [ite_eq_left (show 0 < p₀ x ∧ q x = 0 from hx.1)]
        have hTL : extTail p₀ q x ≤ L := not_lt.1 hx.2
        unfold truncTail
        rw [ite_eq_left hTL, hTx]
      · rw [indicator_of_notMem hx]; exact zero_le
    rw [ENNReal.top_mul hne] at hle
    exact hfin (top_le_iff.1 hle)
  have hsub : {x | q x = 0} ⊆ {x | p₀ x = 0} ∪
      ({x | 0 < p₀ x ∧ q x = 0} \ {x | L < extTail p₀ q x}) ∪ {x | L < extTail p₀ q x} := by
    intro x hx
    by_cases hp : p₀ x = 0
    · exact Or.inl (Or.inl hp)
    by_cases hb : L < extTail p₀ q x
    · exact Or.inr hb
    · exact Or.inl (Or.inr ⟨⟨pos_iff_ne_zero.2 hp, hx⟩, hb⟩)
  calc law μ p₀ {x | q x = 0} ≤ _ := measure_mono hsub
    _ ≤ law μ p₀ {x | p₀ x = 0} +
          law μ p₀ ({x | 0 < p₀ x ∧ q x = 0} \ {x | L < extTail p₀ q x}) +
          law μ p₀ {x | L < extTail p₀ q x} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = law μ p₀ {x | L < extTail p₀ q x} := by rw [h0, hSB, zero_add, zero_add]

/-- The squared log tail and the Hellinger distance bound the first-moment log tail:
`P₀[ℓ; p₀ > 4q] ≤ P₀[ℓ²; p₀ > 4q] + h(p₀, q)²`. -/
theorem firstLogTail_le_of_sqLogTail (hp₀ : Measurable p₀) (hq : Measurable q) :
    firstLogTail μ p₀ q ≤ sqLogTail μ p₀ q + hellingerFunSq μ p₀ q := by
  have hp₀r := measurable_coe_nnreal_real.comp hp₀
  have hqr := measurable_coe_nnreal_real.comp hq
  have hdm : Measurable fun x ↦ ENNReal.ofReal ((Real.sqrt (p₀ x) - Real.sqrt (q x)) ^ 2) := by
    refine ENNReal.measurable_ofReal.comp ?_; fun_prop
  unfold firstLogTail sqLogTail hellingerFunSq
  rw [← lintegral_add_right _ hdm]
  refine lintegral_mono fun x ↦ ?_
  have hd0 : 0 ≤ (Real.sqrt (p₀ x) - Real.sqrt (q x)) ^ 2 := sq_nonneg _
  split_ifs with h4
  · rw [← ENNReal.ofReal_add (by positivity) hd0]
    refine ENNReal.ofReal_le_ofReal ?_
    set ℓ := logRatio p₀ q x
    have hp := Real.sq_sqrt (p₀ x).coe_nonneg
    have hqq := Real.sq_sqrt (q x).coe_nonneg
    have hs0 := Real.sqrt_nonneg (p₀ x : ℝ)
    have hy0 := Real.sqrt_nonneg (q x : ℝ)
    have hlt : 2 * Real.sqrt (q x) < Real.sqrt (p₀ x) := by nlinarith
    have hmass : (p₀ x : ℝ) ≤ 4 * (Real.sqrt (p₀ x) - Real.sqrt (q x)) ^ 2 := by nlinarith
    have hq4 : (p₀ x : ℝ) * ℓ ≤ (p₀ x : ℝ) * ℓ ^ 2 + (p₀ x : ℝ) / 4 := by
      nlinarith [mul_nonneg (p₀ x).coe_nonneg (sq_nonneg (ℓ - 1 / 2))]
    linarith
  · simp only [ENNReal.ofReal_zero, zero_add]; exact zero_le

end Moments

/-! ### The weak-law rate theorem -/

section WeakLaw

variable {μ : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ℕ → Ω → 𝒳}
  {p₀ : 𝒳 → ℝ≥0} {S : ℕ → Set (𝒳 → ℝ≥0)} {phat : ℕ → Ω → 𝒳 → ℝ≥0} {a : ℕ → ℝ}

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] in
theorem sampleMean_dev (X : ℕ → Ω → 𝒳) (n : ℕ) (f h k : 𝒳 → ℝ) (ω : Ω) :
    sampleMean X n (fun x ↦ 2 * f x + 4 * h x + k x) ω =
      2 * sampleMean X n f ω + 4 * sampleMean X n h ω + sampleMean X n k ω := by
  simp only [sampleMean, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Weak-law rate theorem** (see the module docstring): under (W) at the rates `aₙ`,
`h(p₀, pₙ) ≤ D aₙ`, `n^{-1/2} ≤ c aₙ`, a likelihood deficit `O*_P(aₙ²)` and (D),
`h(p₀, p̂ₙ) = O*_P(aₙ)`. No absolute continuity and no second log moment are assumed. -/
theorem outerBigO_hdist_of_weakLawTruncation (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    (ha : ∃ N, ∀ n ≥ N, 0 < a n) {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n))
    {c D : ℝ} (hD0 : 0 ≤ D) (hsqrt : ∃ N : ℕ, ∀ n ≥ N, (Real.sqrt n)⁻¹ ≤ c * a n)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * a n))
    (hW : WeakLawTruncation μ p₀ pn a)
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ a n ^ 2)
    (hD : AnnularTailCondition μ p₀ S a) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) a := by
  classical
  have := hM.probability
  have := isProbabilityMeasure_law hM.density
  obtain ⟨L, M, hW1, NW, hW2⟩ := hW
  obtain ⟨Na, hNa⟩ := ha
  obtain ⟨Nh, hNh⟩ := happrox
  obtain ⟨Ns, hNs⟩ := hsqrt
  have hTm : ∀ n, Measurable (extTail p₀ (pn n)) := fun n ↦
    measurable_extTail hM.density.measurable (hpn n).measurable
  have hwm : ∀ n, Measurable (sqrtRatioDev p₀ (pn n)) := fun n ↦
    measurable_sqrtRatioDev hM.density.measurable (hpn n).measurable
  have hτm : ∀ n, Measurable (truncLogTail p₀ (pn n) (L n)) := fun n ↦
    measurable_truncLogTail hM.density.measurable (hpn n).measurable (L n)
  refine outerBigO_hdist_mle_of_dominated hM hS hphat ⟨Na, hNa⟩ (fun n ↦ (hpn n).measurable)
    (g := fun n x ↦ 2 * sqrtRatioDev p₀ (pn n) x + 4 * sqrtRatioDev p₀ (pn n) x ^ 2 +
      truncLogTail p₀ (pn n) (L n) x)
    (B := fun n ↦ {x | L n < extTail p₀ (pn n) x})
    (fun n ↦ measurableSet_lt measurable_const (hTm n))
    (fun n x hp hq hx ↦ logRatio_le_dev (L n) hp hq (not_lt.1 hx)) ?_ hdef ?_ hD
  · intro ε hε
    obtain ⟨N, hN⟩ := hW1 (ε / 2) (by linarith)
    refine ⟨max N NW, fun n hn ↦ ?_⟩
    have hfin : ∫⁻ x, truncTail p₀ (pn n) (L n) x ∂(law μ p₀) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hW2 n (le_of_max_le_right hn))
    have hz := law_zero_le_of_truncTail hM.density (hpn n).measurable hfin
    have hNn := hN n (le_of_max_le_left hn)
    calc (n : ℝ≥0∞) * law μ p₀ ({x | L n < extTail p₀ (pn n) x} ∪ {x | pn n x = 0})
        ≤ n * (law μ p₀ {x | L n < extTail p₀ (pn n) x} +
            law μ p₀ {x | L n < extTail p₀ (pn n) x}) := by
          gcongr
          exact (measure_union_le _ _).trans (add_le_add le_rfl hz)
      _ = n * law μ p₀ {x | L n < extTail p₀ (pn n) x} +
            n * law μ p₀ {x | L n < extTail p₀ (pn n) x} := mul_add _ _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hNn hNn
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  -- the dominating sample mean is `O*_P(aₙ²)`
  set Nb := max (max Na Nh) (max Ns (max NW 1)) with hNb
  have hfacts : ∀ n ≥ Nb, 0 < a n ∧
      hellingerFunSq μ p₀ (pn n) ≤ ENNReal.ofReal ((D * a n) ^ 2) ∧
      1 ≤ n * (c * a n) ^ 2 ∧
      ∫⁻ x, truncTail p₀ (pn n) (L n) x ∂(law μ p₀) ≤ ENNReal.ofReal (M * a n ^ 2) := by
    intro n hn
    have hn' := hn
    simp only [hNb, ge_iff_le, max_le_iff] at hn'
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hn'
    have han := hNa n h1
    refine ⟨han, hellingerFunSq_le_of_hdist_le (mul_nonneg hD0 han.le) (hNh n h2), ?_,
      hW2 n h4⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h5
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hsq := hNs n h3
    have := pow_le_pow_left₀ (inv_nonneg.2 hsn.le) hsq 2
    rw [inv_pow, Real.sq_sqrt hn0.le] at this
    rwa [inv_le_iff_one_le_mul₀ hn0, mul_comm] at this
  have hb : ∀ n, 0 ≤ a n ^ 2 := fun n ↦ sq_nonneg _
  have hbpos : ∃ N, ∀ n ≥ N, 0 < a n ^ 2 := ⟨Nb, fun n hn ↦ pow_pos (hfacts n hn).1 2⟩
  -- (1) Chebyshev for `w`
  have h₁ := outerBigO_sampleMean hM.measurable_obs hM.indep hM.law_obs
    (f := fun n ↦ sqrtRatioDev p₀ (pn n)) hwm
    (fun n ↦ (sqrtRatioDev_moments hM.density (hpn n)).2.1) hb (C := D ^ 2 * c ^ 2)
    (by positivity) ⟨Nb, fun n hn ↦ by
      obtain ⟨han, hH, h1n, -⟩ := hfacts n hn
      obtain ⟨L2, -, -⟩ := sqrtRatioDev_moments hM.density (hpn n)
      have hint : ∫ x, sqrtRatioDev p₀ (pn n) x ^ 2 ∂(law μ p₀) ≤ (D * a n) ^ 2 := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _)
          ((hwm n).pow_const 2).aestronglyMeasurable]
        exact (ENNReal.toReal_mono (hellingerFunSq_ne_top μ hM.density (hpn n)) L2).trans
          (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hH)
      calc _ ≤ (D * a n) ^ 2 := hint
        _ ≤ (D * a n) ^ 2 * (n * (c * a n) ^ 2) := le_mul_of_one_le_right (sq_nonneg _) h1n
        _ = D ^ 2 * c ^ 2 * n * (a n ^ 2) ^ 2 := by ring⟩
  -- (2) the mean of `w`
  have h₂ : OuterBigO Pr (fun n _ ↦ ENNReal.ofReal (∫ x, sqrtRatioDev p₀ (pn n) x ∂(law μ p₀)))
      fun n ↦ a n ^ 2 := by
    refine OuterBigO.of_le hb (c := D ^ 2 / 2) (by positivity) ⟨Nb, fun n hn _ ↦ ?_⟩
    obtain ⟨-, hH, -, -⟩ := hfacts n hn
    obtain ⟨-, -, hmean⟩ := sqrtRatioDev_moments hM.density (hpn n)
    refine ENNReal.ofReal_le_ofReal (hmean.trans ?_)
    have := ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hH
    nlinarith
  -- (3) Markov for `w²`
  have h₃ := outerBigO_sampleMean_of_nonneg hM.measurable_obs hM.law_obs
    (f := fun n x ↦ sqrtRatioDev p₀ (pn n) x ^ 2) (fun n ↦ (hwm n).pow_const 2)
    (fun n x ↦ sq_nonneg _) hbpos (C := D ^ 2) ⟨Nb, fun n hn ↦ by
      obtain ⟨-, hH, -, -⟩ := hfacts n hn
      exact (sqrtRatioDev_moments hM.density (hpn n)).1.trans (hH.trans_eq (by ring_nf))⟩
  -- (4) Markov for the truncated tail
  have h₄ := outerBigO_sampleMean_of_nonneg hM.measurable_obs hM.law_obs
    (f := fun n ↦ truncLogTail p₀ (pn n) (L n)) hτm
    (fun n x ↦ truncLogTail_nonneg (L n) x) hbpos (C := M) ⟨Nb, fun n hn ↦ by
      obtain ⟨-, -, -, hT⟩ := hfacts n hn
      exact (lintegral_mono fun x ↦ ofReal_truncLogTail_le (L n) x).trans hT⟩
  refine ((((h₁.const_mul 2).add (h₂.const_mul 2) hb).add (h₃.const_mul 4) hb).add h₄
    hb).mono ⟨0, fun n _ ω ↦ ?_⟩
  simp only [Pi.add_apply, ENNReal.coe_ofNat]
  rw [sampleMean_dev]
  set A := sampleMean X n (sqrtRatioDev p₀ (pn n)) ω
  set P := ∫ x, sqrtRatioDev p₀ (pn n) x ∂(law μ p₀)
  set Q := sampleMean X n (fun x ↦ sqrtRatioDev p₀ (pn n) x ^ 2) ω
  set T := sampleMean X n (truncLogTail p₀ (pn n) (L n)) ω
  calc ENNReal.ofReal (2 * A + 4 * Q + T)
      ≤ ENNReal.ofReal (2 * |A - P| + 2 * P + 4 * Q + T) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (A - P)])
    _ ≤ ENNReal.ofReal (2 * |A - P|) + ENNReal.ofReal (2 * P) + ENNReal.ofReal (4 * Q) +
          ENNReal.ofReal T :=
        ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
          (add_le_add ENNReal.ofReal_add_le le_rfl)) le_rfl)
    _ = 2 * ENNReal.ofReal |A - P| + 2 * ENNReal.ofReal P + 4 * ENNReal.ofReal Q +
          ENNReal.ofReal T := by
        simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num), ENNReal.ofReal_ofNat]

/-- **(First moment ⇒ (W)).** A first-moment log tail `≤ M aₙ²` and `P₀(pₙ = 0) = 0`
(eventually) give (W) with `Lₙ = ⊤`. -/
theorem weakLawTruncation_of_firstLogTail (hp₀ : IsProbDensity μ p₀) {pn : ℕ → 𝒳 → ℝ≥0}
    (hpn : ∀ n, Measurable (pn n)) {M : ℝ}
    (hfirst : ∃ N, ∀ n ≥ N, firstLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (M * a n ^ 2))
    (hac : ∃ N, ∀ n ≥ N, law μ p₀ {x | pn n x = 0} = 0) :
    WeakLawTruncation μ p₀ pn a := by
  obtain ⟨N₁, hN₁⟩ := hfirst
  obtain ⟨N₂, hN₂⟩ := hac
  refine ⟨fun _ ↦ ⊤, M, fun ε _ ↦ ⟨0, fun n _ ↦ ?_⟩, max N₁ N₂, fun n hn ↦ ?_⟩
  · simp
  have hp₀r := measurable_coe_nnreal_real.comp hp₀.measurable
  have hqr := measurable_coe_nnreal_real.comp (hpn n)
  have hnull : ∀ᵐ x ∂(law μ p₀), pn n x ≠ 0 := by
    have := hN₂ n (le_of_max_le_right hn)
    rw [measure_eq_zero_iff_ae_notMem] at this
    filter_upwards [this] with x hx using hx
  have hgm : Measurable fun x ↦ ENNReal.ofReal
      (if 4 * (pn n x : ℝ) < p₀ x then logRatio p₀ (pn n) x else 0) :=
    (Measurable.ite (measurableSet_lt (measurable_const.mul hqr) hp₀r)
      (measurable_logRatio hp₀.measurable (hpn n)) measurable_const).ennreal_ofReal
  calc ∫⁻ x, truncTail p₀ (pn n) ⊤ x ∂(law μ p₀)
      = ∫⁻ x, ENNReal.ofReal
          (if 4 * (pn n x : ℝ) < p₀ x then logRatio p₀ (pn n) x else 0) ∂(law μ p₀) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hnull] with x hx
        simp only [truncTail, le_top, ↓reduceIte, extTail, logTailAt]
        rw [ite_eq_right fun h ↦ hx h.2]
        split_ifs <;> simp
    _ = firstLogTail μ p₀ (pn n) := by
        rw [lintegral_law hp₀.measurable hgm, firstLogTail]
        refine lintegral_congr fun x ↦ ?_
        split_ifs
        · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p₀ x).coe_nonneg]
        · simp
    _ ≤ ENNReal.ofReal (M * a n ^ 2) := hN₁ n (le_of_max_le_left hn)

/-- **(Squared tail ⇒ (W)).** `h(p₀, pₙ) ≤ D aₙ`, a squared log tail `≤ m aₙ²` (`m ≥ 0`) and
eventual `P₀(pₙ = 0) = 0` give (W) with `Lₙ = ⊤` and `M = m + D²` (via
`firstLogTail_le_of_sqLogTail`). -/
theorem weakLawTruncation_of_sqLogTail (hp₀ : IsProbDensity μ p₀) {pn : ℕ → 𝒳 → ℝ≥0}
    (hpn : ∀ n, Measurable (pn n)) {D m : ℝ} (hD0 : 0 ≤ D) (hm : 0 ≤ m)
    (ha : ∃ N, ∀ n ≥ N, 0 ≤ a n)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * a n))
    (htail : ∃ N, ∀ n ≥ N, sqLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (m * a n ^ 2))
    (hac : ∃ N, ∀ n ≥ N, law μ p₀ {x | pn n x = 0} = 0) :
    WeakLawTruncation μ p₀ pn a := by
  obtain ⟨N₁, hN₁⟩ := ha
  obtain ⟨N₂, hN₂⟩ := happrox
  obtain ⟨N₃, hN₃⟩ := htail
  refine weakLawTruncation_of_firstLogTail hp₀ hpn (M := m + D ^ 2)
    ⟨max (max N₁ N₂) N₃, fun n hn ↦ ?_⟩ hac
  have hn' := hn
  simp only [ge_iff_le, max_le_iff] at hn'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn'
  have hH := hellingerFunSq_le_of_hdist_le (mul_nonneg hD0 (hN₁ n h1)) (hN₂ n h2)
  calc firstLogTail μ p₀ (pn n) ≤ sqLogTail μ p₀ (pn n) + hellingerFunSq μ p₀ (pn n) :=
        firstLogTail_le_of_sqLogTail hp₀.measurable (hpn n)
    _ ≤ ENNReal.ofReal (m * a n ^ 2) + ENNReal.ofReal ((D * a n) ^ 2) :=
        add_le_add (hN₃ n h3) hH
    _ = ENNReal.ofReal ((m + D ^ 2) * a n ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]; ring_nf

/-- **First-moment rate theorem**: as `outerBigO_hdist_of_weakLawTruncation`, with (W) replaced by a
first-moment log tail `≤ M aₙ²` and eventual absolute continuity `P₀(pₙ = 0) = 0`. -/
theorem outerBigO_hdist_of_firstLogTail (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    (ha : ∃ N, ∀ n ≥ N, 0 < a n) {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n))
    {c D M : ℝ} (hD0 : 0 ≤ D) (hsqrt : ∃ N : ℕ, ∀ n ≥ N, (Real.sqrt n)⁻¹ ≤ c * a n)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * a n))
    (hfirst : ∃ N, ∀ n ≥ N, firstLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (M * a n ^ 2))
    (hac : ∃ N, ∀ n ≥ N, law μ p₀ {x | pn n x = 0} = 0)
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ a n ^ 2)
    (hD : AnnularTailCondition μ p₀ S a) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) a :=
  outerBigO_hdist_of_weakLawTruncation hM hS hphat ha hpn hD0 hsqrt happrox
    (weakLawTruncation_of_firstLogTail hM.density (fun n ↦ (hpn n).measurable) hfirst hac)
    hdef hD

/-! ### Sieve maximum likelihood at `aₙ = max(δₙ, n^{-1/2})` -/

/-- The sieve-MLE rate theorem in weak-law form: `h(p₀, pₙ) ≤ D δₙ`, (W) at
`aₙ = max(δₙ, n^{-1/2})`, a likelihood deficit `O*_P(δₙ²)` and (D) give
`h(p₀, p̂ₙ) = O*_P(aₙ)`. -/
theorem outerBigO_hdist_sieveMLE_of_weakLawTruncation (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {D : ℝ} (hD0 : 0 ≤ D)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n))
    (hW : WeakLawTruncation μ p₀ pn (mleRate δ))
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ δ n ^ 2)
    (hD : AnnularTailCondition μ p₀ S (mleRate δ)) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) (mleRate δ) := by
  have hδa : ∀ n, δ n ≤ mleRate δ n := fun n ↦ le_max_left _ _
  refine outerBigO_hdist_of_weakLawTruncation hM hS hphat ⟨1, fun _ hn ↦ rate_pos_of_le hn⟩ hpn
    (c := 1) hD0 ⟨0, fun n _ ↦ by rw [one_mul]; exact le_max_right _ _⟩ ?_ hW
    (hdef.rate_mono ⟨0, fun n _ ↦ pow_le_pow_left₀ (hδ n) (hδa n) 2⟩) hD
  obtain ⟨N, hN⟩ := happrox
  exact ⟨N, fun n hn ↦ (hN n hn).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hδa n) hD0))⟩

/-- The weak-law sieve-MLE theorem under the power envelope (H). -/
theorem outerBigO_hdist_sieveMLE_of_weakLawTruncation_of_powerEnvelope (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {D : ℝ} (hD0 : 0 ≤ D)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n))
    (hW : WeakLawTruncation μ p₀ pn (mleRate δ))
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ δ n ^ 2)
    (hH : PowerEnvelopeCondition μ p₀ S (mleRate δ)) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) (mleRate δ) :=
  outerBigO_hdist_sieveMLE_of_weakLawTruncation hM hS hphat hpn hδ hD0 happrox hW hdef
    (annularTail_of_powerEnvelope ⟨1, fun _ hn ↦ rate_pos_of_le hn⟩ hH)

/-- The weak-law sieve-MLE theorem under the whole-sieve bound (G). -/
theorem outerBigO_hdist_sieveMLE_of_weakLawTruncation_of_wholeSieve (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {D : ℝ} (hD0 : 0 ≤ D)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n))
    (hW : WeakLawTruncation μ p₀ pn (mleRate δ))
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ δ n ^ 2)
    (hG : WholeSieveCondition μ S (mleRate δ)) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) (mleRate δ) :=
  outerBigO_hdist_sieveMLE_of_weakLawTruncation_of_powerEnvelope hM hS hphat hpn hδ hD0 happrox hW hdef
    (powerEnvelope_of_wholeSieve ⟨1, fun _ hn ↦ rate_pos_of_le hn⟩ hG)

/-- The sieve-MLE theorem with a first-moment log tail `≤ M δₙ²` (`M ≥ 0`) and eventual
absolute continuity in place of the squared log tail. -/
theorem outerBigO_hdist_sieveMLE_of_firstLogTail (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {D M : ℝ} (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n))
    (hfirst : ∃ N, ∀ n ≥ N, firstLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (M * δ n ^ 2))
    (hac : ∃ N, ∀ n ≥ N, law μ p₀ {x | pn n x = 0} = 0)
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ δ n ^ 2)
    (hD : AnnularTailCondition μ p₀ S (mleRate δ)) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) (mleRate δ) := by
  refine outerBigO_hdist_sieveMLE_of_weakLawTruncation hM hS hphat hpn hδ hD0 happrox
    (weakLawTruncation_of_firstLogTail hM.density (fun n ↦ (hpn n).measurable) (M := M) ?_ hac)
    hdef hD
  obtain ⟨N, hN⟩ := hfirst
  exact ⟨N, fun n hn ↦ (hN n hn).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hδ n) (le_max_left _ _) 2) hM0))⟩

end WeakLaw

end EmpiricalProcess.MaximumLikelihood
