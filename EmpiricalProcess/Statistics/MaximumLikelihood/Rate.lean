/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MaximumLikelihood.Peeling

/-!
# Maximum likelihood: rates of convergence in the Hellinger distance

van der Vaart and Wellner (2023), §3.4.4 "Maximum Likelihood" (pp. 440–443), Theorem 3.4.12
(p. 443), in a general form, with the maximal inequality (Theorem 2.14.18′, p. 339) supplied by
the package (`outerLIntegral_sample_empProcSup_le`, constant `80`) rather than assumed.

## Main results (from most to least general)

* `outerBigO_hdist_of_comparator`: **abstract rate theorem.** For i.i.d. data with density
  `p₀`, models `Sₙ` of probability densities, an arbitrary estimator `p̂ₙ ∈ Sₙ`, an arbitrary
  positive rate `aₙ`, and a comparator `Zₙ = O*_P(aₙ²)` with `ℙₙ m_{p̂ₙ} ≥ −Zₙ` a.s. off events
  `Gₙ` with `Pr*(Gₙ) → 0`, the annular entropy-tail condition (D) gives
  `h(p₀, p̂ₙ) = O*_P(aₙ)`. Its finite-`n` form is `measure_hdist_gt_le`.
* `outerBigO_hdist_mle`: the likelihood comparator. If `p̂ₙ` nearly maximizes the likelihood
  relative to *any* measurable `pₙ ≥ 0` (the deficit `(ℙₙ log pₙ − ℙₙ log p̂ₙ)⁺ = O*_P(aₙ²)`),
  `n P₀(pₙ = 0) → 0` and `(ℙₙ log(p₀/pₙ))⁺ = O*_P(aₙ²)`, then (D) gives the rate `aₙ`.
* `outerBigO_hdist_mle_of_moments`: the same with the last condition replaced by
  `h(p₀, pₙ) ≤ D aₙ`, the squared log tail `P₀[log²(p₀/pₙ); p₀ > 4pₙ] ≤ m aₙ²` and
  `n^{-1/2} ≲ aₙ` (via `logRatio_moments_le` and Chebyshev).
* `outerBigO_hdist_sieveMLE_annular`: the sieve-MLE rate theorem with a comparison density `pₙ`,
  `h(p₀, pₙ) ≲ δₙ`, a squared log-tail bound `≲ δₙ²` and the annular condition (D) at
  `aₙ = max(δₙ, n^{-1/2})`; with `annularTail_of_powerEnvelope` and
  `powerEnvelope_of_wholeSieve`, its power-envelope (H) and whole-sieve (G) forms.
* `outerBigO_hdist_vdvw` / `boundedOuterProb_hdist_vdvw_of_isMLE`: **van der Vaart and
  Wellner (2023),
  Theorem 3.4.12** (p. 443): `p₀/pₙ ≤ K`, `h(pₙ, p₀) ≲ δₙ` and (3.4.11)
  `J̃_[](δₙ, Pₙ, h) ≲ √n δₙ²` give `h(p̂ₙ, p₀) = O*_P(δₙ)`.

## Generalizations relative to the book's Theorem 3.4.12

* The criterion is centred at `p₀`, so the Bernstein and entropy bounds need no ratio
  condition; `p₀/pₙ ≤ K` enters only through the comparator and is replaced by the much weaker
  squared log-tail bound (and, more generally, by `(ℙₙ log(p₀/pₙ))⁺ = O*_P(aₙ²)`).
* `pₙ` need not lie in the sieve, need not be a density in `outerBigO_hdist_mle`, and `P₀ ≪ Pₙ`
  is weakened to `n P₀(pₙ = 0) → 0`.
* The estimator only nearly maximizes the likelihood (deficit `O*_P(aₙ²)`), may be
  nonmeasurable, and the entropy condition is the annular condition (D), implied by (H) and by
  the book's whole-sieve condition (G) = (3.4.11).
* Non-asymptotic: `measure_hdist_gt_le` gives an explicit tail bound for every `n`.

## Why the annular condition

A bound on the localized integral `J̃_[](δₙ, Sₙ ∩ {h(p₀, ·) ≤ δₙ}, h) ≲ √n δₙ²` at the single
radius `δₙ` does not control the localized integrals at the larger radii `2^{j/2} δₙ`, because
the class changes with the radius (concavity of `t ↦ J̃_[](t, F, h)` holds only for a fixed
`F`). The book avoids this by asking `δ ↦ φₙ(δ)/δ^α` to be decreasing (Theorem 3.4.1); here the
needed control over all radii is exactly condition (D), and (H) is a power-envelope analogue of
the book's condition that `φₙ(δ)/δ^α` be decreasing. Constants (`5120`, `16`, `7`, the
cutoff `4`) are the library's
own.

## Conventions

`sqLogTail μ p₀ q = ∫ p₀ log²(p₀/q) 1{p₀ > 4q} dμ` uses Lean's `log(p₀/0) = 0`; it equals the
measure-level squared log tail at cutoff `4` when `P₀ ≪ Q`, and absolute continuity (or
`n P₀(q = 0) → 0`) is a separate hypothesis.
-/

namespace EmpiricalProcess.MaximumLikelihood

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The i.i.d. density model: `X₀, X₁, …` independent with common law `p₀ · μ` on a probability
space. -/
structure IIDDensityModel (μ : Measure 𝒳) {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    (X : ℕ → Ω → 𝒳) (p₀ : 𝒳 → ℝ≥0) : Prop where
  probability : IsProbabilityMeasure Pr
  density : IsProbDensity μ p₀
  measurable_obs : ∀ i, Measurable (X i)
  indep : iIndepFun X Pr
  law_obs : ∀ i, Pr.map (X i) = law μ p₀

section Abstract

variable {μ : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ℕ → Ω → 𝒳}
  {p₀ : 𝒳 → ℝ≥0} {S : ℕ → Set (𝒳 → ℝ≥0)} {phat : ℕ → Ω → 𝒳 → ℝ≥0} {a : ℕ → ℝ}

/-- **Abstract rate theorem** (see the module docstring): under the annular entropy-tail
condition (D) at the rates `aₙ`, a comparator `Zₙ = O*_P(aₙ²)` in the basic inequality
`ℙₙ m_{p̂ₙ} ≥ −Zₙ` (off events of vanishing outer probability) gives `h(p₀, p̂ₙ) = O*_P(aₙ)`.
It contains Theorem 3.4.12 of van der Vaart and Wellner (2023) (`outerBigO_hdist_vdvw`). -/
theorem outerBigO_hdist_of_comparator (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    (ha : ∃ N, ∀ n ≥ N, 0 < a n) (Z : ℕ → Ω → ℝ≥0∞) (G : ℕ → Set Ω)
    (hlow : ∃ N, ∀ n ≥ N, ∀ᵐ ω ∂Pr, ω ∉ G n → Z n ω ≠ ⊤ →
      -(Z n ω).toReal ≤ sampleMean X n (mixLog p₀ (phat n ω)) ω)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, Pr (G n) ≤ ENNReal.ofReal ε)
    (hZ : OuterBigO Pr Z fun n ↦ a n ^ 2) (hD : AnnularTailCondition μ p₀ S a) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) a := by
  have := hM.probability
  obtain ⟨Na, hNa⟩ := ha
  obtain ⟨Nl, hNl⟩ := hlow
  intro ε hε
  obtain ⟨KZ, hKZ, N₁, hN₁⟩ := hZ (ε / 3) (by linarith)
  obtain ⟨N₃, hN₃⟩ := hG (ε / 3) (by linarith)
  set c : ℝ := 5120 with hc
  have hc0 : 0 ≤ c := by norm_num [hc]
  set η : ℝ := min 1 (ε / (6 * (c + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  obtain ⟨k₁, N₂, hT⟩ := hD.eventually_le hη0
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (32 * KZ) (by norm_num : (1 : ℝ) < 2)
  set k := max k₁ k₂ with hk
  refine ⟨Real.sqrt 2 ^ k, by positivity, max (max (max Na Nl) (max N₁ N₂)) (max N₃ 1),
    fun n hn ↦ ?_⟩
  have hn' := hn
  simp only [ge_iff_le, max_le_iff] at hn'
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hn'
  have hbound := measure_hdist_gt_le hM.density (hS n) hM.measurable_obs hM.indep hM.law_obs
    h6 (hNa n h1) (phat n) (hphat n) (Z n) (G n) (hNl n h2) k
  have hB : {ω | ENNReal.ofReal (32⁻¹ * 2 ^ k * a n ^ 2) < Z n ω} ⊆
      {ω | ENNReal.ofReal (KZ * a n ^ 2) < Z n ω} := by
    intro ω hω
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hω
    have : KZ ≤ 32⁻¹ * 2 ^ k := by
      have h2 : (2 : ℝ) ^ k₂ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hTn := hT k (le_max_left _ _) n h4
  have hshell : 2560 * ENNReal.ofReal (Real.sqrt 2) * shellTail μ p₀ S a n k +
      1280 * shellTail μ p₀ S a n k ^ 2 ≤
      ENNReal.ofReal (ε / 3) := by
    have hsqrt : ENNReal.ofReal (Real.sqrt 2) ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    have hcoef : 2560 * ENNReal.ofReal (Real.sqrt 2) ≤ 5120 :=
      (mul_le_mul_right hsqrt 2560).trans_eq (by norm_num)
    calc 2560 * ENNReal.ofReal (Real.sqrt 2) * shellTail μ p₀ S a n k +
      1280 * shellTail μ p₀ S a n k ^ 2
        ≤ (5120 : ℝ≥0∞) * (shellTail μ p₀ S a n k + shellTail μ p₀ S a n k ^ 2) := by
          rw [mul_add]
          gcongr
          norm_num
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal η + ENNReal.ofReal η ^ 2) := by
          rw [hc, ENNReal.ofReal_ofNat]
          gcongr
      _ = ENNReal.ofReal (c * (η + η ^ 2)) := by
          rw [← ENNReal.ofReal_pow hη0.le, ← ENNReal.ofReal_add hη0.le (by positivity),
            ← ENNReal.ofReal_mul hc0]
      _ ≤ ENNReal.ofReal (ε / 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hηε : η ≤ ε / (6 * (c + 1)) := min_le_right _ _
          have h1 : η + η ^ 2 ≤ 2 * η := by nlinarith
          have h3 : c * (ε / (6 * (c + 1))) ≤ ε / 6 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          have : c * η ≤ c * (ε / (6 * (c + 1))) := mul_le_mul_of_nonneg_left hηε hc0
          nlinarith
  calc Pr {ω | ENNReal.ofReal (Real.sqrt 2 ^ k * a n) < hdist μ p₀ (phat n ω)}
      ≤ Pr {ω | ENNReal.ofReal (32⁻¹ * 2 ^ k * a n ^ 2) < Z n ω} + Pr (G n) +
          (2560 * ENNReal.ofReal (Real.sqrt 2) * shellTail μ p₀ S a n k +
            1280 * shellTail μ p₀ S a n k ^ 2) := hbound
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
        add_le_add (add_le_add ((measure_mono hB).trans (hN₁ n h3)) (hN₃ n h5)) hshell
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-- `outerBigO_hdist_of_comparator` in the package's encoding: `h(p₀, p̂ₙ)/aₙ = O*_P(1)`. -/
theorem boundedOuterProb_hdist_of_comparator (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    (ha : ∃ N, ∀ n ≥ N, 0 < a n) (Z : ℕ → Ω → ℝ≥0∞) (G : ℕ → Set Ω)
    (hlow : ∃ N, ∀ n ≥ N, ∀ᵐ ω ∂Pr, ω ∉ G n → Z n ω ≠ ⊤ →
      -(Z n ω).toReal ≤ sampleMean X n (mixLog p₀ (phat n ω)) ω)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, Pr (G n) ≤ ENNReal.ofReal ε)
    (hZ : OuterBigO Pr Z fun n ↦ a n ^ 2) (hD : AnnularTailCondition μ p₀ S a) :
    MEstimators.BoundedOuterProb (fun _ : ℕ ↦ Pr)
      fun n ω ↦ (hdist μ p₀ (phat n ω)).toReal / a n :=
  (outerBigO_hdist_of_comparator hM hS hphat ha Z G hlow hG hZ hD).boundedOuterProb
    (fun n ω ↦ hdist_ne_top μ hM.density (hS n _ (hphat n ω))) ha

end Abstract

/-! ### The likelihood comparator -/

/-- The likelihood comparator `Zₙ = ½ (Eₙ + (ℙₙ log(p₀/pₙ))⁺)`, `Eₙ` the likelihood deficit of
`p̂ₙ` relative to `pₙ`. -/
noncomputable def likelihoodComparator {Ω : Type*} (X : ℕ → Ω → 𝒳) (p₀ : 𝒳 → ℝ≥0)
    (pn : ℕ → 𝒳 → ℝ≥0) (phat : ℕ → Ω → 𝒳 → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  2⁻¹ * (logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω) +
    ENNReal.ofReal (sampleMean X n (logRatio p₀ (pn n)) ω))

/-- The event that some of the first `n` observations falls in `{pₙ = 0}`. -/
def zeroEvent {Ω : Type*} (X : ℕ → Ω → 𝒳) (pn : ℕ → 𝒳 → ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | ∃ i : Fin n, pn n (X i ω) = 0}

/-- Midpoint concavity of `log`: `½ (log b − log a) ≤ log((a + b)/(2a))` for `a, b > 0`. -/
theorem half_log_sub_le_log_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log b - Real.log a) / 2 ≤ Real.log ((a + b) / (2 * a)) := by
  have hab : Real.log (a * b) ≤ Real.log (((a + b) / 2) ^ 2) :=
    Real.log_le_log (mul_pos ha hb) (by nlinarith [sq_nonneg (a - b)])
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at hab
  rw [show (a + b) / (2 * a) = ((a + b) / 2) / a by field_simp,
    Real.log_div (by positivity) ha.ne']
  push_cast at hab
  linarith

omit [MeasurableSpace 𝒳] in
/-- The basic inequality `ℙₙ m_{p̂} ≥ −Zₙ` at a sample where `p₀` and `pₙ` are positive. -/
theorem neg_toReal_likelihoodComparator_le {Ω : Type*} {X : ℕ → Ω → 𝒳} {p₀ : 𝒳 → ℝ≥0}
    {pn : ℕ → 𝒳 → ℝ≥0} {phat : ℕ → Ω → 𝒳 → ℝ≥0} {n : ℕ} {ω : Ω}
    (hω : ∀ i : Fin n, 0 < p₀ (X i ω) ∧ 0 < pn n (X i ω))
    (hZ : likelihoodComparator X p₀ pn phat n ω ≠ ⊤) :
    -(likelihoodComparator X p₀ pn phat n ω).toReal ≤
      sampleMean X n (mixLog p₀ (phat n ω)) ω := by
  set q := phat n ω with hq
  set x : Fin n → 𝒳 := fun i ↦ X i ω with hx
  set L := sampleMean X n (logRatio p₀ (pn n)) ω with hL
  have hLpn : likelihood x (pn n) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ (hω i).2.ne'
  have hLq : likelihood x q ≠ 0 := by
    intro h0
    apply hZ
    simp only [likelihoodComparator, logLikDeficit, ← hq, ← hx, hLpn, h0, ↓reduceIte, top_add]
    exact ENNReal.mul_top (by norm_num)
  have hqpos : ∀ i : Fin n, 0 < q (X i ω) := fun i ↦
    pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 hLq i (Finset.mem_univ _))
  set d := (Real.log (likelihood x (pn n) : ℝ) - Real.log (likelihood x q : ℝ)) / n with hd
  have hdef : logLikDeficit x (pn n) q = ENNReal.ofReal d := by
    simp only [logLikDeficit, hLpn, hLq, ↓reduceIte, hd]
  have hZr : (likelihoodComparator X p₀ pn phat n ω).toReal = 2⁻¹ * (max d 0 + max L 0) := by
    simp only [likelihoodComparator, ← hq, ← hx, ← hL, hdef]
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ENNReal.toReal_inv]
    norm_num
  set A : Fin n → ℝ := fun i ↦ Real.log (p₀ (X i ω)) with hA
  set B : Fin n → ℝ := fun i ↦ Real.log (pn n (X i ω)) with hB
  set C : Fin n → ℝ := fun i ↦ Real.log (q (X i ω)) with hC
  have hlogpn : Real.log (likelihood x (pn n) : ℝ) = ∑ i, B i := by
    simp only [likelihood, NNReal.coe_prod, hx, hB]
    exact Real.log_prod fun i _ ↦ by exact_mod_cast (hω i).2.ne'
  have hlogq : Real.log (likelihood x q : ℝ) = ∑ i, C i := by
    simp only [likelihood, NNReal.coe_prod, hx, hC]
    exact Real.log_prod fun i _ ↦ by exact_mod_cast (hqpos i).ne'
  have hℓ : L = (n : ℝ)⁻¹ * ((∑ i, A i) - ∑ i, B i) := by
    simp only [hL, sampleMean, logRatio, hA, hB]
    rw [← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_div (by exact_mod_cast (hω i).1.ne') (by exact_mod_cast (hω i).2.ne')
  have hm : (n : ℝ)⁻¹ * (((∑ i, C i) - ∑ i, A i) / 2) ≤ sampleMean X n (mixLog p₀ q) ω := by
    simp only [sampleMean]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hp : (0 : ℝ) < p₀ (X i ω) := by exact_mod_cast (hω i).1
    have hqi : (0 : ℝ) < q (X i ω) := by exact_mod_cast hqpos i
    rw [mixLog_of_pos (hω i).1]
    exact half_log_sub_le_log_mix hp hqi
  have hd' : d = (n : ℝ)⁻¹ * ((∑ i, B i) - ∑ i, C i) := by
    rw [hd, hlogpn, hlogq, div_eq_inv_mul]
  have key : (n : ℝ)⁻¹ * (((∑ i, C i) - ∑ i, A i) / 2) = (-d - L) / 2 := by
    rw [hd', hℓ]; ring
  rw [hZr]
  have h1 := le_max_left d 0
  have h2 := le_max_left L 0
  linarith

section Likelihood

variable {μ : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ℕ → Ω → 𝒳}
  {p₀ : 𝒳 → ℝ≥0} {S : ℕ → Set (𝒳 → ℝ≥0)} {phat : ℕ → Ω → 𝒳 → ℝ≥0} {a : ℕ → ℝ}

/-- Almost surely, off `zeroEvent`, the likelihood comparator satisfies the basic inequality. -/
theorem ae_lower_likelihoodComparator (hM : IIDDensityModel μ Pr X p₀) (pn : ℕ → 𝒳 → ℝ≥0)
    (phat : ℕ → Ω → 𝒳 → ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂Pr, ω ∉ zeroEvent X pn n → likelihoodComparator X p₀ pn phat n ω ≠ ⊤ →
      -(likelihoodComparator X p₀ pn phat n ω).toReal ≤
        sampleMean X n (mixLog p₀ (phat n ω)) ω := by
  have hpos : ∀ᵐ ω ∂Pr, ∀ i : Fin n, 0 < p₀ (X i ω) := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ y ∂(Pr.map (X i)), 0 < p₀ y := by
      rw [hM.law_obs i]; exact ae_law_pos hM.density.measurable
    exact ae_of_ae_map (hM.measurable_obs i).aemeasurable h1
  filter_upwards [hpos] with ω hω hG hZ
  refine neg_toReal_likelihoodComparator_le (fun i ↦ ⟨hω i, ?_⟩) hZ
  exact pos_iff_ne_zero.2 fun h0 ↦ hG ⟨i, h0⟩

theorem measure_zeroEvent_le (hM : IIDDensityModel μ Pr X p₀) {pn : ℕ → 𝒳 → ℝ≥0}
    (hpn : ∀ n, Measurable (pn n)) (n : ℕ) :
    Pr (zeroEvent X pn n) ≤ n * law μ p₀ {x | pn n x = 0} := by
  have hs : MeasurableSet {x | pn n x = 0} := measurableSet_eq_fun (hpn n) measurable_const
  calc Pr (zeroEvent X pn n) = Pr (⋃ i : Fin n, X i ⁻¹' {x | pn n x = 0}) := by
        congr 1; ext ω; simp [zeroEvent]
    _ ≤ ∑ i : Fin n, Pr (X i ⁻¹' {x | pn n x = 0}) := measure_iUnion_fintype_le _ _
    _ = ∑ _i : Fin n, law μ p₀ {x | pn n x = 0} := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hM.law_obs i, Measure.map_apply (hM.measurable_obs i) hs]
    _ = n * law μ p₀ {x | pn n x = 0} := by simp

/-- **Rate of near-maximum likelihood estimators** relative to an arbitrary measurable
comparison function `pₙ ≥ 0`: if the likelihood deficit of `p̂ₙ` relative to `pₙ` and
`(ℙₙ log(p₀/pₙ))⁺` are `O*_P(aₙ²)`, `n P₀(pₙ = 0) → 0`, and (D) holds at the rates `aₙ`, then
`h(p₀, p̂ₙ) = O*_P(aₙ)`. -/
theorem outerBigO_hdist_mle (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    (ha : ∃ N, ∀ n ≥ N, 0 < a n) {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, Measurable (pn n))
    (hzero : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (n : ℝ≥0∞) * law μ p₀ {x | pn n x = 0} ≤ ENNReal.ofReal ε)
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ a n ^ 2)
    (hL : OuterBigO Pr (fun n ω ↦ ENNReal.ofReal (sampleMean X n (logRatio p₀ (pn n)) ω))
      fun n ↦ a n ^ 2)
    (hD : AnnularTailCondition μ p₀ S a) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) a := by
  refine outerBigO_hdist_of_comparator hM hS hphat ha (likelihoodComparator X p₀ pn phat)
    (zeroEvent X pn) ⟨0, fun n _ ↦ ae_lower_likelihoodComparator hM pn phat n⟩ ?_ ?_ hD
  · intro ε hε
    obtain ⟨N, hN⟩ := hzero ε hε
    exact ⟨N, fun n hn ↦ (measure_zeroEvent_le hM hpn n).trans (hN n hn)⟩
  · have h := (hdef.add hL fun n ↦ sq_nonneg _).const_mul 2⁻¹
    refine h.mono ⟨0, fun n _ ω ↦ ?_⟩
    have e : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by simp
    simp only [likelihoodComparator, Pi.add_apply, e, le_refl]

end Likelihood

/-! ### Moment bounds for the log-likelihood ratio -/

/-- The squared log tail `∫ p₀ log²(p₀/q) 1{p₀ > 4q} dμ` at cutoff `4` (library convention: Lean's
`log(p₀/0) = 0`, so the singular set `{p₀ > 0 = q}` contributes `0`). -/
noncomputable def sqLogTail (μ : Measure 𝒳) (p₀ q : 𝒳 → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal
    (if 4 * (q x : ℝ) < p₀ x then (p₀ x : ℝ) * logRatio p₀ q x ^ 2 else 0) ∂μ

/-- `a log(a/b) ≤ 7(√a − √b)² + (a − b) + ½ a log²(a/b) 1{a > 4b}` for `a, b ≥ 0`. -/
theorem mul_log_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log (a / b) ≤ 7 * (Real.sqrt a - Real.sqrt b) ^ 2 + (a - b) +
      (if 4 * b < a then a * Real.log (a / b) ^ 2 else 0) / 2 := by
  rcases ha.eq_or_lt with rfl | hapos
  · have : ¬ (4 * b < 0) := by linarith
    rw [ite_eq_right this]
    simp only [zero_mul, Real.sqrt_zero]
    nlinarith [sq_nonneg (Real.sqrt b), Real.sq_sqrt hb]
  rcases hb.eq_or_lt with rfl | hbpos
  · have h4 : 4 * (0 : ℝ) < a := by linarith
    rw [ite_eq_left h4, div_zero, Real.log_zero, Real.sqrt_zero]
    nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]
  set x := Real.sqrt a with hxdef
  set y := Real.sqrt b with hydef
  have hx : 0 < x := Real.sqrt_pos.2 hapos
  have hy : 0 < y := Real.sqrt_pos.2 hbpos
  have hxa : x ^ 2 = a := Real.sq_sqrt ha
  have hyb : y ^ 2 = b := Real.sq_sqrt hb
  have hiden : 2 * (a - x * y) = (x - y) ^ 2 + (a - b) := by nlinarith
  set ℓ := Real.log (a / b) with hℓ
  by_cases h4 : 4 * b < a
  · rw [ite_eq_left h4]
    have h1 : a * ℓ ≤ a * ℓ ^ 2 / 2 + a / 2 := by
      nlinarith [mul_nonneg hapos.le (sq_nonneg (ℓ - 1))]
    have h2y : 2 * y < x := by nlinarith
    have h3 : x / 2 * (x / 2) ≤ (x - y) * (x - y) :=
      mul_self_le_mul_self (by positivity) (by linarith)
    have h5 : 0 ≤ a - x * y := by nlinarith
    nlinarith [sq_nonneg (x - y)]
  · rw [ite_eq_right h4]
    have hxy : x ≤ 2 * y := by nlinarith
    have hab : a / b = (x / y) ^ 2 := by rw [div_pow, hxa, hyb]
    have hl : ℓ = 2 * Real.log (x / y) := by
      rw [hℓ, hab, Real.log_pow]; push_cast; ring
    have hlr : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have hq : x / y - 1 = (x - y) / y := by field_simp
    have step : a * ℓ ≤ 2 * x ^ 2 * (x - y) / y := by
      rw [hl, ← hxa]
      have : x ^ 2 * (2 * Real.log (x / y)) ≤ x ^ 2 * (2 * ((x - y) / y)) := by
        rw [← hq]; gcongr
      calc x ^ 2 * (2 * Real.log (x / y)) ≤ x ^ 2 * (2 * ((x - y) / y)) := this
        _ = 2 * x ^ 2 * (x - y) / y := by ring
    have step2 : 2 * x ^ 2 * (x - y) / y ≤ 2 * (a - x * y) + 4 * (x - y) ^ 2 := by
      rw [div_le_iff₀ hy, ← hxa]
      nlinarith [mul_nonneg (sq_nonneg (x - y)) (by linarith : 0 ≤ 4 * y - 2 * x)]
    have : (0 : ℝ) / 2 = 0 := by norm_num
    rw [this]
    nlinarith [sq_nonneg (x - y)]

/-- `a log²(a/b) ≤ 16 (√a − √b)² + a log²(a/b) 1{a > 4b}` for `a, b ≥ 0`. -/
theorem mul_log_div_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log (a / b) ^ 2 ≤ 16 * (Real.sqrt a - Real.sqrt b) ^ 2 +
      (if 4 * b < a then a * Real.log (a / b) ^ 2 else 0) := by
  by_cases h4 : 4 * b < a
  · rw [ite_eq_left h4]; nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  rw [ite_eq_right h4, add_zero]
  rcases ha.eq_or_lt with rfl | hapos
  · simp only [zero_mul]; positivity
  rcases hb.eq_or_lt with rfl | hbpos
  · exact absurd (by linarith : 4 * (0 : ℝ) < a) h4
  set x := Real.sqrt a with hxdef
  set y := Real.sqrt b with hydef
  have hx : 0 < x := Real.sqrt_pos.2 hapos
  have hy : 0 < y := Real.sqrt_pos.2 hbpos
  have hxa : x ^ 2 = a := Real.sq_sqrt ha
  have hyb : y ^ 2 = b := Real.sq_sqrt hb
  have hxy : x ≤ 2 * y := by nlinarith
  have hab : a / b = (x / y) ^ 2 := by rw [div_pow, hxa, hyb]
  have hl : Real.log (a / b) = 2 * Real.log (x / y) := by
    rw [hab, Real.log_pow]; push_cast; ring
  have hr : 0 < x / y := div_pos hx hy
  have key : (x * Real.log (x / y)) ^ 2 ≤ 4 * (x - y) ^ 2 := by
    rcases le_total y x with hyx | hxy'
    · have h0 : 0 ≤ Real.log (x / y) := Real.log_nonneg (by rw [le_div_iff₀ hy]; linarith)
      have hlr : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos hr
      have hb2 : x * (x / y - 1) ≤ 2 * (x - y) := by
        rw [show x * (x / y - 1) = x * (x - y) / y by field_simp, div_le_iff₀ hy]
        nlinarith [mul_nonneg (sub_nonneg.2 hyx) (by linarith : 0 ≤ 2 * y - x)]
      have hup : x * Real.log (x / y) ≤ 2 * (x - y) :=
        (mul_le_mul_of_nonneg_left hlr hx.le).trans hb2
      have := pow_le_pow_left₀ (mul_nonneg hx.le h0) hup 2
      nlinarith
    · have h0 : Real.log (x / y) ≤ 0 := Real.log_nonpos hr.le (by rw [div_le_one hy]; exact hxy')
      have hlr : 1 - (x / y)⁻¹ ≤ Real.log (x / y) := Real.one_sub_inv_le_log_of_pos hr
      have hinv : x * (1 - (x / y)⁻¹) = x - y := by field_simp
      have hlow : x - y ≤ x * Real.log (x / y) := by
        rw [← hinv]; exact mul_le_mul_of_nonneg_left hlr hx.le
      have hn0 : 0 ≤ -(x * Real.log (x / y)) := by nlinarith
      have := pow_le_pow_left₀ hn0 (by linarith : -(x * Real.log (x / y)) ≤ y - x) 2
      nlinarith [sq_nonneg (x - y)]
  rw [hl, ← hxa]
  nlinarith [key]

/-- **Moment bounds for the log-likelihood ratio.** For probability densities `p₀, q` with
`h(p₀, q) ≤ r` and squared log tail `≤ m`, `ℓ = log(p₀/q)` is in `L²(P₀)`,
`P₀ ℓ² ≤ 16 r² + m` and `P₀ ℓ ≤ 7 r² + m/2` (library constants; cf. the bounds of
Wong and Shen (1995) for the Kullback–Leibler divergence and variation). -/
theorem logRatio_moments_le {μ : Measure 𝒳} {p₀ q : 𝒳 → ℝ≥0} (hp₀ : IsProbDensity μ p₀)
    (hq : IsProbDensity μ q) {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hh : hdist μ p₀ q ≤ ENNReal.ofReal r) (ht : sqLogTail μ p₀ q ≤ ENNReal.ofReal m) :
    MemLp (logRatio p₀ q) 2 (law μ p₀) ∧
      ∫ x, logRatio p₀ q x ^ 2 ∂(law μ p₀) ≤ 16 * r ^ 2 + m ∧
      ∫ x, logRatio p₀ q x ∂(law μ p₀) ≤ 7 * r ^ 2 + m / 2 := by
  have : IsProbabilityMeasure (law μ p₀) := isProbabilityMeasure_law hp₀
  have hH := hellingerFunSq_le_of_hdist_le hr hh
  have hℓ := measurable_logRatio hp₀.measurable hq.measurable
  have hp₀r := measurable_coe_nnreal_real.comp hp₀.measurable
  have hqr := measurable_coe_nnreal_real.comp hq.measurable
  set e : 𝒳 → ℝ := fun x ↦
    if 4 * (q x : ℝ) < p₀ x then (p₀ x : ℝ) * logRatio p₀ q x ^ 2 else 0 with he
  have he0 : ∀ x, 0 ≤ e x := fun x ↦ by
    simp only [he]; split_ifs
    · exact mul_nonneg (p₀ x).coe_nonneg (sq_nonneg _)
    · exact le_rfl
  have hem : Measurable e :=
    Measurable.ite (measurableSet_lt (measurable_const.mul hqr) hp₀r)
      (hp₀r.mul (hℓ.pow_const 2)) measurable_const
  set d : 𝒳 → ℝ := fun x ↦ (Real.sqrt (p₀ x) - Real.sqrt (q x)) ^ 2 with hd
  have hdm : Measurable d := by simp only [hd]; fun_prop
  -- the second moment, as a lower integral
  have L2 : ∫⁻ x, ENNReal.ofReal (logRatio p₀ q x ^ 2) ∂(law μ p₀) ≤
      ENNReal.ofReal (16 * r ^ 2 + m) := by
    rw [lintegral_law hp₀.measurable (g := fun x ↦ ENNReal.ofReal (logRatio p₀ q x ^ 2))
      (hℓ.pow_const 2).ennreal_ofReal]
    calc ∫⁻ x, (p₀ x : ℝ≥0∞) * ENNReal.ofReal (logRatio p₀ q x ^ 2) ∂μ
        ≤ ∫⁻ x, (16 * ENNReal.ofReal (d x) + ENNReal.ofReal (e x)) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p₀ x).coe_nonneg,
            show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (he0 x)]
          exact ENNReal.ofReal_le_ofReal
            (mul_log_div_sq_le (p₀ x).coe_nonneg (q x).coe_nonneg)
      _ = 16 * hellingerFunSq μ p₀ q + sqLogTail μ p₀ q := by
          rw [lintegral_add_left (f := fun x ↦ 16 * ENNReal.ofReal (d x))
              (hdm.ennreal_ofReal.const_mul _),
            lintegral_const_mul (f := fun x ↦ ENNReal.ofReal (d x)) _ hdm.ennreal_ofReal]
          rfl
      _ ≤ 16 * ENNReal.ofReal (r ^ 2) + ENNReal.ofReal m := by gcongr
      _ = ENNReal.ofReal (16 * r ^ 2 + m) := by
          rw [ENNReal.ofReal_add (by positivity) hm, ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hsqint : Integrable (fun x ↦ logRatio p₀ q x ^ 2) (law μ p₀) :=
    ⟨(hℓ.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg _)).2
        (lt_of_le_of_lt L2 ENNReal.ofReal_lt_top)⟩
  have hmem : MemLp (logRatio p₀ q) 2 (law μ p₀) :=
    (memLp_two_iff_integrable_sq hℓ.aestronglyMeasurable).2 hsqint
  refine ⟨hmem, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _)
      (hℓ.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) L2
  -- the first moment
  have hint : Integrable (logRatio p₀ q) (law μ p₀) := hmem.integrable one_le_two
  have hpm : Integrable (fun x ↦ (p₀ x : ℝ) * logRatio p₀ q x) μ := by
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
  have hTfin : ∫⁻ x, ENNReal.ofReal (e x) ∂μ ≤ ENNReal.ofReal m := ht
  have heint : Integrable e μ :=
    ⟨hem.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ he0)).2
      (lt_of_le_of_lt hTfin ENNReal.ofReal_lt_top)⟩
  have hd_int : ∫ x, d x ∂μ ≤ r ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ by simp only [hd]; positivity)
      hdm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hH
  have he_int : ∫ x, e x ∂μ ≤ m := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ he0) hem.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hm hTfin
  have hlaw : ∫ x, logRatio p₀ q x ∂(law μ p₀) = ∫ x, (p₀ x : ℝ) * logRatio p₀ q x ∂μ := by
    rw [law, integral_withDensity_eq_integral_smul hp₀.measurable]; rfl
  rw [hlaw]
  calc ∫ x, (p₀ x : ℝ) * logRatio p₀ q x ∂μ
      ≤ ∫ x, (7 * d x + ((p₀ x : ℝ) - q x) + e x / 2) ∂μ :=
        integral_mono hpm (((hdint.const_mul 7).add (hint0.sub hintq)).add (heint.div_const 2))
          fun x ↦ mul_log_div_le (p₀ x).coe_nonneg (q x).coe_nonneg
    _ = 7 * ∫ x, d x ∂μ + (∫ x, (p₀ x : ℝ) ∂μ - ∫ x, (q x : ℝ) ∂μ) + (∫ x, e x ∂μ) / 2 := by
        have hA : Integrable (fun x ↦ 7 * d x + ((p₀ x : ℝ) - q x)) μ :=
          (hdint.const_mul 7).add (hint0.sub hintq)
        have hB : Integrable (fun x ↦ (p₀ x : ℝ) - q x) μ := hint0.sub hintq
        rw [integral_add hA (heint.div_const 2),
          integral_add (f := fun x ↦ 7 * d x) (hdint.const_mul 7) hB, integral_const_mul,
          integral_sub hint0 hintq, integral_div]
    _ ≤ 7 * r ^ 2 + m / 2 := by
        rw [integral_coe_of_isProbDensity hp₀, integral_coe_of_isProbDensity hq]
        linarith

/-! ### Rates from moment conditions -/

section Moments

variable {μ : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ℕ → Ω → 𝒳}
  {p₀ : 𝒳 → ℝ≥0} {S : ℕ → Set (𝒳 → ℝ≥0)} {phat : ℕ → Ω → 𝒳 → ℝ≥0} {a : ℕ → ℝ}

/-- `(ℙₙ log(p₀/pₙ))⁺ = O*_P(aₙ²)` from the moment conditions `h(p₀, pₙ) ≤ D aₙ`,
squared log tail `≤ m aₙ²` and `n^{-1/2} ≤ c aₙ` (Chebyshev). -/
theorem outerBigO_sampleMean_logRatio (hM : IIDDensityModel μ Pr X p₀)
    {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n)) {c D m : ℝ} (hD0 : 0 ≤ D)
    (hm : 0 ≤ m) (ha : ∃ N, ∀ n ≥ N, 0 < a n)
    (hsqrt : ∃ N : ℕ, ∀ n ≥ N, (Real.sqrt n)⁻¹ ≤ c * a n)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * a n))
    (htail : ∃ N, ∀ n ≥ N, sqLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (m * a n ^ 2)) :
    OuterBigO Pr (fun n ω ↦ ENNReal.ofReal (sampleMean X n (logRatio p₀ (pn n)) ω))
      fun n ↦ a n ^ 2 := by
  classical
  have := hM.probability
  have := isProbabilityMeasure_law hM.density
  obtain ⟨N₁, hN₁⟩ := ha
  obtain ⟨N₂, hN₂⟩ := hsqrt
  obtain ⟨N₃, hN₃⟩ := happrox
  obtain ⟨N₄, hN₄⟩ := htail
  set Nb := max (max N₁ N₂) (max (max N₃ N₄) 1) with hNb
  have hmom : ∀ n ≥ Nb, MemLp (logRatio p₀ (pn n)) 2 (law μ p₀) ∧
      ∫ x, logRatio p₀ (pn n) x ^ 2 ∂(law μ p₀) ≤ (16 * D ^ 2 + m) * a n ^ 2 ∧
      ∫ x, logRatio p₀ (pn n) x ∂(law μ p₀) ≤ (7 * D ^ 2 + m / 2) * a n ^ 2 := by
    intro n hn
    have hn' := hn
    simp only [hNb, ge_iff_le, max_le_iff] at hn'
    obtain ⟨⟨h1, -⟩, ⟨h3, h4⟩, -⟩ := hn'
    have han := hN₁ n h1
    obtain ⟨hmem, h2, h1'⟩ := logRatio_moments_le hM.density (hpn n)
      (mul_nonneg hD0 han.le) (mul_nonneg hm (sq_nonneg _)) (hN₃ n h3) (hN₄ n h4)
    refine ⟨hmem, h2.trans_eq (by ring), h1'.trans_eq (by ring)⟩
  have hb : ∀ n, 0 ≤ a n ^ 2 := fun n ↦ sq_nonneg _
  have hC : 0 ≤ (16 * D ^ 2 + m) * c ^ 2 := by positivity
  have h₂ := outerBigO_sampleMean hM.measurable_obs hM.indep hM.law_obs
    (f := fun n ↦ if Nb ≤ n then logRatio p₀ (pn n) else 0)
    (fun n ↦ by
      split_ifs
      · exact measurable_logRatio hM.density.measurable (hpn n).measurable
      · exact measurable_const)
    (fun n ↦ by
      split_ifs with h
      · exact (hmom n h).1
      · exact MemLp.zero)
    hb hC ⟨Nb, fun n hn ↦ by
      rw [ite_eq_left hn]
      have hn' := hn
      simp only [hNb, ge_iff_le, max_le_iff] at hn'
      obtain ⟨⟨h1, h2⟩, -, h5⟩ := hn'
      have han := hN₁ n h1
      have hsq := hN₂ n h2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h5
      have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
      have h1n : 1 ≤ n * (c * a n) ^ 2 := by
        have hc' : 0 ≤ c * a n := (inv_nonneg.2 hsn.le).trans hsq
        have := pow_le_pow_left₀ (inv_nonneg.2 hsn.le) hsq 2
        rw [inv_pow, Real.sq_sqrt hn0.le] at this
        rwa [inv_le_iff_one_le_mul₀ hn0, mul_comm] at this
      calc ∫ x, logRatio p₀ (pn n) x ^ 2 ∂(law μ p₀) ≤ (16 * D ^ 2 + m) * a n ^ 2 :=
            (hmom n hn).2.1
        _ ≤ (16 * D ^ 2 + m) * a n ^ 2 * (n * (c * a n) ^ 2) :=
            le_mul_of_one_le_right (by positivity) h1n
        _ = (16 * D ^ 2 + m) * c ^ 2 * n * (a n ^ 2) ^ 2 := by ring⟩
  have h₃ : OuterBigO Pr (fun n _ ↦ ENNReal.ofReal (∫ x, (if Nb ≤ n then
      logRatio p₀ (pn n) else 0) x ∂(law μ p₀))) fun n ↦ a n ^ 2 := by
    refine OuterBigO.of_le hb (c := 7 * D ^ 2 + m / 2) (by positivity) ⟨Nb, fun n hn _ ↦ ?_⟩
    rw [ite_eq_left hn]
    exact ENNReal.ofReal_le_ofReal (hmom n hn).2.2
  refine (h₂.add h₃ hb).mono ⟨Nb, fun n hn ω ↦ ?_⟩
  simp only [Pi.add_apply, ite_eq_left hn]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  set L := sampleMean X n (logRatio p₀ (pn n)) ω
  linarith [le_abs_self (L - ∫ x, logRatio p₀ (pn n) x ∂(law μ p₀))]

/-- **Rate of near-maximum likelihood estimators under moment conditions.** With the rates
`aₙ > 0`, `n^{-1/2} ≤ c aₙ`, a comparison density `pₙ` (not necessarily in the model) with
`h(p₀, pₙ) ≤ D aₙ`, squared log tail `≤ m aₙ²` and `n P₀(pₙ = 0) → 0`, a likelihood deficit
`O*_P(aₙ²)` and condition (D), `h(p₀, p̂ₙ) = O*_P(aₙ)`. -/
theorem outerBigO_hdist_mle_of_moments (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    (ha : ∃ N, ∀ n ≥ N, 0 < a n) {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n))
    {c D m : ℝ} (hD0 : 0 ≤ D) (hm : 0 ≤ m)
    (hsqrt : ∃ N : ℕ, ∀ n ≥ N, (Real.sqrt n)⁻¹ ≤ c * a n)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * a n))
    (htail : ∃ N, ∀ n ≥ N, sqLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (m * a n ^ 2))
    (hzero : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (n : ℝ≥0∞) * law μ p₀ {x | pn n x = 0} ≤ ENNReal.ofReal ε)
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ a n ^ 2)
    (hD : AnnularTailCondition μ p₀ S a) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) a :=
  outerBigO_hdist_mle hM hS hphat ha (fun n ↦ (hpn n).measurable) hzero hdef
    (outerBigO_sampleMean_logRatio hM hpn hD0 hm ha hsqrt happrox htail) hD

end Moments

/-! ### Sufficient entropy conditions -/

/-- The normalized power-envelope bound on shell `j`. -/
theorem powerEnvelope_shell_ratio (C β : ℝ) {a : ℝ} (ha : 0 < a) {m : ℝ} (hm : 0 < m)
    (j : ℕ) :
    C * m * a ^ (2 - β) * (Real.sqrt 2 * shellScale a j) ^ β / (m * shellScale a j ^ 2) =
      C * Real.sqrt 2 ^ β * (Real.sqrt 2 ^ (β - 2)) ^ j := by
  set t := Real.sqrt 2 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have htj : 0 < t ^ j := pow_pos ht0 j
  have hs : 0 < shellScale a j := shellScale_pos ha j
  have hsq : shellScale a j ^ 2 = shellScale a j ^ (2 : ℝ) := (Real.rpow_two _).symm
  rw [Real.mul_rpow ht0.le hs.le, hsq]
  have hdiv : shellScale a j ^ β / shellScale a j ^ (2 : ℝ) = shellScale a j ^ (β - 2) :=
    (Real.rpow_sub hs β 2).symm
  have hsplit : shellScale a j ^ (β - 2) = (t ^ j) ^ (β - 2) * a ^ (β - 2) :=
    Real.mul_rpow htj.le ha.le
  have hpow : (t ^ j) ^ (β - 2) = (t ^ (β - 2)) ^ j := by
    rw [← Real.rpow_natCast_mul ht0.le, mul_comm, Real.rpow_mul_natCast ht0.le]
  have ha1 : a ^ (2 - β) * a ^ (β - 2) = 1 := by
    rw [← Real.rpow_add ha]; simp
  calc C * m * a ^ (2 - β) * (t ^ β * shellScale a j ^ β) / (m * shellScale a j ^ (2 : ℝ))
      = C * t ^ β * (a ^ (2 - β) * (shellScale a j ^ β / shellScale a j ^ (2 : ℝ))) := by
        field_simp
    _ = C * t ^ β * (t ^ (β - 2)) ^ j := by
        rw [hdiv, hsplit, hpow]
        linear_combination (C * t ^ β * (t ^ (β - 2)) ^ j) * ha1

/-- A geometric tail in `[0, ∞]`: `Σ_{j ≥ k} A ρ^j ≤ A σ^k / (1 − σ)`, `σ = √ρ`. -/
theorem tsum_ite_geometric_le {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∑' j, (if k ≤ j then ENNReal.ofReal (A * ρ ^ j) else 0) ≤
      ENNReal.ofReal (A * Real.sqrt ρ ^ k) * (1 - ENNReal.ofReal (Real.sqrt ρ))⁻¹ := by
  set σ := Real.sqrt ρ with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg ρ
  have hσ1 : σ ≤ 1 := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hρ1.le
  have hρσ : ρ = σ ^ 2 := (Real.sq_sqrt hρ0).symm
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j ↦ ?_
  split_ifs with hkj
  · rw [← ENNReal.ofReal_pow hσ0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hρσ, ← pow_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hσ0 hσ1 hkj) (by positivity)
  · exact zero_le

/-- **(H) implies (D)** for any eventually positive rates: under the power envelope with
exponent `β < 2`, the shell terms decay geometrically, uniformly in `n`. -/
theorem annularTail_of_powerEnvelope {μ : Measure 𝒳} {p₀ : 𝒳 → ℝ≥0}
    {S : ℕ → Set (𝒳 → ℝ≥0)} {a : ℕ → ℝ} (ha : ∃ N, ∀ n ≥ N, 0 < a n)
    (hH : PowerEnvelopeCondition μ p₀ S a) : AnnularTailCondition μ p₀ S a := by
  obtain ⟨Na, hNa⟩ := ha
  obtain ⟨C, β, hC, hβ2, n₀, hH⟩ := hH
  intro ε hε
  set ρ : ℝ := Real.sqrt 2 ^ (β - 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_sqrt_two (by linarith)
  set A : ℝ := C * Real.sqrt 2 ^ β with hA
  have hA0 : 0 ≤ A := mul_nonneg hC.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  set σ := Real.sqrt ρ with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg ρ
  have hσ1 : σ < 1 := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt hρ0 hρ1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε * (1 - σ) / (A + 1) by
    have : 0 < 1 - σ := by linarith
    positivity) hσ1
  refine ⟨k, max (max n₀ Na) 1, fun n hn ↦ ?_⟩
  have hn' := hn
  simp only [ge_iff_le, max_le_iff] at hn'
  obtain ⟨⟨hn₀, hna⟩, hn1⟩ := hn'
  have han : 0 < a n := hNa n hna
  have hm : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hterm : ∀ j, shellScale (a n) j < Real.sqrt 2 →
      shellTerm μ p₀ (S n) n (a n) j ≤ ENNReal.ofReal (A * ρ ^ j) := by
    intro j hj2
    have hs : 0 < shellScale (a n) j := shellScale_pos han j
    have hr : a n ≤ Real.sqrt 2 * shellScale (a n) j :=
      (le_shellScale han.le j).trans (le_mul_of_one_le_left hs.le one_le_sqrt_two)
    have hden : 0 < Real.sqrt n * shellScale (a n) j ^ 2 := by positivity
    unfold shellTerm
    calc annulusEntropy μ p₀ (S n) (shellScale (a n) j) /
          ENNReal.ofReal (Real.sqrt n * shellScale (a n) j ^ 2)
        ≤ ENNReal.ofReal (C * Real.sqrt n * a n ^ (2 - β) *
            (Real.sqrt 2 * shellScale (a n) j) ^ β) /
          ENNReal.ofReal (Real.sqrt n * shellScale (a n) j ^ 2) := by
          gcongr
          have hr2 : Real.sqrt 2 * shellScale (a n) j ≤ 2 := by
            have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            nlinarith [Real.sqrt_nonneg 2]
          exact (annulusEntropy_le μ p₀ (S n) _).trans (hH n hn₀ _ hr hr2)
      _ = ENNReal.ofReal (A * ρ ^ j) := by
          rw [← ENNReal.ofReal_div_of_pos hden, powerEnvelope_shell_ratio C β han hm j]
  calc shellTail μ p₀ S a n k
      ≤ ∑' j, (if k ≤ j then ENNReal.ofReal (A * ρ ^ j) else 0) := by
        unfold shellTail shellSum
        refine ENNReal.tsum_le_tsum fun j ↦ ?_
        split_ifs with h₁ h₂
        · exact hterm j h₁.2
        · exact absurd h₁.1 h₂
        · exact zero_le
        · exact le_rfl
    _ ≤ ENNReal.ofReal (A * σ ^ k) * (1 - ENNReal.ofReal σ)⁻¹ :=
        tsum_ite_geometric_le hA0 hρ0 hρ1 k
    _ ≤ ENNReal.ofReal ε := by
        have h1σ : 0 < 1 - σ := by linarith
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hσ0, ← ENNReal.ofReal_inv_of_pos h1σ,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← div_eq_mul_inv, div_le_iff₀ h1σ]
        have hAk : A * σ ^ k ≤ (A + 1) * σ ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hσ0 k)
        calc A * σ ^ k ≤ (A + 1) * σ ^ k := hAk
          _ ≤ (A + 1) * (ε * (1 - σ) / (A + 1)) := by gcongr
          _ = ε * (1 - σ) := by field_simp

/-- **(G) implies (H)** with `β = 1`, by class inclusion and fixed-class rescaling. -/
theorem powerEnvelope_of_wholeSieve {μ : Measure 𝒳} {p₀ : 𝒳 → ℝ≥0}
    {S : ℕ → Set (𝒳 → ℝ≥0)} {a : ℕ → ℝ} (ha : ∃ N, ∀ n ≥ N, 0 < a n)
    (hG : WholeSieveCondition μ S a) : PowerEnvelopeCondition μ p₀ S a := by
  obtain ⟨Na, hNa⟩ := ha
  obtain ⟨C, hC, n₀, hG⟩ := hG
  refine ⟨C, 1, hC, by norm_num, max n₀ Na, fun n hn r hr _ ↦ ?_⟩
  have han : 0 < a n := hNa n (le_of_max_le_right hn)
  have hc : 1 ≤ r / a n := (one_le_div han).mpr hr
  calc hBracketingIntegral μ r (hBall μ p₀ (S n) r)
      ≤ hBracketingIntegral μ r (S n) :=
        hBracketingIntegral_mono_set μ fun _ hp ↦ hp.1
    _ = hBracketingIntegral μ (r / a n * a n) (S n) := by rw [div_mul_cancel₀ _ han.ne']
    _ ≤ ENNReal.ofReal (r / a n) * hBracketingIntegral μ (a n) (S n) :=
        hBracketingIntegral_mul_le μ (S n) hc _
    _ ≤ ENNReal.ofReal (r / a n) * ENNReal.ofReal (C * Real.sqrt n * a n ^ 2) := by
        gcongr; exact hG n (le_of_max_le_left hn)
    _ = ENNReal.ofReal (C * Real.sqrt n * a n ^ (2 - 1 : ℝ) * r ^ (1 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (han.le.trans hr) han.le)]
        congr 1
        norm_num
        field_simp

/-! ### Sieve maximum likelihood under the annular condition -/

section SieveMLE

variable {μ : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ℕ → Ω → 𝒳}
  {p₀ : 𝒳 → ℝ≥0} {S : ℕ → Set (𝒳 → ℝ≥0)} {phat : ℕ → Ω → 𝒳 → ℝ≥0}

-- Provenance: this is the corrected form of a sieve-MLE theorem whose printed one-radius
-- localized entropy condition is insufficient (see `not_oneRadiusRateStatement`).
/-- **Sieve-MLE rate theorem under the annular entropy-tail condition (D)**: with
`aₙ = max(δₙ, n^{-1/2})`, a comparison density `pₙ` with `h(p₀, pₙ) ≤ D δₙ`, squared log tail
`≤ m δₙ²` and `P₀(pₙ = 0) = 0` eventually, and a likelihood deficit `O*_P(δₙ²)`,
`h(p₀, p̂ₙ) = O*_P(aₙ)`. The comparison density `pₙ` need not lie in the sieve. -/
theorem outerBigO_hdist_sieveMLE_annular (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {D m : ℝ} (hD0 : 0 ≤ D) (hm : 0 ≤ m)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n))
    (htail : ∃ N, ∀ n ≥ N, sqLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (m * δ n ^ 2))
    (hac : ∃ N, ∀ n ≥ N, law μ p₀ {x | pn n x = 0} = 0)
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ δ n ^ 2)
    (hD : AnnularTailCondition μ p₀ S (mleRate δ)) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) (mleRate δ) := by
  have hδa : ∀ n, δ n ≤ mleRate δ n := fun n ↦ le_max_left _ _
  refine outerBigO_hdist_mle_of_moments hM hS hphat ⟨1, fun _ hn ↦ rate_pos_of_le hn⟩ hpn
    (c := 1) hD0 hm ⟨0, fun n _ ↦ by rw [one_mul]; exact le_max_right _ _⟩ ?_ ?_ ?_
    (hdef.rate_mono ⟨0, fun n _ ↦ pow_le_pow_left₀ (hδ n) (hδa n) 2⟩) hD
  · obtain ⟨N, hN⟩ := happrox
    exact ⟨N, fun n hn ↦ (hN n hn).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hδa n) hD0))⟩
  · obtain ⟨N, hN⟩ := htail
    exact ⟨N, fun n hn ↦ (hN n hn).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hδ n) (hδa n) 2) hm))⟩
  · obtain ⟨N, hN⟩ := hac
    exact fun ε _ ↦ ⟨N, fun n hn ↦ by rw [hN n hn, mul_zero]; exact zero_le⟩

/-- The sieve-MLE rate theorem under the power envelope (H). -/
theorem outerBigO_hdist_sieveMLE_annular_of_powerEnvelope (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {D m : ℝ} (hD0 : 0 ≤ D) (hm : 0 ≤ m)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n))
    (htail : ∃ N, ∀ n ≥ N, sqLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (m * δ n ^ 2))
    (hac : ∃ N, ∀ n ≥ N, law μ p₀ {x | pn n x = 0} = 0)
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ δ n ^ 2)
    (hH : PowerEnvelopeCondition μ p₀ S (mleRate δ)) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) (mleRate δ) :=
  outerBigO_hdist_sieveMLE_annular hM hS hphat hpn hδ hD0 hm happrox htail hac hdef
    (annularTail_of_powerEnvelope ⟨1, fun _ hn ↦ rate_pos_of_le hn⟩ hH)

/-- The sieve-MLE rate theorem under the whole-sieve bound (G). -/
theorem outerBigO_hdist_sieveMLE_annular_of_wholeSieve (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {D m : ℝ} (hD0 : 0 ≤ D) (hm : 0 ≤ m)
    (happrox : ∃ N, ∀ n ≥ N, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n))
    (htail : ∃ N, ∀ n ≥ N, sqLogTail μ p₀ (pn n) ≤ ENNReal.ofReal (m * δ n ^ 2))
    (hac : ∃ N, ∀ n ≥ N, law μ p₀ {x | pn n x = 0} = 0)
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ δ n ^ 2)
    (hG : WholeSieveCondition μ S (mleRate δ)) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) (mleRate δ) :=
  outerBigO_hdist_sieveMLE_annular_of_powerEnvelope hM hS hphat hpn hδ hD0 hm happrox htail hac hdef
    (powerEnvelope_of_wholeSieve ⟨1, fun _ hn ↦ rate_pos_of_le hn⟩ hG)

end SieveMLE

/-! ### van der Vaart and Wellner, Theorem 3.4.12 -/

/-- A bounded density ratio `p₀ ≤ K q` bounds the squared log tail by `4 log²K · h(p₀, q)²`. -/
theorem sqLogTail_le_of_ratio {μ : Measure 𝒳} {p₀ q : 𝒳 → ℝ≥0} {K : ℝ}
    (hratio : ∀ x, (p₀ x : ℝ) ≤ K * q x) :
    sqLogTail μ p₀ q ≤ ENNReal.ofReal (4 * Real.log K ^ 2) * hellingerFunSq μ p₀ q := by
  unfold sqLogTail hellingerFunSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  split_ifs with h4
  · set a : ℝ := (p₀ x : ℝ)
    set b : ℝ := (q x : ℝ)
    have hb0 : 0 ≤ b := (q x).coe_nonneg
    have ha0 : 0 < a := by linarith
    have hbpos : 0 < b := by
      rcases hb0.eq_or_lt with h | h
      · have := hratio x; change a ≤ K * b at this; rw [← h, mul_zero] at this; linarith
      · exact h
    have hrat : a / b ≤ K := by rw [div_le_iff₀ hbpos]; exact hratio x
    have hl0 : 0 ≤ Real.log (a / b) :=
      Real.log_nonneg (by rw [le_div_iff₀ hbpos]; linarith)
    have hlK : Real.log (a / b) ≤ Real.log K := Real.log_le_log (by positivity) hrat
    have hsq : Real.log (a / b) ^ 2 ≤ Real.log K ^ 2 := pow_le_pow_left₀ hl0 hlK 2
    have hx := Real.sq_sqrt ha0.le
    have hy := Real.sq_sqrt hb0
    have hy2 : 2 * Real.sqrt b < Real.sqrt a := by
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    have hmass : a ≤ 4 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
      nlinarith [Real.sqrt_nonneg b]
    calc a * logRatio p₀ q x ^ 2 ≤ a * Real.log K ^ 2 := by
          unfold logRatio; exact mul_le_mul_of_nonneg_left hsq ha0.le
      _ ≤ 4 * (Real.sqrt a - Real.sqrt b) ^ 2 * Real.log K ^ 2 :=
          mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
      _ = _ := by ring
  · positivity

/-- A bounded density ratio `p₀ ≤ K q` gives `P₀(q = 0) = 0`. -/
theorem law_zero_eq_zero_of_ratio {μ : Measure 𝒳} {p₀ q : 𝒳 → ℝ≥0} (hq : Measurable q)
    {K : ℝ} (hratio : ∀ x, (p₀ x : ℝ) ≤ K * q x) : law μ p₀ {x | q x = 0} = 0 := by
  have hs : MeasurableSet {x | q x = 0} := measurableSet_eq_fun hq measurable_const
  rw [law_apply _ _ hs]
  refine le_antisymm ?_ zero_le
  calc ∫⁻ x in {x | q x = 0}, (p₀ x : ℝ≥0∞) ∂μ ≤ ∫⁻ _ in {x | q x = 0}, 0 ∂μ :=
        setLIntegral_mono' hs fun x hx ↦ by
          have h := hratio x
          rw [show (q x : ℝ) = 0 by exact_mod_cast hx, mul_zero] at h
          have : p₀ x = 0 := by exact_mod_cast le_antisymm h (p₀ x).coe_nonneg
          simp [this]
    _ = 0 := lintegral_zero

section VdVW

variable {μ : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ℕ → Ω → 𝒳}
  {p₀ : 𝒳 → ℝ≥0} {S : ℕ → Set (𝒳 → ℝ≥0)} {phat : ℕ → Ω → 𝒳 → ℝ≥0}

/-- **van der Vaart and Wellner (2023), Theorem 3.4.12** (p. 443), for near-maximizers. Let
`p₀ ≤ K pₙ` pointwise (the book's "`p₀/pₙ` uniformly bounded") and, for `n ≥ N₀`, `δₙ > 0` and
(3.4.11) with constants `C, D`: `J̃_[](δₙ, Sₙ, h) ≤ C √n δₙ²` and `h(p₀, pₙ) ≤ D δₙ`; let the
likelihood deficit of `p̂ₙ ∈ Sₙ` relative to `pₙ` be `O*_P(δₙ²)`. Then `h(p₀, p̂ₙ) = O*_P(δₙ)`.
Here `pₙ` need not lie in `Sₙ`; the book's exact maximizer over `Sₙ ∋ pₙ` is
`boundedOuterProb_hdist_vdvw_of_isMLE`. Specialization of `outerBigO_hdist_mle_of_moments` with
`aₙ = δₙ`, the bounded ratio giving the log tail (`sqLogTail_le_of_ratio`) and absolute
continuity, and (3.4.11) giving (G) and `n^{-1/2} ≤ C δₙ`. (Since `J̃_[](δ, ·) ≥ δ`, (3.4.11)
cannot hold at `n = 0`; it is required only eventually.) -/
theorem outerBigO_hdist_vdvw (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n)) {δ : ℕ → ℝ}
    {N₀ : ℕ} (hδ : ∀ n ≥ N₀, 0 < δ n) {K D C : ℝ} (hD0 : 0 ≤ D) (hC : 0 < C)
    (hratio : ∀ n x, (p₀ x : ℝ) ≤ K * pn n x)
    (happrox : ∀ n ≥ N₀, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n))
    (hent : ∀ n ≥ N₀,
      hBracketingIntegral μ (δ n) (S n) ≤ ENNReal.ofReal (C * Real.sqrt n * δ n ^ 2))
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ δ n ^ 2) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) δ := by
  have hsqrt : ∃ N : ℕ, ∀ n ≥ N, (Real.sqrt n)⁻¹ ≤ C * δ n := by
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn0 : N₀ ≤ n := le_of_max_le_left hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast le_of_max_le_right hn)
    have h1 := (ofReal_le_bracketingIntegral (δ n) (S n)).trans (hent n hn0)
    rw [ENNReal.ofReal_le_ofReal_iff (by have := hδ n hn0; positivity)] at h1
    rw [inv_le_iff_one_le_mul₀ hsn]
    have := hδ n hn0
    nlinarith
  refine outerBigO_hdist_mle_of_moments hM hS hphat ⟨N₀, hδ⟩ hpn hD0
    (m := 4 * Real.log K ^ 2 * D ^ 2) (by positivity) hsqrt ⟨N₀, happrox⟩
    ⟨N₀, fun n hn ↦ ?_⟩ ?_ hdef ?_
  · calc sqLogTail μ p₀ (pn n)
        ≤ ENNReal.ofReal (4 * Real.log K ^ 2) * hellingerFunSq μ p₀ (pn n) :=
          sqLogTail_le_of_ratio (hratio n)
      _ ≤ ENNReal.ofReal (4 * Real.log K ^ 2) * ENNReal.ofReal ((D * δ n) ^ 2) := by
          gcongr
          exact hellingerFunSq_le_of_hdist_le (mul_nonneg hD0 (hδ n hn).le) (happrox n hn)
      _ = ENNReal.ofReal (4 * Real.log K ^ 2 * D ^ 2 * δ n ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
  · intro ε _
    refine ⟨0, fun n _ ↦ ?_⟩
    rw [law_zero_eq_zero_of_ratio (hpn n).measurable (hratio n), mul_zero]
    exact zero_le
  · exact annularTail_of_powerEnvelope ⟨N₀, hδ⟩
      (powerEnvelope_of_wholeSieve ⟨N₀, hδ⟩ ⟨C, hC, N₀, hent⟩)

/-- **van der Vaart and Wellner (2023), Theorem 3.4.12** (p. 443), in the book's form: `p̂ₙ`
maximizes the likelihood over `Sₙ`, `pₙ ∈ Sₙ`, `p₀ ≤ K pₙ`, and (3.4.11) holds with constants
`C, D` for `n ≥ N₀`. The conclusion is in the package's encoding, `h(p̂ₙ, p₀)/δₙ = O*_P(1)`. The
hypotheses are satisfiable (`vdvw_isMLE_nonvacuous`). -/
theorem boundedOuterProb_hdist_vdvw_of_isMLE (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    (hmle : ∀ n ω, ∀ p ∈ S n,
      likelihood (fun i : Fin n ↦ X i ω) p ≤ likelihood (fun i : Fin n ↦ X i ω) (phat n ω))
    {pn : ℕ → 𝒳 → ℝ≥0} (hpnS : ∀ n, pn n ∈ S n) {δ : ℕ → ℝ}
    {N₀ : ℕ} (hδ : ∀ n ≥ N₀, 0 < δ n) {K D C : ℝ} (hD0 : 0 ≤ D) (hC : 0 < C)
    (hratio : ∀ n x, (p₀ x : ℝ) ≤ K * pn n x)
    (happrox : ∀ n ≥ N₀, hdist μ p₀ (pn n) ≤ ENNReal.ofReal (D * δ n))
    (hent : ∀ n ≥ N₀, hBracketingIntegral μ (δ n) (S n) ≤
      ENNReal.ofReal (C * Real.sqrt n * δ n ^ 2)) :
    MEstimators.BoundedOuterProb (fun _ : ℕ ↦ Pr)
      fun n ω ↦ (hdist μ p₀ (phat n ω)).toReal / δ n := by
  have hdef0 : ∀ n ω, logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω) = 0 := by
    intro n ω
    have hle := hmle n ω (pn n) (hpnS n)
    unfold logLikDeficit
    split_ifs with h1 h2
    · rfl
    · exact absurd (le_antisymm (h2 ▸ hle) zero_le) h1
    · rw [ENNReal.ofReal_eq_zero]
      have hpos : (0 : ℝ) < likelihood (fun i : Fin n ↦ X i ω) (pn n) := by
        exact_mod_cast pos_iff_ne_zero.2 h1
      have := Real.log_le_log hpos (by exact_mod_cast hle)
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 this) (Nat.cast_nonneg _)
  have h := outerBigO_hdist_vdvw hM hS hphat (fun n ↦ hS n _ (hpnS n)) hδ hD0 hC hratio
    happrox hent (OuterBigO.of_le (fun n ↦ sq_nonneg _) le_rfl
      ⟨0, fun n _ ω ↦ by rw [hdef0]; exact zero_le⟩)
  exact h.boundedOuterProb (fun n ω ↦ hdist_ne_top μ hM.density (hS n _ (hphat n ω)))
    ⟨N₀, hδ⟩

end VdVW

end EmpiricalProcess.MaximumLikelihood
