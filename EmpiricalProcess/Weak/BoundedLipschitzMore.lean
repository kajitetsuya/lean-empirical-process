/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Metrization
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Bounded Lipschitz metric: separability, the norm (1.12.5) and Lemma 1.12.6

van der Vaart and Wellner (2023), §1.12, pp. 72–74.

## Main declarations

* `ratDiscrete`, `exists_ratDiscrete_dBL_lt`, `exists_countable_dense_dBL`: **Theorem 1.12.4,
  separability, "if" direction** (p. 72). If `D` is separable, a countable set of finitely
  supported Borel probability measures (rational weights on points of a countable dense set) is
  `d_BL`-dense in the set of all Borel probability measures.
* `separableSpace_iff_exists_countable_dense_dBL`: **Theorem 1.12.4, separability**, both
  directions: `D` is separable iff some countable set of Borel probability measures is
  `d_BL`-dense in the set of all Borel probability measures.
* `signedIntegral`, `blNorm`: the integral `∫ f dL` against a finite signed measure and the norm
  **(1.12.5)** (p. 73), `‖L‖_BL = sup_{f ∈ BL₁} |∫ f dL|`, on Mathlib's `SignedMeasure D`.
  `dBL_eq_blNorm`: `d_BL(L₁, L₂) = ‖L₁ − L₂‖_BL`; `blNorm_add_le`, `blNorm_smul`,
  `blNorm_eq_zero_iff`: it is a norm.
* `eq_signedIntegral_dirac_of_abs_le_mul_blNorm`, `abs_signedIntegral_le_mul_blNorm`:
  **Lemma 1.12.6** (p. 73). A linear map
  `Λ` on signed measures with `|Λ L| ≤ C ‖L‖_BL` is `L ↦ ∫ f dL` for `f(x) = Λ(δ_x)`, which is
  bounded by `C` and `C`-Lipschitz; conversely `|∫ g dL| ≤ B ‖L‖_BL` for `g` bounded by `B` and
  `B`-Lipschitz. Together these give the identification of p. 73 of the dual of `(M, ‖·‖_BL)`
  with `BL(D)` (not bundled as a linear isometry).

## Deviations

* **Separability.** The book shows that the empirical measures on a countable dense set are
  dense, through the law of large numbers and Theorem 1.12.2. The proof here is direct: cover
  `D` by the balls `B(s_k, η)` around a dense sequence, send `x` to the first `s_k` within `η`,
  truncate to finitely many `k` and round the weights down to rationals; the leftover mass goes
  to `s_0`. The statement is for all Borel probability measures on a separable space (these are
  all separable).
* **Lemma 1.12.6.** The book assumes `D` Polish; separability of `D` (for the density of
  finitely discrete measures) and `BorelSpace` suffice here. The book identifies the operator
  norm of `Λ` with `‖f‖_∞ ∨ sup |f(x) − f(y)|/d(x, y)`; this is stated as the two inequalities
  above (any `C` bounding `Λ` bounds `f` and its Lipschitz constant, and any `B` bounding `g`
  and its Lipschitz constant bounds the functional of `g`).
* Signed measures are Mathlib's `SignedMeasure D` (finite by construction); `∫ f dL` is
  `∫ f dL⁺ − ∫ f dL⁻` for the Jordan decomposition, and equals `∫ f dP − ∫ f dN` for every
  representation `L = P − N` by finite measures (`signedIntegral_eq_of_eq_sub`).

## Not formalized

The weak-star remarks on p. 74. Problem 1.12.2 (separable complete spaces) is in
`Weak.TightCompact`, Problem 1.12.3 (complete `D`) in `Weak.ProhorovConverse` and
Problem 1.12.4 in `Weak.LipschitzFunctions`. Theorem 1.12.4, completeness, "if"
direction, is in `Weak.BoundedLipschitzComplete`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Separability (Theorem 1.12.4, "if") -/

section Separability

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- The finitely supported measure `Σ_{k<N} q_k δ_{s_k} + (1 − Σ_k q_k)₊ δ_{s_0}` with
nonnegative rational weights `q_k` on the points of a sequence `s`. -/
noncomputable def ratDiscrete (s : ℕ → D) {N : ℕ} (q : Fin N → ℚ≥0) : Measure D :=
  (∑ k : Fin N, ((q k : ℝ≥0)) • Measure.dirac (s k)) +
    (1 - ∑ k : Fin N, (q k : ℝ≥0)) • Measure.dirac (s 0)

omit [PseudoMetricSpace D] [OpensMeasurableSpace D] in
theorem ratDiscrete_univ (s : ℕ → D) {N : ℕ} (q : Fin N → ℚ≥0) :
    ratDiscrete s q univ =
      ((∑ k : Fin N, (q k : ℝ≥0) + (1 - ∑ k : Fin N, (q k : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
  simp [ratDiscrete, Finset.sum_apply]

omit [PseudoMetricSpace D] [OpensMeasurableSpace D] in
theorem isProbabilityMeasure_ratDiscrete (s : ℕ → D) {N : ℕ} (q : Fin N → ℚ≥0)
    (hq : ∑ k : Fin N, (q k : ℝ≥0) ≤ 1) : IsProbabilityMeasure (ratDiscrete s q) :=
  ⟨by rw [ratDiscrete_univ, add_tsub_cancel_of_le hq]; simp⟩

theorem integral_ratDiscrete (s : ℕ → D) {N : ℕ} (q : Fin N → ℚ≥0) {g : D → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ x, g x ∂ratDiscrete s q =
      ∑ k : Fin N, ((q k : ℝ≥0) : ℝ) * g (s k) +
        ((1 - ∑ k : Fin N, (q k : ℝ≥0) : ℝ≥0) : ℝ) * g (s 0) := by
  have hint : ∀ (c : ℝ≥0) (y : D), Integrable g (c • Measure.dirac y) := fun c y =>
    (integrable_const C).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [ratDiscrete, integral_add_measure
    ((integrable_finsetSum_measure).2 fun k _ => hint _ _) (hint _ _),
    integral_finsetSum_measure fun k _ => hint _ _]
  simp only [integral_smul_nnreal_measure, integral_dirac' _ _ hg.stronglyMeasurable,
    NNReal.smul_def, smul_eq_mul]

/-- **Density of rational finitely supported measures** (Theorem 1.12.4, separability, "if",
p. 72): for a dense sequence `s` in `D`, every Borel probability measure is within `ε` in `d_BL`
of a probability measure `ratDiscrete s q`. -/
theorem exists_ratDiscrete_dBL_lt {s : ℕ → D} (hs : DenseRange s) (μ : Measure D)
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (q : Fin N → ℚ≥0), ∑ k : Fin N, (q k : ℝ≥0) ≤ 1 ∧
      dBL μ (ratDiscrete s q) < ε := by
  classical
  set η := min (ε / 6) (1 / 2) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη6 : η ≤ ε / 6 := min_le_left _ _
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hex : ∀ x, ∃ k, dist x (s k) < η := fun x => hs.exists_dist_lt x hη
  set kη : D → ℕ := fun x => Nat.find (hex x) with hkη
  have hkm : Measurable kη :=
    measurable_find hex fun k => (isOpen_ball (x := s k) (ε := η)).measurableSet
  have hdist : ∀ x, dist x (s (kη x)) < η := fun x => Nat.find_spec (hex x)
  -- truncation
  have hmono : Monotone fun N : ℕ => {x | kη x < N} := fun a b hab x hx =>
    lt_of_lt_of_le hx hab
  have hU : (⋃ N : ℕ, {x | kη x < N}) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨kη x + 1, Nat.lt_succ_self _⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU, measure_univ] at hlim
  have hlt : ENNReal.ofReal (1 - η) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim).1 _ hlt).exists
  simp only [Function.comp_apply] at hN
  set B : Set D := {x | N ≤ kη x} with hB
  have hBm : MeasurableSet B := measurableSet_le measurable_const hkm
  have hBc : B = {x | kη x < N}ᶜ := by ext x; simp [hB]
  have hμB : μ.real B ≤ η := by
    have h1 : μ B ≤ ENNReal.ofReal η := by
      rw [hBc, prob_compl_eq_one_sub (measurableSet_lt hkm measurable_const)]
      refine tsub_le_iff_right.2 ?_
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - η) + ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (by linarith) hη.le]; simp
        _ ≤ μ {x | kη x < N} + ENNReal.ofReal η := by gcongr
        _ = ENNReal.ofReal η + μ {x | kη x < N} := add_comm _ _
    exact ENNReal.toReal_le_of_le_ofReal hη.le h1
  set A : Fin N → Set D := fun k => {x | kη x = k} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_eq_fun hkm measurable_const
  -- the pointwise identity for step functions
  have hstep : ∀ (c : Fin N → ℝ) (d : ℝ) (x : D),
      ∑ k : Fin N, (A k).indicator (fun _ => c k) x + B.indicator (fun _ => d) x =
        if h : kη x < N then c ⟨kη x, h⟩ else d := by
    intro c d x
    by_cases h : kη x < N
    · simp only [h, ↓reduceDIte]
      rw [indicator_of_notMem (show x ∉ B from fun hx => absurd hx (not_le.2 h)),
        add_zero, Finset.sum_eq_single ⟨kη x, h⟩]
      · exact indicator_of_mem (show x ∈ A ⟨kη x, h⟩ from rfl) _
      · intro k _ hk
        refine indicator_of_notMem (fun hx => hk ?_) _
        exact Fin.ext hx.symm
      · simp
    · simp only [h, ↓reduceDIte]
      rw [indicator_of_mem (show x ∈ B from not_lt.1 h)]
      rw [Finset.sum_eq_zero fun k _ => indicator_of_notMem (fun hx => h (by
        have : kη x = k := hx
        rw [this]; exact k.2)) _]
      simp
  have hint_step : ∀ (c : Fin N → ℝ) (d : ℝ),
      ∫ x, (∑ k : Fin N, (A k).indicator (fun _ => c k) x + B.indicator (fun _ => d) x) ∂μ =
        ∑ k : Fin N, c k * μ.real (A k) + d * μ.real B := by
    intro c d
    rw [integral_add (integrable_finsetSum _ fun k _ =>
        (integrable_const (c k)).indicator (hAm k)) ((integrable_const d).indicator hBm),
      integral_finsetSum _ fun k _ => (integrable_const (c k)).indicator (hAm k)]
    simp only [integral_indicator_const _ (hAm _), integral_indicator_const _ hBm, smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ => mul_comm _ _, mul_comm]
  set p : Fin N → ℝ := fun k => μ.real (A k) with hp
  have hp0 : ∀ k, 0 ≤ p k := fun k => measureReal_nonneg
  have hpsum : ∑ k : Fin N, p k + μ.real B = 1 := by
    have h1 := hint_step (fun _ => 1) 1
    have h2 : (fun x => ∑ k : Fin N, (A k).indicator (fun _ => (1 : ℝ)) x +
        B.indicator (fun _ => (1 : ℝ)) x) = fun _ => 1 := funext fun x => by
      rw [hstep (fun _ => 1) 1 x]; split_ifs <;> rfl
    rw [h2] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    rw [h1]
  -- rational weights
  set M : ℕ := ⌈(N : ℝ) / η⌉₊ + 1 with hM
  have hMpos : (0 : ℝ) < M := by positivity
  have hNM : (N : ℝ) / M ≤ η := by
    rw [div_le_iff₀ hMpos]
    have h1 : (N : ℝ) / η ≤ ⌈(N : ℝ) / η⌉₊ := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ η * ⌈(N : ℝ) / η⌉₊ := by
      rw [div_le_iff₀ hη] at h1; linarith
    have : (M : ℝ) = ⌈(N : ℝ) / η⌉₊ + 1 := by rw [hM]; push_cast; ring
    rw [this]; nlinarith
  set q : Fin N → ℚ≥0 := fun k => (⌊p k * M⌋₊ : ℚ≥0) / M with hq
  have hqr : ∀ k, ((q k : ℝ≥0) : ℝ) = (⌊p k * M⌋₊ : ℝ) / M := fun k => by
    simp [hq]
  have hqle : ∀ k, ((q k : ℝ≥0) : ℝ) ≤ p k := fun k => by
    rw [hqr, div_le_iff₀ hMpos]
    exact Nat.floor_le (by have := hp0 k; positivity)
  have hqge : ∀ k, p k - 1 / M ≤ ((q k : ℝ≥0) : ℝ) := fun k => by
    rw [hqr]
    have h1 := Nat.lt_floor_add_one (p k * M)
    have h2 : p k - 1 / M = (p k * M - 1) / M := by field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith) hMpos.le
  have hqsum : ∑ k : Fin N, (q k : ℝ≥0) ≤ 1 := by
    have : ((∑ k : Fin N, (q k : ℝ≥0) : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_sum]
      calc ∑ k : Fin N, ((q k : ℝ≥0) : ℝ) ≤ ∑ k : Fin N, p k :=
            Finset.sum_le_sum fun k _ => hqle k
        _ ≤ 1 := by have := (measureReal_nonneg : 0 ≤ μ.real B); linarith
    exact_mod_cast this
  have hdiff : ∑ k : Fin N, |p k - ((q k : ℝ≥0) : ℝ)| ≤ η := by
    calc ∑ k : Fin N, |p k - ((q k : ℝ≥0) : ℝ)| ≤ ∑ _k : Fin N, 1 / (M : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_of_nonneg (by linarith [hqle k])]
          linarith [hqge k]
      _ = N / M := by simp [div_eq_mul_inv]
      _ ≤ η := hNM
  refine ⟨N, q, hqsum, ?_⟩
  -- the bound for each `g ∈ BL₁`
  have hbound : ∀ g : BL1 D, |∫ x, (g : D → ℝ) x ∂μ - ∫ x, (g : D → ℝ) x ∂ratDiscrete s q| ≤
      5 * η := by
    intro g
    have hgc : Continuous (g : D → ℝ) := g.2.2.continuous
    have hgb : ∀ x, |(g : D → ℝ) x| ≤ 1 := g.2.1
    have hgl : ∀ x y, |(g : D → ℝ) x - (g : D → ℝ) y| ≤ dist x y := fun x y => by
      have := g.2.2.dist_le_mul x y
      rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this
    set h : D → ℝ := fun x => ∑ k : Fin N, (A k).indicator (fun _ => (g : D → ℝ) (s k)) x +
      B.indicator (fun _ => (g : D → ℝ) (s 0)) x with hh
    have hgh : ∀ x, |(g : D → ℝ) x - h x| ≤ η + B.indicator (fun _ => 2) x := by
      intro x
      have hs := hstep (fun k => (g : D → ℝ) (s k)) ((g : D → ℝ) (s 0)) x
      simp only [hh]
      rw [hs]
      by_cases hx : kη x < N
      · simp only [hx, ↓reduceDIte]
        rw [indicator_of_notMem (show x ∉ B from fun h' => absurd h' (not_le.2 hx)),
          add_zero]
        exact (hgl x _).trans (hdist x).le
      · simp only [hx, ↓reduceDIte]
        rw [indicator_of_mem (show x ∈ B from not_lt.1 hx)]
        have := hgb x; have := hgb (s 0)
        calc |(g : D → ℝ) x - (g : D → ℝ) (s 0)| ≤ |(g : D → ℝ) x| + |(g : D → ℝ) (s 0)| :=
              abs_sub _ _
          _ ≤ η + 2 := by linarith
    have hgi : Integrable (g : D → ℝ) μ := (integrable_const (1 : ℝ)).mono'
      hgc.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hgb x)
    have hhi : Integrable h μ := (integrable_finsetSum _ fun k _ =>
        (integrable_const _).indicator (hAm k)).add ((integrable_const _).indicator hBm)
    have h1 : |∫ x, (g : D → ℝ) x ∂μ - ∫ x, h x ∂μ| ≤ η + 2 * μ.real B := by
      rw [← integral_sub hgi hhi]
      calc |∫ x, ((g : D → ℝ) x - h x) ∂μ| ≤ ∫ x, |(g : D → ℝ) x - h x| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, (η + B.indicator (fun _ => (2 : ℝ)) x) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              ((integrable_const η).add ((integrable_const 2).indicator hBm))
              (Eventually.of_forall hgh)
        _ = η + 2 * μ.real B := by
            rw [integral_add (integrable_const η) ((integrable_const 2).indicator hBm),
              integral_indicator_const _ hBm]
            simp [mul_comm]
    have h2 : ∫ x, h x ∂μ = ∑ k : Fin N, (g : D → ℝ) (s k) * p k +
        (g : D → ℝ) (s 0) * μ.real B := hint_step _ _
    have h3 := integral_ratDiscrete s q hgc hgb
    have hcoe : ((1 - ∑ k : Fin N, (q k : ℝ≥0) : ℝ≥0) : ℝ) =
        1 - ∑ k : Fin N, ((q k : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub hqsum, NNReal.coe_one, NNReal.coe_sum]
    rw [hcoe] at h3
    have h4 : |∫ x, h x ∂μ - ∫ x, (g : D → ℝ) x ∂ratDiscrete s q| ≤
        2 * ∑ k : Fin N, |p k - ((q k : ℝ≥0) : ℝ)| := by
      rw [h2, h3]
      have e : ∑ k : Fin N, (g : D → ℝ) (s k) * p k + (g : D → ℝ) (s 0) * μ.real B -
          (∑ k : Fin N, ((q k : ℝ≥0) : ℝ) * (g : D → ℝ) (s k) +
            (1 - ∑ k : Fin N, ((q k : ℝ≥0) : ℝ)) * (g : D → ℝ) (s 0)) =
          ∑ k : Fin N, (p k - ((q k : ℝ≥0) : ℝ)) * (g : D → ℝ) (s k) +
            (∑ k : Fin N, ((q k : ℝ≥0) : ℝ) - ∑ k : Fin N, p k) * (g : D → ℝ) (s 0) := by
        have hB' : μ.real B = 1 - ∑ k : Fin N, p k := by linarith
        have s1 : ∑ k : Fin N, (g : D → ℝ) (s k) * p k = ∑ k : Fin N, p k * (g : D → ℝ) (s k) :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
        have s2 : ∑ k : Fin N, (p k - ((q k : ℝ≥0) : ℝ)) * (g : D → ℝ) (s k) =
            ∑ k : Fin N, p k * (g : D → ℝ) (s k) -
              ∑ k : Fin N, ((q k : ℝ≥0) : ℝ) * (g : D → ℝ) (s k) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => sub_mul _ _ _
        rw [hB', s1, s2]
        ring
      rw [e]
      have k1 : |∑ k : Fin N, (p k - ((q k : ℝ≥0) : ℝ)) * (g : D → ℝ) (s k)| ≤
          ∑ k : Fin N, |p k - ((q k : ℝ≥0) : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hgb _)
      have k2 : |(∑ k : Fin N, ((q k : ℝ≥0) : ℝ) - ∑ k : Fin N, p k) * (g : D → ℝ) (s 0)| ≤
          ∑ k : Fin N, |p k - ((q k : ℝ≥0) : ℝ)| := by
        rw [abs_mul, ← Finset.sum_sub_distrib]
        refine (mul_le_of_le_one_right (abs_nonneg _) (hgb _)).trans
          ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
        exact Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
      linarith [abs_add_le (∑ k : Fin N, (p k - ((q k : ℝ≥0) : ℝ)) * (g : D → ℝ) (s k))
        ((∑ k : Fin N, ((q k : ℝ≥0) : ℝ) - ∑ k : Fin N, p k) * (g : D → ℝ) (s 0))]
    calc |∫ x, (g : D → ℝ) x ∂μ - ∫ x, (g : D → ℝ) x ∂ratDiscrete s q|
        ≤ |∫ x, (g : D → ℝ) x ∂μ - ∫ x, h x ∂μ| +
          |∫ x, h x ∂μ - ∫ x, (g : D → ℝ) x ∂ratDiscrete s q| := abs_sub_le _ _ _
      _ ≤ (η + 2 * η) + 2 * η := by
          refine add_le_add (h1.trans (by linarith)) (h4.trans (by linarith))
      _ = 5 * η := by ring
  have : Nonempty (BL1 D) := ⟨⟨fun _ => 0, fun _ => by simp,
    (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩⟩
  calc dBL μ (ratDiscrete s q) ≤ 5 * η := ciSup_le hbound
    _ < ε := by linarith

/-- **Theorem 1.12.4, separability, "if"** (p. 72): if `D` is separable, there is a countable set
of Borel probability measures that is `d_BL`-dense in the set of all Borel probability measures
(hence the latter set is separable for the weak topology, by the metrization part). -/
theorem exists_countable_dense_dBL [TopologicalSpace.SeparableSpace D] :
    ∃ C : Set (Measure D), C.Countable ∧ (∀ ν ∈ C, IsProbabilityMeasure ν) ∧
      ∀ μ : Measure D, IsProbabilityMeasure μ → ∀ ε : ℝ, 0 < ε → ∃ ν ∈ C, dBL μ ν < ε := by
  rcases isEmpty_or_nonempty D with hD | hD
  · refine ⟨∅, countable_empty, fun _ h => h.elim, fun μ hμ ε _ => ?_⟩
    have h1 := hμ.measure_univ
    rw [univ_eq_empty_iff.2 hD, measure_empty] at h1
    exact absurd h1 zero_ne_one
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq D
  have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  refine ⟨{ν | ∃ p : Σ N : ℕ, Fin N → ℚ≥0, ∑ k, (p.2 k : ℝ≥0) ≤ 1 ∧ ν = ratDiscrete s p.2},
    ?_, ?_, ?_⟩
  · refine (countable_range fun p : Σ N : ℕ, Fin N → ℚ≥0 => ratDiscrete s p.2).mono ?_
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact isProbabilityMeasure_ratDiscrete s p.2 hp
  · intro μ hμ ε hε
    obtain ⟨N, q, hq, hlt⟩ := exists_ratDiscrete_dBL_lt hs μ hε
    exact ⟨_, ⟨⟨N, q⟩, hq, rfl⟩, hlt⟩

/-- **Theorem 1.12.4, separability** (p. 72), both directions: `D` is separable if and only if
some countable set of Borel probability measures is `d_BL`-dense in the set of all Borel
probability measures. The book's set is that of the separable Borel laws; here the density
quantifies over all Borel probability laws, so in the direction "dense ⇒ separable" the
hypothesis is stronger than the book's. -/
theorem separableSpace_iff_exists_countable_dense_dBL :
    TopologicalSpace.SeparableSpace D ↔
      ∃ C : Set (Measure D), C.Countable ∧ (∀ ν ∈ C, IsProbabilityMeasure ν) ∧
        ∀ μ : Measure D, IsProbabilityMeasure μ → ∀ ε : ℝ, 0 < ε → ∃ ν ∈ C, dBL μ ν < ε := by
  refine ⟨fun _ => exists_countable_dense_dBL, fun ⟨C, hC, hCP, hdense⟩ => ?_⟩
  refine separableSpace_of_dBL_approx hC fun x ε hε => ?_
  obtain ⟨ν, hν, hlt⟩ := hdense (Measure.dirac x) inferInstance ε hε
  exact ⟨ν, hν, hCP ν hν, by rw [dBL_comm]; exact hlt⟩

end Separability

/-! ### The norm (1.12.5) on signed measures -/

section SignedMeasures

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- The integral `∫ f dL = ∫ f dL⁺ − ∫ f dL⁻` of a function against a finite signed measure, for
the Jordan decomposition `L = L⁺ − L⁻`. -/
noncomputable def signedIntegral (f : D → ℝ) (L : SignedMeasure D) : ℝ :=
  ∫ x, f x ∂L.toJordanDecomposition.posPart - ∫ x, f x ∂L.toJordanDecomposition.negPart

/-- `∫ f dL = ∫ f dP − ∫ f dN` for every representation `L = P − N` by finite measures. -/
theorem signedIntegral_eq_of_eq_sub {f : D → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {L : SignedMeasure D} {P N : Measure D} [IsFiniteMeasure P]
    [IsFiniteMeasure N] (hL : L = P.toSignedMeasure - N.toSignedMeasure) :
    signedIntegral f L = ∫ x, f x ∂P - ∫ x, f x ∂N := by
  set j := L.toJordanDecomposition with hj
  have h1 : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
      P.toSignedMeasure - N.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition L).trans hL
  rw [sub_eq_sub_iff_add_eq_add] at h1
  have h2 : (j.posPart + N).toSignedMeasure = (P + j.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]; exact h1
  have h3 : j.posPart + N = P + j.negPart := Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 h2
  have h4 := congrArg (fun m => ∫ x, f x ∂m) h3
  rw [integral_add_measure (integrable_of_continuous_of_abs_le hf hC)
      (integrable_of_continuous_of_abs_le hf hC),
    integral_add_measure (integrable_of_continuous_of_abs_le hf hC)
      (integrable_of_continuous_of_abs_le hf hC)] at h4
  rw [signedIntegral]
  linarith

theorem signedIntegral_toSignedMeasure {f : D → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (P : Measure D) [IsFiniteMeasure P] :
    signedIntegral f P.toSignedMeasure = ∫ x, f x ∂P := by
  rw [signedIntegral_eq_of_eq_sub hf hC (P := P) (N := 0) (by simp)]
  simp

omit [PseudoMetricSpace D] [OpensMeasurableSpace D] in
theorem eq_toSignedMeasure_sub (L : SignedMeasure D) :
    L = L.toJordanDecomposition.posPart.toSignedMeasure -
      L.toJordanDecomposition.negPart.toSignedMeasure :=
  (SignedMeasure.toSignedMeasure_toJordanDecomposition L).symm

theorem signedIntegral_add {f : D → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (L L' : SignedMeasure D) :
    signedIntegral f (L + L') = signedIntegral f L + signedIntegral f L' := by
  set j := L.toJordanDecomposition
  set j' := L'.toJordanDecomposition
  rw [signedIntegral_eq_of_eq_sub hf hC (P := j.posPart + j'.posPart)
    (N := j.negPart + j'.negPart), integral_add_measure (integrable_of_continuous_of_abs_le hf hC)
      (integrable_of_continuous_of_abs_le hf hC),
    integral_add_measure (integrable_of_continuous_of_abs_le hf hC)
      (integrable_of_continuous_of_abs_le hf hC)]
  · simp only [signedIntegral, j, j']; ring
  · rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    conv_lhs => rw [eq_toSignedMeasure_sub L, eq_toSignedMeasure_sub L']
    abel

omit [PseudoMetricSpace D] [OpensMeasurableSpace D] in
theorem nnreal_smul_signedMeasure (c : ℝ≥0) (L : SignedMeasure D) : c • L = (c : ℝ) • L := by
  ext i hi
  simp [NNReal.smul_def]

theorem signedIntegral_nnreal_smul {f : D → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (c : ℝ≥0) (L : SignedMeasure D) :
    signedIntegral f (c • L) = c * signedIntegral f L := by
  set j := L.toJordanDecomposition
  rw [signedIntegral_eq_of_eq_sub hf hC (P := c • j.posPart) (N := c • j.negPart),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  · simp only [signedIntegral, j, NNReal.smul_def, smul_eq_mul]; ring
  · rw [Measure.toSignedMeasure_smul, Measure.toSignedMeasure_smul]
    conv_lhs => rw [eq_toSignedMeasure_sub L]
    ext i hi
    simp [NNReal.smul_def, mul_sub, hi, j]

theorem signedIntegral_neg {f : D → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (L : SignedMeasure D) : signedIntegral f (-L) = -signedIntegral f L := by
  set j := L.toJordanDecomposition
  rw [signedIntegral_eq_of_eq_sub hf hC (P := j.negPart) (N := j.posPart)]
  · simp only [signedIntegral, j]; ring
  · conv_lhs => rw [eq_toSignedMeasure_sub L]
    abel

theorem signedIntegral_smul {f : D → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (r : ℝ) (L : SignedMeasure D) : signedIntegral f (r • L) = r * signedIntegral f L := by
  rcases le_total 0 r with hr | hr
  · have : r • L = r.toNNReal • L := by
      ext i hi
      simp [NNReal.smul_def, Real.coe_toNNReal _ hr]
    rw [this, signedIntegral_nnreal_smul hf hC, Real.coe_toNNReal _ hr]
  · have : r • L = -((-r).toNNReal • L) := by
      ext i hi
      simp [NNReal.smul_def, Real.coe_toNNReal _ (show 0 ≤ -r by linarith)]
    rw [this, signedIntegral_neg hf hC, signedIntegral_nnreal_smul hf hC,
      Real.coe_toNNReal _ (by linarith)]
    ring

theorem signedIntegral_sub {f : D → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (L L' : SignedMeasure D) :
    signedIntegral f (L - L') = signedIntegral f L - signedIntegral f L' := by
  rw [sub_eq_add_neg, signedIntegral_add hf hC, signedIntegral_neg hf hC, ← sub_eq_add_neg]

omit [OpensMeasurableSpace D] in
theorem abs_signedIntegral_BL1_le {f : D → ℝ} (hf : f ∈ BL1 D) (L : SignedMeasure D) :
    |signedIntegral f L| ≤ L.toJordanDecomposition.posPart.real univ +
      L.toJordanDecomposition.negPart.real univ := by
  have key : ∀ (P : Measure D) [IsFiniteMeasure P], |∫ x, f x ∂P| ≤ P.real univ := by
    intro P _
    have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := 1)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf.1 x)
    rwa [one_mul, Real.norm_eq_abs] at this
  rw [signedIntegral]
  exact (abs_sub _ _).trans (add_le_add (key _) (key _))

/-- **The bounded Lipschitz norm (1.12.5)** (p. 73) on finite signed measures:
`‖L‖_BL = sup_{f ∈ BL₁} |∫ f dL|`. -/
noncomputable def blNorm (L : SignedMeasure D) : ℝ :=
  ⨆ f : BL1 D, |signedIntegral (f : D → ℝ) L|

omit [OpensMeasurableSpace D] in
theorem bddAbove_blNorm (L : SignedMeasure D) :
    BddAbove (range fun f : BL1 D => |signedIntegral (f : D → ℝ) L|) :=
  ⟨_, by rintro _ ⟨f, rfl⟩; exact abs_signedIntegral_BL1_le f.2 L⟩

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
theorem nonempty_BL1 : Nonempty (BL1 D) :=
  ⟨⟨fun _ => 0, fun _ => by simp, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩⟩

omit [OpensMeasurableSpace D] in
theorem abs_signedIntegral_le_blNorm {f : D → ℝ} (hf : f ∈ BL1 D) (L : SignedMeasure D) :
    |signedIntegral f L| ≤ blNorm L :=
  le_ciSup (f := fun f : BL1 D => |signedIntegral (f : D → ℝ) L|) (bddAbove_blNorm L) ⟨f, hf⟩

omit [OpensMeasurableSpace D] in
theorem blNorm_nonneg (L : SignedMeasure D) : 0 ≤ blNorm L :=
  Real.iSup_nonneg fun _ => abs_nonneg _

omit [OpensMeasurableSpace D] in
theorem blNorm_le {L : SignedMeasure D} {c : ℝ} (h : ∀ f ∈ BL1 D, |signedIntegral f L| ≤ c) :
    blNorm L ≤ c :=
  have := nonempty_BL1 (D := D)
  ciSup_le fun f => h f f.2

/-- **(1.12.5)**: the bounded Lipschitz metric is generated by the norm,
`d_BL(L₁, L₂) = ‖L₁ − L₂‖_BL` (p. 73). -/
theorem dBL_eq_blNorm (μ ν : Measure D) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    dBL μ ν = blNorm (μ.toSignedMeasure - ν.toSignedMeasure) := by
  refine iSup_congr fun f => ?_
  rw [signedIntegral_eq_of_eq_sub f.2.2.continuous f.2.1 rfl]

theorem blNorm_add_le (L L' : SignedMeasure D) : blNorm (L + L') ≤ blNorm L + blNorm L' :=
  blNorm_le fun f hf => by
    rw [signedIntegral_add hf.2.continuous hf.1]
    exact (abs_add_le _ _).trans (add_le_add (abs_signedIntegral_le_blNorm hf L)
      (abs_signedIntegral_le_blNorm hf L'))

theorem blNorm_smul (r : ℝ) (L : SignedMeasure D) : blNorm (r • L) = |r| * blNorm L := by
  have : (fun f : BL1 D => |signedIntegral (f : D → ℝ) (r • L)|) =
      fun f : BL1 D => |r| * |signedIntegral (f : D → ℝ) L| := funext fun f => by
    rw [signedIntegral_smul f.2.2.continuous f.2.1, abs_mul]
  rw [blNorm, this, ← Real.mul_iSup_of_nonneg (abs_nonneg r)]
  rfl

omit [PseudoMetricSpace D] [OpensMeasurableSpace D] in
/-- A nonzero finite measure is a positive multiple of a probability measure. -/
theorem exists_smul_isProbabilityMeasure (P : Measure D) [IsFiniteMeasure P] (hP : P ≠ 0) :
    ∃ (c : ℝ≥0) (Q : Measure D), 0 < c ∧ IsProbabilityMeasure Q ∧ P = c • Q := by
  have hne : P univ ≠ 0 := Measure.measure_univ_ne_zero.2 hP
  have htop : P univ ≠ ∞ := measure_ne_top P univ
  set c : ℝ≥0 := (P univ).toNNReal with hc
  have hcpos : 0 < c := ENNReal.toNNReal_pos hne htop
  have hcP : (c : ℝ≥0∞) = P univ := ENNReal.coe_toNNReal htop
  refine ⟨c, c⁻¹ • P, hcpos, ⟨?_⟩, ?_⟩
  · rw [Measure.smul_apply, ← hcP, ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul,
      inv_mul_cancel₀ hcpos.ne', ENNReal.coe_one]
  · rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]

/-- **(1.12.5) is a norm**: `‖L‖_BL = 0` only for `L = 0` (on a Borel space). -/
theorem blNorm_eq_zero_iff [BorelSpace D] (L : SignedMeasure D) : blNorm L = 0 ↔ L = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · set P := L.toJordanDecomposition.posPart
    set N := L.toJordanDecomposition.negPart
    have heq : ∀ f ∈ BL1 D, ∫ x, f x ∂P = ∫ x, f x ∂N := fun f hf => by
      have h1 := abs_signedIntegral_le_blNorm hf L
      rw [h] at h1
      have h2 : signedIntegral f L = 0 := abs_nonpos_iff.1 h1
      rw [signedIntegral] at h2
      linarith
    have h1mem : (fun _ : D => (1 : ℝ)) ∈ BL1 D :=
      ⟨fun _ => by simp, (LipschitzWith.const (1 : ℝ)).weaken zero_le_one⟩
    have hmass : P.real univ = N.real univ := by
      have := heq _ h1mem
      simpa using this
    suffices hPN : P = N by
      rw [eq_toSignedMeasure_sub L]
      change P.toSignedMeasure - N.toSignedMeasure = 0
      rw [Measure.toSignedMeasure_congr hPN, sub_self]
    by_cases hP : P = 0
    · have hN : N.real univ = 0 := by rw [← hmass, hP]; simp
      rw [hP, eq_comm, ← Measure.measure_univ_eq_zero]
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at hN
    · have hN : N ≠ 0 := by
        intro hN
        apply hP
        rw [← Measure.measure_univ_eq_zero]
        have : P.real univ = 0 := by rw [hmass, hN]; simp
        rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)]
          at this
      obtain ⟨c, Q, hc, hQ, hPQ⟩ := exists_smul_isProbabilityMeasure P hP
      obtain ⟨c', Q', hc', hQ', hNQ⟩ := exists_smul_isProbabilityMeasure N hN
      have hcc : c = c' := by
        have h1 : P.real univ = c := by rw [hPQ]; simp [measureReal_def]
        have h2 : N.real univ = c' := by rw [hNQ]; simp [measureReal_def]
        exact_mod_cast h1.symm.trans (hmass.trans h2)
      have hQQ : Q = Q' := by
        refine (dBL_eq_zero_iff Q Q').1 (le_antisymm ?_ (dBL_nonneg _ _))
        have := nonempty_BL1 (D := D)
        refine ciSup_le fun f => ?_
        have h3 := heq f f.2
        rw [hPQ, hNQ, integral_smul_nnreal_measure, integral_smul_nnreal_measure, ← hcc,
          NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul] at h3
        have h4 : ∫ x, (f : D → ℝ) x ∂Q = ∫ x, (f : D → ℝ) x ∂Q' :=
          mul_left_cancel₀ (NNReal.coe_pos.2 hc).ne' h3
        rw [h4, sub_self, abs_zero]
      rw [hPQ, hNQ, hcc, hQQ]
  · rw [h]
    refine le_antisymm (blNorm_le fun f hf => ?_) (blNorm_nonneg _)
    rw [show (0 : SignedMeasure D) = (0 : Measure D).toSignedMeasure from by simp,
      signedIntegral_toSignedMeasure hf.2.continuous hf.1]
    simp

end SignedMeasures

/-! ### Lemma 1.12.6 -/

section DualSpace

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

theorem signedIntegral_dirac {f : D → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (x : D) : signedIntegral f (Measure.dirac x).toSignedMeasure = f x := by
  rw [signedIntegral_toSignedMeasure hf hC, integral_dirac' _ _ hf.stronglyMeasurable]

theorem blNorm_dirac_le (x : D) : blNorm (Measure.dirac x).toSignedMeasure ≤ 1 :=
  blNorm_le fun f hf => by rw [signedIntegral_dirac hf.2.continuous hf.1]; exact hf.1 x

theorem blNorm_dirac_sub_le (x y : D) :
    blNorm ((Measure.dirac x).toSignedMeasure - (Measure.dirac y).toSignedMeasure) ≤
      dist x y :=
  blNorm_le fun f hf => by
    rw [signedIntegral_sub hf.2.continuous hf.1, signedIntegral_dirac hf.2.continuous hf.1,
      signedIntegral_dirac hf.2.continuous hf.1, ← Real.dist_eq]
    have := hf.2.dist_le_mul x y
    rwa [NNReal.coe_one, one_mul] at this

omit [OpensMeasurableSpace D] in
/-- **Lemma 1.12.6, the bound** (p. 73): for every `g` bounded by `B > 0` and `B`-Lipschitz,
`|∫ g dL| ≤ B ‖L‖_BL`; so `L ↦ ∫ g dL` is continuous for `‖·‖_BL`, with norm at most
`‖g‖_∞ ∨ Lip(g)`. -/
theorem abs_signedIntegral_le_mul_blNorm {g : D → ℝ} {B : ℝ} (hB : 0 < B) (hgb : ∀ x, |g x| ≤ B)
    (hgl : ∀ x y, |g x - g y| ≤ B * dist x y) (L : SignedMeasure D) :
    |signedIntegral g L| ≤ B * blNorm L := by
  have hmem : (fun x => B⁻¹ * g x) ∈ BL1 D := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [abs_mul, abs_of_pos (inv_pos.2 hB), inv_mul_le_iff₀ hB, mul_one]; exact hgb x
    · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hB), NNReal.coe_one, one_mul,
        inv_mul_le_iff₀ hB]
      exact hgl x y
  have hgc : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := B.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.coe_toNNReal _ hB.le]; exact hgl x y
  have h1 := abs_signedIntegral_le_blNorm hmem L
  have h2 : signedIntegral (fun x => B⁻¹ * g x) L = B⁻¹ * signedIntegral g L := by
    simp only [signedIntegral, integral_const_mul]; ring
  rw [h2, abs_mul, abs_of_pos (inv_pos.2 hB), inv_mul_le_iff₀ hB] at h1
  exact h1

/-- **Lemma 1.12.6, the representation** (p. 73), for a separable metric space `D` with its
Borel σ-field (the book assumes `D` Polish). Let `Λ` be a linear map on the finite signed
measures with `|Λ L| ≤ C ‖L‖_BL` for some `C ≥ 0`, and `f(x) = Λ(δ_x)`. Then `|f| ≤ C`,
`|f(x) − f(y)| ≤ C d(x, y)`, and `Λ L = ∫ f dL` for every `L`. With
`abs_signedIntegral_le_mul_blNorm` this gives the identification of p. 73 of the dual of
`(M, ‖·‖_BL)` with `BL(D)` (not bundled as a linear isometry). The proof
is the book's: `Λ` and `∫ f d·` agree on finitely discrete measures, and these are `d_BL`-dense
(`exists_ratDiscrete_dBL_lt`). -/
theorem eq_signedIntegral_dirac_of_abs_le_mul_blNorm [TopologicalSpace.SeparableSpace D]
    [BorelSpace D]
    (Λ : SignedMeasure D →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (hΛ : ∀ L, |Λ L| ≤ C * blNorm L) :
    (∀ x, |Λ (Measure.dirac x).toSignedMeasure| ≤ C) ∧
    (∀ x y, |Λ (Measure.dirac x).toSignedMeasure - Λ (Measure.dirac y).toSignedMeasure| ≤
      C * dist x y) ∧
    ∀ L, Λ L = signedIntegral (fun x => Λ (Measure.dirac x).toSignedMeasure) L := by
  set f : D → ℝ := fun x => Λ (Measure.dirac x).toSignedMeasure with hfdef
  have hfb : ∀ x, |f x| ≤ C := fun x =>
    (hΛ _).trans ((mul_le_of_le_one_right hC (blNorm_dirac_le x)))
  have hfl : ∀ x y, |f x - f y| ≤ C * dist x y := fun x y => by
    rw [hfdef]; simp only
    rw [← map_sub]
    exact (hΛ _).trans (mul_le_mul_of_nonneg_left (blNorm_dirac_sub_le x y) hC)
  refine ⟨hfb, hfl, ?_⟩
  have hfc : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.coe_toNNReal _ hC]; exact hfl x y
  -- `Λ` and `∫ f d·` agree on finite measures
  have hsmul_nn : ∀ (c : ℝ≥0) (m : SignedMeasure D), Λ (c • m) = c * Λ m := fun c m => by
    rw [nnreal_smul_signedMeasure, map_smul, smul_eq_mul]
  have hfin_sum : ∀ {N : ℕ} (c : Fin N → ℝ≥0) (s : ℕ → D) (t : Finset (Fin N)),
      Λ (∑ k ∈ t, c k • Measure.dirac (s k)).toSignedMeasure =
        ∫ x, f x ∂(∑ k ∈ t, c k • Measure.dirac (s k)) := by
    intro N c s t
    induction t using Finset.induction_on with
    | empty => simp
    | insert k t hk ih =>
      simp only [Finset.sum_insert hk]
      rw [Measure.toSignedMeasure_add, map_add, ih,
        integral_add_measure (integrable_of_continuous_of_abs_le hfc hfb)
          (integrable_of_continuous_of_abs_le hfc hfb),
        Measure.toSignedMeasure_smul, hsmul_nn, integral_smul_nnreal_measure,
        integral_dirac' _ _ hfc.stronglyMeasurable, NNReal.smul_def, smul_eq_mul]
  have hdisc : ∀ (s : ℕ → D) {N : ℕ} (q : Fin N → ℚ≥0) [IsFiniteMeasure (ratDiscrete s q)],
      Λ (ratDiscrete s q).toSignedMeasure = ∫ x, f x ∂ratDiscrete s q := by
    intro s N q _
    have e : (ratDiscrete s q).toSignedMeasure =
        (∑ k : Fin N, ((q k : ℝ≥0)) • Measure.dirac (s k)).toSignedMeasure +
          (1 - ∑ k : Fin N, (q k : ℝ≥0)) • (Measure.dirac (s 0)).toSignedMeasure := by
      rw [← Measure.toSignedMeasure_smul, ← Measure.toSignedMeasure_add]
      rfl
    rw [e, map_add, hsmul_nn, hfin_sum, ratDiscrete,
      integral_add_measure (integrable_of_continuous_of_abs_le hfc hfb)
        (integrable_of_continuous_of_abs_le hfc hfb), integral_smul_nnreal_measure,
      integral_dirac' _ _ hfc.stronglyMeasurable, NNReal.smul_def, smul_eq_mul]
  have hprob : ∀ (Q : Measure D) [IsProbabilityMeasure Q],
      Λ Q.toSignedMeasure = ∫ x, f x ∂Q := by
    intro Q _
    have hne : Nonempty D := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := Q)
      rw [univ_eq_empty_iff.2 h, measure_empty] at this
      exact zero_ne_one this
    obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq D
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨N, q, hq, hlt⟩ := exists_ratDiscrete_dBL_lt hs Q
      (show 0 < ε / (2 * C + 1) by positivity)
    have : IsProbabilityMeasure (ratDiscrete s q) := isProbabilityMeasure_ratDiscrete s q hq
    have h1 : |Λ Q.toSignedMeasure - Λ (ratDiscrete s q).toSignedMeasure| ≤
        C * (ε / (2 * C + 1)) := by
      rw [← map_sub]
      refine (hΛ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [← dBL_eq_blNorm]; exact hlt.le
    have h2 : |∫ x, f x ∂ratDiscrete s q - ∫ x, f x ∂Q| ≤ (C + 1) * (ε / (2 * C + 1)) := by
      have hB : (0 : ℝ) < C + 1 := by linarith
      have := abs_signedIntegral_le_mul_blNorm hB (fun x => (hfb x).trans (by linarith))
        (fun x y => (hfl x y).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg))
        ((ratDiscrete s q).toSignedMeasure - Q.toSignedMeasure)
      rw [signedIntegral_sub hfc hfb, signedIntegral_toSignedMeasure hfc hfb,
        signedIntegral_toSignedMeasure hfc hfb, ← dBL_eq_blNorm, dBL_comm] at this
      exact this.trans (mul_le_mul_of_nonneg_left hlt.le hB.le)
    rw [Real.dist_eq]
    rw [hdisc s q] at h1
    calc |Λ Q.toSignedMeasure - ∫ x, f x ∂Q|
        ≤ |Λ Q.toSignedMeasure - ∫ x, f x ∂ratDiscrete s q| +
          |∫ x, f x ∂ratDiscrete s q - ∫ x, f x ∂Q| := abs_sub_le _ _ _
      _ ≤ C * (ε / (2 * C + 1)) + (C + 1) * (ε / (2 * C + 1)) := by
          exact add_le_add h1 h2
      _ = ε := by field_simp; ring
  have hfinite : ∀ (P : Measure D) [IsFiniteMeasure P], Λ P.toSignedMeasure = ∫ x, f x ∂P := by
    intro P _
    by_cases hP : P = 0
    · subst hP; simp
    obtain ⟨c, Q, -, hQ, rfl⟩ := exists_smul_isProbabilityMeasure P hP
    rw [Measure.toSignedMeasure_smul, hsmul_nn, hprob Q, integral_smul_nnreal_measure,
      NNReal.smul_def, smul_eq_mul]
  intro L
  conv_lhs => rw [eq_toSignedMeasure_sub L]
  rw [map_sub, hfinite, hfinite, signedIntegral]

end DualSpace

end EmpiricalProcess
