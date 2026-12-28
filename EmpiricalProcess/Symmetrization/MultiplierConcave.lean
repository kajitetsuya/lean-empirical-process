/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Multiplier
import Mathlib.Analysis.Convex.Jensen

/-!
# Multiplier inequalities with a concave Rademacher bound

van der Vaart and Wellner (2023), Lemma 2.9.11 (p. 275, proof p. 276).

Let `Z₁, …, Zₙ` be the processes `Zᵢ(h) = h(Xᵢ)` indexed by a countable class `𝓗` of measurable
functions, with `X₁, …, Xₙ` i.i.d. `P`, and suppose the Rademacher means are bounded by a
concave function: `E‖∑_{i ≤ k} εᵢ Zᵢ‖_𝓗 ≤ ψ(k)` for `k ≤ n` (the book's (2.9.10)). Then for
multipliers `(ξ₁, …, ξₙ)` with an arbitrary joint law `Ξ`, independent of the data and of the
signs,
`E‖∑ εᵢ ξᵢ Zᵢ‖_𝓗 ≤ ∫₀^∞ ψ(∑ᵢ P(|ξᵢ| > t)) dt`.

## Main results

* `signedMean_le_lintegral_radMean`: the layer-cake bound for fixed weights,
  `E‖∑ εᵢ wᵢ Zᵢ‖_𝓗 ≤ ∫₀^∞ E‖∑_{i ≤ #{j : |wⱼ| > t}} εᵢ Zᵢ‖_𝓗 dt` (the Abel summation of the proof
  of Lemma 2.9.1, p. 268).
* `integral_le_of_concaveOn_nat`: Jensen's inequality for a concave function of a bounded
  `ℕ`-valued variable (no continuity needed; the variable takes finitely many values).
* `lintegral_signedMean_le_of_concave`: **Lemma 2.9.11** for Rademacher-signed multipliers with an
  arbitrary joint law (the book's first case, "`(ξ₁, …, ξₙ)` distributed as
  `(ε₁|ξ₁|, …, εₙ|ξₙ|)`", constant `1`).
* `lintegral_weightedMean_le_of_concave_of_symmetric`: i.i.d. symmetric multipliers, constant `1`.
* `lintegral_weightedMean_le_two_mul_of_concave`: i.i.d. centered multipliers with `E|ξ| < ∞`,
  and `P`-integrable members of `𝓗` (hypothesis `hi`), constant `2`.

## Deviations from the book

* The processes are `Zᵢ = δ_{Xᵢ}` on a countable class of measurable functions (the library's
  setting for Lemma 2.9.1), not general i.i.d. processes; they need not be centered.
* `ψ` is assumed concave and nonnegative on `[0, ∞)`; monotonicity is not needed for this form.
* For general (non-symmetric) multipliers the book's constant `2` comes from Lemma 2.3.6 applied
  given `ξ` to the mean-zero processes `ξᵢ Zᵢ`, for arbitrary dependent `ξ`. Here the general
  case is stated for i.i.d. centered multipliers, where the symmetrization of the pairs
  `(ξᵢ, Xᵢ)` (`lintegral_weightedMean_le_two_mul`) gives the same constant `2` without assuming
  `EZᵢ = 0`, but it requires `E|ξ| < ∞`, `E ξ = 0` and `P`-integrable members of `𝓗` (`hi`).
* The book's second statement (independent centered `ξᵢ`, general exchangeable `Zᵢ`, constant
  `4`) is not formalized; as stated it does not hold in general, which is one reason it is left
  out.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓗 : Set (𝒳 → ℝ)}

/-- **The layer-cake bound for fixed weights** (the Abel summation in the proof of Lemma 2.9.1,
p. 268): `E‖∑ᵢ εᵢ wᵢ Zᵢ‖_𝓗 ≤ ∫₀^∞ E‖∑_{i ≤ N(t)} εᵢ Zᵢ‖_𝓗 dt` with `N(t) = #{i : |wᵢ| > t}`. -/
theorem signedMean_le_lintegral_radMean (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    {n : ℕ} (w : Fin n → ℝ) :
    signedMean P 𝓗 w ≤ ∫⁻ t in Ioi 0, radMean P 𝓗 (levelCount w t) := by
  set F : (Fin n → 𝒳 × Bool) → ℝ → ℝ≥0∞ := fun z t =>
    wSup 𝓗 (fun i => if t < |w i| then boolSign (z i).2 else 0) (fun i => (z i).1) with hF
  have hFm : Measurable (Function.uncurry F) :=
    measurable_wSup hc hm (fun i => Measurable.ite
      (measurableSet_lt measurable_snd measurable_const)
      (boolSign_measurable.comp (measurable_snd.comp ((measurable_pi_apply i).comp
        measurable_fst))) measurable_const)
      (fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  have hFt : ∀ t, ∫⁻ z, F z t ∂Measure.pi (fun _ : Fin n => P.prod boolUniform) =
      radMean P 𝓗 (levelCount w t) := by
    intro t
    have := lintegral_biSup_sum_finset (μ := P.prod boolUniform) hc hm
      (c := fun p => boolSign p.2) (y := Prod.fst) (boolSign_measurable.comp measurable_snd)
      measurable_fst (Finset.univ.filter fun i => t < |w i|)
    rw [radMean_eq]
    refine (lintegral_congr fun z => ?_).trans this
    simp only [hF, wSup]
    refine iSup_congr fun h => iSup_congr fun _ => ?_
    rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  calc signedMean P 𝓗 w = signedMean P 𝓗 (fun i => |w i|) := (signedMean_abs hc hm w).symm
    _ ≤ ∫⁻ z, (∫⁻ t in Ioi 0, F z t) ∂Measure.pi (fun _ : Fin n => P.prod boolUniform) :=
        lintegral_mono fun z => wSup_mul_le_lintegral 𝓗 (fun i => |w i|) _
          (fun i => abs_nonneg _) _
    _ = ∫⁻ t in Ioi 0, radMean P 𝓗 (levelCount w t) := by
        rw [lintegral_lintegral_swap hFm.aemeasurable]
        exact lintegral_congr fun t => hFt t

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- The integral of a function of a bounded `ℕ`-valued variable is a finite sum. -/
theorem integral_comp_nat_eq_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {N : Ω → ℕ} (hN : Measurable N) {n : ℕ} (hNn : ∀ ω, N ω ≤ n)
    (F : ℕ → ℝ) :
    ∫ ω, F (N ω) ∂μ = ∑ k ∈ Finset.range (n + 1), μ.real {ω | N ω = k} * F k := by
  have hset : ∀ k, MeasurableSet {ω | N ω = k} := fun k => hN (measurableSet_singleton k)
  have hpt : ∀ ω, F (N ω) =
      ∑ k ∈ Finset.range (n + 1), {ω | N ω = k}.indicator (fun _ => F k) ω := by
    intro ω
    rw [Finset.sum_eq_single (N ω)]
    · simp
    · intro k _ hk
      exact Set.indicator_of_notMem (show ω ∉ {ω | N ω = k} from fun h => hk (Eq.symm h)) _
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hNn ω))) h
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ => (integrable_const (F k)).indicator (hset k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const _ (hset k), smul_eq_mul]

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- **Jensen's inequality for a bounded `ℕ`-valued variable**: for `ψ` concave on `[0, ∞)`,
`E ψ(N) ≤ ψ(E N)`. No continuity of `ψ` is needed, since `N` takes finitely many values. -/
theorem integral_le_of_concaveOn_nat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : Ω → ℕ} (hN : Measurable N) {n : ℕ} (hNn : ∀ ω, N ω ≤ n)
    {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Ici 0) ψ) :
    ∫ ω, ψ (N ω) ∂μ ≤ ψ (∫ ω, (N ω : ℝ) ∂μ) := by
  have h1 := integral_comp_nat_eq_sum μ hN hNn (fun k => ψ k)
  have h2 := integral_comp_nat_eq_sum μ hN hNn (fun k => (k : ℝ))
  have h3 := integral_comp_nat_eq_sum μ hN hNn (fun _ => (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
  rw [h1, h2]
  simp only [← smul_eq_mul]
  exact hψ.le_map_sum (fun k _ => measureReal_nonneg) h3.symm
    (fun k _ => mem_Ici.2 (Nat.cast_nonneg k))

/-- `E #{i : |ξᵢ| > t} = ∑ᵢ P(|ξᵢ| > t)`. -/
theorem integral_levelCount_eq {n : ℕ} (Ξ : Measure (Fin n → ℝ)) [IsFiniteMeasure Ξ] (t : ℝ) :
    ∫ ξ, (levelCount ξ t : ℝ) ∂Ξ = ∑ i, Ξ.real {ξ | t < |ξ i|} := by
  have hset : ∀ i : Fin n, MeasurableSet {ξ : Fin n → ℝ | t < |ξ i|} := fun i =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))
  have hpt : ∀ ξ : Fin n → ℝ, (levelCount ξ t : ℝ) =
      ∑ i, {ξ : Fin n → ℝ | t < |ξ i|}.indicator (fun _ => (1 : ℝ)) ξ := by
    intro ξ
    rw [levelCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t < |ξ i| <;> simp [h, Set.indicator]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hset i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (hset i), smul_eq_mul, mul_one]

/-- **Lemma 2.9.11** (p. 275) **for Rademacher-signed multipliers**: if the Rademacher means
satisfy `E‖∑_{i ≤ k} εᵢ Zᵢ‖_𝓗 ≤ ψ(k)` for `k ≤ n` ((2.9.10)) with `ψ` concave and nonnegative
on `[0, ∞)`, then for multipliers `(ξ₁, …, ξₙ)` with an arbitrary joint law `Ξ` on `ℝⁿ`,
independent of the data and of the signs,
`E‖∑ εᵢ ξᵢ Zᵢ‖_𝓗 ≤ ∫₀^∞ ψ(∑ᵢ P(|ξᵢ| > t)) dt`.
This is the book's first case (`(ξᵢ)` distributed as `(εᵢ |ξᵢ|)`), with constant `1`. Proof as in
the book: the layer-cake bound (`signedMean_le_lintegral_radMean`), (2.9.10), and Jensen's
inequality for `ψ` (`integral_le_of_concaveOn_nat`). -/
theorem lintegral_signedMean_le_of_concave (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    {n : ℕ} (Ξ : Measure (Fin n → ℝ)) [IsProbabilityMeasure Ξ] {ψ : ℝ → ℝ}
    (hψ : ConcaveOn ℝ (Ici 0) ψ) (hψ0 : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (hrad : ∀ k ≤ n, radMean P 𝓗 k ≤ ENNReal.ofReal (ψ k)) :
    ∫⁻ ξ, signedMean P 𝓗 ξ ∂Ξ ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (ψ (∑ i, Ξ.real {ξ | t < |ξ i|})) := by
  have hNm := measurable_levelCount_uncurry (n := n)
  have hRm : Measurable fun p : (Fin n → ℝ) × ℝ => radMean P 𝓗 (levelCount p.1 p.2) :=
    (measurable_from_nat (f := fun k : ℕ => radMean P 𝓗 k)).comp hNm
  have hjensen : ∀ t, ∫⁻ ξ, ENNReal.ofReal (ψ (levelCount ξ t)) ∂Ξ ≤
      ENNReal.ofReal (ψ (∑ i, Ξ.real {ξ | t < |ξ i|})) := by
    intro t
    have hN : Measurable fun ξ : Fin n → ℝ => levelCount ξ t :=
      hNm.comp (measurable_id.prodMk measurable_const)
    have hNn : ∀ ξ : Fin n → ℝ, levelCount ξ t ≤ n := fun ξ =>
      (levelCount_le ξ t).trans (by simp)
    have hψN : Measurable fun ξ : Fin n → ℝ => ψ (levelCount ξ t) :=
      (measurable_from_nat (f := fun k : ℕ => ψ k)).comp hN
    have hint : Integrable (fun ξ : Fin n → ℝ => ψ (levelCount ξ t)) Ξ := by
      refine (integrable_const (∑ k ∈ Finset.range (n + 1), |ψ k|)).mono'
        hψN.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun k : ℕ => |ψ k|) (fun k _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (hNn ξ)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ξ => hψ0 _ (Nat.cast_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← integral_levelCount_eq Ξ t]
    exact integral_le_of_concaveOn_nat Ξ hN hNn hψ
  calc ∫⁻ ξ, signedMean P 𝓗 ξ ∂Ξ
      ≤ ∫⁻ ξ, (∫⁻ t in Ioi 0, radMean P 𝓗 (levelCount ξ t)) ∂Ξ :=
        lintegral_mono fun ξ => signedMean_le_lintegral_radMean hc hm ξ
    _ = ∫⁻ t in Ioi 0, ∫⁻ ξ, radMean P 𝓗 (levelCount ξ t) ∂Ξ :=
        lintegral_lintegral_swap hRm.aemeasurable
    _ ≤ ∫⁻ t in Ioi 0, ∫⁻ ξ, ENNReal.ofReal (ψ (levelCount ξ t)) ∂Ξ :=
        lintegral_mono fun t => lintegral_mono fun ξ =>
          hrad _ ((levelCount_le ξ t).trans (by simp))
    _ ≤ _ := lintegral_mono fun t => hjensen t

/-- **Lemma 2.9.11, symmetric i.i.d. multipliers** (p. 275, the book's first case with
constant `1`): for i.i.d. multipliers with a symmetric law `Q`, independent of the data,
`E‖∑ ξᵢ Zᵢ‖_𝓗 ≤ ∫₀^∞ ψ(n Q(|ξ| > t)) dt` under (2.9.10). -/
theorem lintegral_weightedMean_le_of_concave_of_symmetric (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQs : Q.map Neg.neg = Q) (n : ℕ) {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Ici 0) ψ)
    (hψ0 : ∀ x, 0 ≤ x → 0 ≤ ψ x) (hrad : ∀ k ≤ n, radMean P 𝓗 k ≤ ENNReal.ofReal (ψ k)) :
    ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (ψ (n * Q.real {x | t < |x|})) := by
  rw [lintegral_weightedMean_eq hc hm hQs n]
  refine (lintegral_signedMean_le_of_concave hc hm _ hψ hψ0 hrad).trans_eq ?_
  refine lintegral_congr fun t => ?_
  congr 3
  have hset : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have : ∀ i : Fin n, (Measure.pi fun _ : Fin n => Q).real {ξ | t < |ξ i|} =
      Q.real {x | t < |x|} := fun i => by
    rw [measureReal_def, measureReal_def,
      ← (measurePreserving_eval (fun _ : Fin n => Q) i).measure_preimage hset.nullMeasurableSet]
    rfl
  simp [this]

/-- **Lemma 2.9.11, centered i.i.d. multipliers** (p. 275, constant `2`): for i.i.d. multipliers
with `E|ξ| < ∞` and `E ξ = 0`, independent of the data, and a class of `P`-integrable functions,
`E‖∑ ξᵢ Zᵢ‖_𝓗 ≤ 2 ∫₀^∞ ψ(n Q(|ξ| > t)) dt` under (2.9.10). The factor `2` comes from the
symmetrization of the pairs `(ξᵢ, Xᵢ)` (`lintegral_weightedMean_le_two_mul`), in place of the
book's Lemma 2.3.6 for mean-zero `Zᵢ`. -/
theorem lintegral_weightedMean_le_two_mul_of_concave (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (hi : ∀ h ∈ 𝓗, Integrable h P) {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hQ : Integrable id Q) (hQ0 : ∫ x, x ∂Q = 0) (n : ℕ)
    {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Ici 0) ψ) (hψ0 : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (hrad : ∀ k ≤ n, radMean P 𝓗 k ≤ ENNReal.ofReal (ψ k)) :
    ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ≤
      2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (ψ (n * Q.real {x | t < |x|})) := by
  refine (lintegral_weightedMean_le_two_mul hc hm hi Q hQ hQ0 n).trans ?_
  refine mul_le_mul_right
    ((lintegral_signedMean_le_of_concave hc hm _ hψ hψ0 hrad).trans_eq ?_) 2
  refine lintegral_congr fun t => ?_
  congr 3
  have hset : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have : ∀ i : Fin n, (Measure.pi fun _ : Fin n => Q).real {ξ | t < |ξ i|} =
      Q.real {x | t < |x|} := fun i => by
    rw [measureReal_def, measureReal_def,
      ← (measurePreserving_eval (fun _ : Fin n => Q) i).measure_preimage hset.nullMeasurableSet]
    rfl
  simp [this]

end EmpiricalProcess
