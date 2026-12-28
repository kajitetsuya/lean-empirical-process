/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.DonskerMoments
import EmpiricalProcess.Statistics.TwoSample
import EmpiricalProcess.Donsker.LipschitzPointwise

/-!
# The Kac empirical process

van der Vaart and Wellner (2023), §3.6.2, pp. 489–491.

Let `X₁, X₂, …` be i.i.d. with law `P` (the coordinates of `(𝒳^∞, P^∞)`) and let `Nₙ ~ Po(n)`
be independent of them (the second coordinate of `(𝒳^∞, P^∞) × (ℕ, Po(n))`). For i.i.d.
zero-mean processes `Zᵢ = Z(Xᵢ)` indexed by a set `T` write `Sₖ = Z₁ + ⋯ + Zₖ`, and for a class
`𝓕` write `𝔾ₖ = k^{−1/2} ∑_{i<k} (δ_{Xᵢ} − P)` (with `𝔾₀ = 0`). The Kac process is
`𝐙ₙ = n^{−1/2}(𝐍ₙ − nP)` with `𝐍ₙ = ∑_{i<Nₙ} δ_{Xᵢ}`. Outer probabilities are measures of
arbitrary sets; sup-norms are taken in `[0, ∞]`, so no measurability of suprema is assumed.

## Main results

* `measure_lt_poissonPartialSum_normalize_le`: the normalization step
  `‖𝔾_{Nₙ} − 𝔾'ₙ‖ = O_P(n^{−1/2})`, `𝔾'ₙ = n^{−1/2} S_{Nₙ}`, in explicit form: if
  `E*‖S_m‖_T ≤ C √m` for all `m`, then `P*(‖Nₙ^{−1/2} S_{Nₙ} − n^{−1/2} S_{Nₙ}‖_T > K n^{−1/2})
  ≤ C / K`.
* `measure_lt_randomNormalizedSum_sub_le`, `measure_lt_randomEmpProc_sub_le`: the rate statement
  of **Theorem 3.6.6** as stated, `‖𝔾_{Nₙ} − 𝔾ₙ‖*_𝓕 = O_P(n^{−1/4})`:
  `P*(‖𝔾_{Nₙ} − 𝔾ₙ‖_𝓕 > 2K n^{−1/4}) ≤ M⁻² + C √M / K + C / K` for `n ≥ 1` and `M, K > 0`.
  Discharged for `IsDonskerL2` classes (`IsDonskerL2.exists_measure_lt_randomEmpProc_sub_le`)
  and for countable VC-subgraph classes
  (`exists_measure_lt_randomEmpProc_sub_le_of_vcSubgraph`).
* `weakConv_poisson_standardized`: the central limit theorem `n^{−1/2}(Nₙ − n) ⇝ N(0, 1)` for
  `Nₙ ~ Po(n)` (used without proof on p. 490), from the classical central limit theorem and
  `map_sum_pi_poissonMeasure`. Supporting: `integral_poisson_id`, `variance_poisson_id`,
  `memLp_poisson_id`, `integral_poisson_sub_sq`, and `weakConv_of_map_eq` (weak convergence of
  measurable maps depends only on their laws).
* `kacProcLInf` (with `kacProcLInf_apply`, `meanLInfOf`): the Kac process in `ℓ^∞(𝓕)` under
  pointwise finiteness and `‖P‖_𝓕 < ∞`; `empProcLInfOf_add_sub_kacProcLInf_apply`: the
  decomposition `𝐙ₙ = 𝔾ₙ + n^{−1/2}(Nₙ − n) P + n^{−1/2}(S_{Nₙ} − Sₙ)`, a rearrangement of the
  representation on p. 490.
* `exists_weakConv_kacProcLInf`: **Theorem 3.6.6, "Donsker ⇒ Kac"** with the limit of p. 490:
  if `𝔾ₙ ⇝ ν` (tight) in `ℓ^∞(𝓕)` and `E*‖S_m‖_𝓕 ≤ C √m`, then `𝐙ₙ` converges weakly to a
  tight law whose marginals are those of `𝔾 + ξ P` for independent `𝔾 ∼ ν`, `ξ ∼ N(0, 1)`.
  `IsDonskerL2.kac_weakConv`: the same for `IsDonskerL2` classes that are pointwise measurable
  with an integrable envelope `G` such that `t² P(G > t) → 0`; the mean bound is then derived.
  The book derives that envelope condition from the Donsker property (Corollary 2.3.13,
  p. 179); here it is a hypothesis, discharged by `IsDonskerL2.kac_weakConv_of_integrable`
  (`EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`), without the envelope tail condition
  (pointwise measurability and an integrable envelope are still assumed). An `example` applies
  the theorem to all upper half-line indicators on `ℝ`.
* `tendsto_measure_lt_sqrt_of_rate`: turns the explicit rate bound into convergence in outer
  probability at the scale `√n`.

## Deviations and conventions (the library's own)

* As in `Statistics/Poissonization.lean`, the Donsker property enters the rate through the mean
  bound `E*‖S_m‖ ≤ C √m` (hypothesis `hC`), which the book obtains from Lemma 2.3.11
  (p. 178). For `IsDonskerL2` classes it is derived
  (`IsDonskerL2.exists_piSumOuterMean_centered_le`) under two assumptions: the class is pointwise
  measurable, and it has an integrable envelope with `t² P(G > t) → 0`. The book obtains this
  envelope condition from the Donsker property (Corollary 2.3.13, p. 179); so does
  `IsDonskerL2.exists_envelope_tendsto_sq_mul_measure_lt`.
* The book derives "Donsker ⇒ Kac" from Theorem 3.6.4 (`𝔾_{Nₙ} − 𝔾ₙ → 0`) and the
  representation `𝐙ₙ = √(Nₙ/n) 𝔾_{Nₙ} + √n(Nₙ/n − 1)P` (p. 490). Here the remainder
  `𝐙ₙ − 𝔾ₙ − n^{−1/2}(Nₙ − n)P = n^{−1/2}(S_{Nₙ} − Sₙ)` is controlled directly by the rate
  estimate, and the joint convergence of the independent pair `(𝔾ₙ, n^{−1/2}(Nₙ − n))` is
  `exists_weakConv_add_prod`. The limit is identified through its finite-dimensional marginals
  (a tight law on `ℓ^∞(𝓕)` is determined by them, Lemma 1.5.3); that it is a Brownian motion
  with covariance `Pfg` (p. 490) is in `EmpiricalProcess.Statistics.KacProcessCovariance`.
* The threshold in the rate is `2K n^{−1/4}`, the sum of the two pieces; the book's `O_P` form
  follows by letting `M, K → ∞`.

## Related files

* The converse "Kac ⇒ Donsker" of Theorem 3.6.6 and the equivalence, for pointwise measurable
  classes with an integrable envelope, are in
  `EmpiricalProcess.Statistics.KacDonskerConverse` (`IsKac.isDonsker`, `isKac_iff_isDonsker`),
  through the identity in law of the Kac sum with a sum of i.i.d. Poisson processes (p. 490)
  and the uniform mean bound of Lemma 2.3.11 for these processes. "Kac ⇒ Donsker" in the
  book's generality (measurable members, finite envelope, `‖P‖_𝓕 < ∞`) remains open.
* The covariance identification `E 𝐙(f) 𝐙(g) = Pfg` of the Kac limit is in
  `EmpiricalProcess.Statistics.KacProcessCovariance`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Finset Topology
open scoped ENNReal NNReal

/-! ### Poisson moments -/

section PoissonSecondMoment

/-- `k ↦ (k − r)²` is `Po(r)`-integrable with integral `r`. -/
theorem integrable_poisson_sub_sq (r : ℝ≥0) :
    Integrable (fun k : ℕ => ((k : ℝ) - r) ^ 2) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (hasSum_poisson_mul_sub_sq r).summable.congr fun k => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]

theorem integral_poisson_sub_sq (r : ℝ≥0) :
    ∫ k, ((k : ℝ) - r) ^ 2 ∂poissonMeasure r = r := by
  rw [integral_poissonMeasure]
  simpa [smul_eq_mul] using (hasSum_poisson_mul_sub_sq r).tsum_eq

end PoissonSecondMoment

/-! ### The normalization step `‖𝔾'ₙ − 𝔾_{Nₙ}‖ = O_P(n^{−1/2})` -/

section Normalization

/-- The elementary bound behind the normalization step: for `n ≥ 1` and `k ∈ ℕ`,
`|k^{−1/2} − n^{−1/2}| √k ≤ ((k − n)² + n) / (2 n √n)`. -/
theorem abs_inv_sqrt_sub_mul_sqrt_le (k : ℕ) {n : ℕ} (hn : 0 < n) :
    |(Real.sqrt k)⁻¹ - (Real.sqrt n)⁻¹| * Real.sqrt k ≤
      (((k : ℝ) - n) ^ 2 + n) / (2 * n * Real.sqrt n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set s := Real.sqrt n with hs
  set t := Real.sqrt k with ht
  have hs0 : 0 < s := Real.sqrt_pos.2 hn'
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hss : (n : ℝ) = s ^ 2 := (Real.sq_sqrt hn'.le).symm
  have htt : (k : ℝ) = t ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg k)).symm
  have hden : 0 < 2 * (n : ℝ) * s := by positivity
  rw [le_div_iff₀ hden]
  rcases ht0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, zero_mul]
    positivity
  · have hL : |t⁻¹ - s⁻¹| * t = |s - t| / s := by
      rw [show t⁻¹ - s⁻¹ = (s - t) / (s * t) by field_simp, abs_div,
        abs_of_pos (mul_pos hs0 h0)]
      field_simp
    rw [hL, hss, htt]
    have key : 2 * s ^ 2 * |s - t| ≤ (t ^ 2 - s ^ 2) ^ 2 + s ^ 2 := by
      have h1 : (t ^ 2 - s ^ 2) ^ 2 = (t - s) ^ 2 * (t + s) ^ 2 := by ring
      have h2 : s ^ 2 ≤ (t + s) ^ 2 := by nlinarith
      have h3 : (s - t) ^ 2 = |s - t| ^ 2 := (sq_abs _).symm
      have h4 : 0 ≤ (|s - t| - 1) ^ 2 := sq_nonneg _
      have h5 : (t - s) ^ 2 * s ^ 2 ≤ (t - s) ^ 2 * (t + s) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have h6 : (t - s) ^ 2 = (s - t) ^ 2 := by ring
      nlinarith [sq_nonneg s]
    calc |s - t| / s * (2 * s ^ 2 * s) = 2 * s ^ 2 * |s - t| := by field_simp
      _ ≤ (t ^ 2 - s ^ 2) ^ 2 + s ^ 2 := key

variable {𝒳 T E : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : Measure 𝒳) [IsProbabilityMeasure P] (Z : 𝒳 → T → E)

/-- `‖(a − b) • x‖_T = |a − b| ‖x‖_T` for the sup-norm in `[0, ∞]`. -/
theorem iSup_enorm_smul_sub_smul (a b : ℝ) (x : T → E) :
    (⨆ t, ‖a • x t - b • x t‖ₑ) = ENNReal.ofReal |a - b| * ⨆ t, ‖x t‖ₑ := by
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun t => ?_
  rw [← sub_smul, eNorm_smul, Real.eNorm_eq_ofReal_abs]

/-- **The normalization step of Theorem 3.6.6** (p. 491, the last sentence of the first part
of the proof:
`‖𝔾'ₙ − 𝔾_{Nₙ}‖*_𝓕 = O_P(n^{−1/2})`), explicit form for general zero-mean i.i.d. processes:
if `E*‖S_m‖ ≤ C √m` for all `m`, then on `(𝒳^∞, P^∞) × (ℕ, Po(n))`, for `n ≥ 1` and `K > 0`,
`P*(‖Nₙ^{−1/2} S_{Nₙ} − n^{−1/2} S_{Nₙ}‖_T > K n^{−1/2}) ≤ C / K`. Here
`Nₙ^{−1/2} S_{Nₙ}` is `𝔾_{Nₙ}` (with `𝔾₀ = 0`) and `n^{−1/2} S_{Nₙ}` is `𝔾'ₙ`. The book
states the rate without proof; the argument here conditions on `Nₙ = k`, uses
`|k^{−1/2} − n^{−1/2}| √k ≤ ((k − n)² + n)/(2n√n)` and `E(Nₙ − n)² = n`. No zero-mean or
integrability hypothesis on `Z` is needed beyond the mean bound. -/
theorem measure_lt_poissonPartialSum_normalize_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, piSumOuterMean P Z (Fin m) ≤ ENNReal.ofReal (C * Real.sqrt m))
    {n : ℕ} (hn : 0 < n) {K : ℝ} (hK : 0 < K) :
    ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (K / Real.sqrt n) <
          ⨆ t, ‖(Real.sqrt p.2)⁻¹ • ∑ i ∈ range p.2, Z (p.1 i) t -
            (Real.sqrt n)⁻¹ • ∑ i ∈ range p.2, Z (p.1 i) t‖ₑ} ≤
      ENNReal.ofReal (C / K) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hc : ENNReal.ofReal (K / Real.sqrt n) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  set g : ℕ → ℝ := fun k => C * ((((k : ℝ) - n) ^ 2 + n) / (2 * n * Real.sqrt n)) with hg
  have hgi : Integrable g (poissonMeasure n) := by
    have := ((integrable_poisson_sub_sq (n : ℝ≥0)).add (integrable_const (n : ℝ))).div_const
      (2 * n * Real.sqrt n) |>.const_mul C
    simpa [hg, NNReal.coe_natCast] using this
  have hgint : ∫ k, g k ∂poissonMeasure n = C / Real.sqrt n := by
    have h2 := integral_poisson_sub_sq (n : ℝ≥0)
    simp only [NNReal.coe_natCast] at h2
    simp only [hg, integral_const_mul, integral_div]
    rw [integral_add (by simpa [NNReal.coe_natCast] using integrable_poisson_sub_sq (n : ℝ≥0))
      (integrable_const _), h2, integral_const, probReal_univ, one_smul]
    field_simp
    ring
  have hpt : ∀ k : ℕ, outerLIntegral (canonLaw P) (fun ω => ⨆ t,
      ‖(Real.sqrt k)⁻¹ • ∑ i ∈ range k, Z (ω i) t -
        (Real.sqrt n)⁻¹ • ∑ i ∈ range k, Z (ω i) t‖ₑ) ≤ ENNReal.ofReal (g k) := by
    intro k
    simp_rw [iSup_enorm_smul_sub_smul]
    refine (outerLIntegral_const_mul_le _ _).trans ?_
    rw [show (fun ω : ℕ → 𝒳 => ⨆ t, ‖∑ i ∈ range k, Z (ω i) t‖ₑ) = seqPartialSumSup Z k from rfl,
      outerLIntegral_seqPartialSumSup]
    refine (mul_le_mul_of_nonneg_left (hC k) (zero_le)).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |(Real.sqrt k)⁻¹ - (Real.sqrt n)⁻¹| * (C * Real.sqrt k)
        = C * (|(Real.sqrt k)⁻¹ - (Real.sqrt n)⁻¹| * Real.sqrt k) := by ring
      _ ≤ g k := mul_le_mul_of_nonneg_left (abs_inv_sqrt_sub_mul_sqrt_le k hn) hC0
  refine (measure_lt_le_outerLIntegral_div _ _ hc ENNReal.ofReal_ne_top).trans ?_
  rw [outerLIntegral_prod_eq_lintegral_of_countable]
  refine (ENNReal.div_le_div_right (lintegral_mono hpt) _).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun k => by
      simp only [hg]; positivity), hgint, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- `n^{1/4} ≤ n^{1/2}` for `n ≥ 1` (written `√√n ≤ √n`). -/
theorem sqrt_sqrt_le_sqrt {n : ℕ} (hn : 0 < n) : Real.sqrt (Real.sqrt n) ≤ Real.sqrt n := by
  have h1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  calc Real.sqrt (Real.sqrt n) ≤ Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 h1)
    _ = Real.sqrt n := Real.mul_self_sqrt (Real.sqrt_nonneg _)

variable [CompleteSpace E]

/-- **Theorem 3.6.6, rate statement** (p. 491): `‖𝔾_{Nₙ} − 𝔾ₙ‖* = O_P(n^{−1/4})`, explicit
form for general zero-mean i.i.d. processes. If `E*‖S_m‖ ≤ C √m` for all `m`, then on
`(𝒳^∞, P^∞) × (ℕ, Po(n))`, for `n ≥ 1` and `M, K > 0`,
`P*(‖Nₙ^{−1/2} S_{Nₙ} − n^{−1/2} Sₙ‖_T > 2K n^{−1/4}) ≤ M⁻² + C √M / K + C / K`.
This combines the estimate `‖𝔾'ₙ − 𝔾ₙ‖ = O_P(n^{−1/4})` (`measure_lt_poissonPartialSum_sub_le`)
with the normalization step `‖𝔾_{Nₙ} − 𝔾'ₙ‖ = O_P(n^{−1/2})`
(`measure_lt_poissonPartialSum_normalize_le`), as in the last sentence of the book's proof
of the rate. -/
theorem measure_lt_randomNormalizedSum_sub_le (hZi : ∀ t, Integrable (fun x => Z x t) P)
    (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, piSumOuterMean P Z (Fin m) ≤ ENNReal.ofReal (C * Real.sqrt m))
    {n : ℕ} (hn : 0 < n) {M K : ℝ} (hM : 0 < M) (hK : 0 < K) :
    ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (2 * K / Real.sqrt (Real.sqrt n)) <
          ⨆ t, ‖(Real.sqrt p.2)⁻¹ • ∑ i ∈ range p.2, Z (p.1 i) t -
            (Real.sqrt n)⁻¹ • ∑ i ∈ range n, Z (p.1 i) t‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) +
        ENNReal.ofReal (C / K) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hq : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.2 hs
  have hqq : Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = Real.sqrt n :=
    Real.mul_self_sqrt hs.le
  have hKle : K / Real.sqrt n ≤ K / Real.sqrt (Real.sqrt n) :=
    div_le_div_of_nonneg_left hK.le hq (sqrt_sqrt_le_sqrt hn)
  set A₁ := {p : (ℕ → 𝒳) × ℕ | ENNReal.ofReal (K / Real.sqrt n) <
    ⨆ t, ‖(Real.sqrt p.2)⁻¹ • ∑ i ∈ range p.2, Z (p.1 i) t -
      (Real.sqrt n)⁻¹ • ∑ i ∈ range p.2, Z (p.1 i) t‖ₑ}
  set A₂ := {p : (ℕ → 𝒳) × ℕ | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) <
    ⨆ t, ‖∑ i ∈ range p.2, Z (p.1 i) t - ∑ i ∈ range n, Z (p.1 i) t‖ₑ}
  have hsub : {p : (ℕ → 𝒳) × ℕ | ENNReal.ofReal (2 * K / Real.sqrt (Real.sqrt n)) <
      ⨆ t, ‖(Real.sqrt p.2)⁻¹ • ∑ i ∈ range p.2, Z (p.1 i) t -
        (Real.sqrt n)⁻¹ • ∑ i ∈ range n, Z (p.1 i) t‖ₑ} ⊆ A₂ ∪ A₁ := by
    intro p hp
    by_contra hcon
    simp only [A₁, A₂, mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨h2, h1⟩ := hcon
    simp only [mem_ofPred_eq] at hp
    refine (not_lt.2 ?_) hp
    refine iSup_le fun t => ?_
    set a := ∑ i ∈ range p.2, Z (p.1 i) t
    set b := ∑ i ∈ range n, Z (p.1 i) t
    have e : (Real.sqrt p.2)⁻¹ • a - (Real.sqrt n)⁻¹ • b =
        ((Real.sqrt p.2)⁻¹ • a - (Real.sqrt n)⁻¹ • a) + (Real.sqrt n)⁻¹ • (a - b) := by
      rw [smul_sub]; abel
    rw [e]
    refine (eNorm_add_le _ _).trans ?_
    have ha : ‖(Real.sqrt p.2)⁻¹ • a - (Real.sqrt n)⁻¹ • a‖ₑ ≤
        ENNReal.ofReal (K / Real.sqrt (Real.sqrt n)) :=
      ((le_iSup (fun t => ‖(Real.sqrt p.2)⁻¹ • ∑ i ∈ range p.2, Z (p.1 i) t -
        (Real.sqrt n)⁻¹ • ∑ i ∈ range p.2, Z (p.1 i) t‖ₑ) t).trans h1).trans
        (ENNReal.ofReal_le_ofReal hKle)
    have hb : ‖(Real.sqrt n)⁻¹ • (a - b)‖ₑ ≤ ENNReal.ofReal (K / Real.sqrt (Real.sqrt n)) := by
      rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hs)]
      calc ENNReal.ofReal (Real.sqrt n)⁻¹ * ‖a - b‖ₑ
          ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left ((le_iSup (fun t =>
              ‖∑ i ∈ range p.2, Z (p.1 i) t - ∑ i ∈ range n, Z (p.1 i) t‖ₑ) t).trans h2) zero_le
        _ = ENNReal.ofReal (K / Real.sqrt (Real.sqrt n)) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
            congr 1
            rw [inv_mul_eq_div, div_eq_div_iff hs.ne' hq.ne', mul_assoc, hqq]
    refine (add_le_add ha hb).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact measure_lt_poissonPartialSum_sub_le P Z hZi hZ0 hC0 hC hn hM hK
  · exact measure_lt_poissonPartialSum_normalize_le P Z hC0 hC hn hK

end Normalization

section EmpiricalKacRate

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Theorem 3.6.6, rate statement, for the empirical process** (p. 491):
`‖𝔾_{Nₙ} − 𝔾ₙ‖*_𝓕 = O_P(n^{−1/4})` for `Nₙ ~ Po(n)` independent of the data. If
`E*‖∑_{i<m} (δ_{Xᵢ} − P)‖_𝓕 ≤ C √m` for all `m`, then for `n ≥ 1` and `M, K > 0`,
`P*(‖𝔾_{Nₙ} − 𝔾ₙ‖_𝓕 > 2K n^{−1/4}) ≤ M⁻² + C √M / K + C / K`, where
`𝔾_k = k^{−1/2} ∑_{i<k} (δ_{Xᵢ} − P)` (and `𝔾₀ = 0`). -/
theorem measure_lt_randomEmpProc_sub_le (h𝓕 : ∀ f ∈ 𝓕, Integrable f P) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, piSumOuterMean P
      (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m))
    {n : ℕ} (hn : 0 < n) {M K : ℝ} (hM : 0 < M) (hK : 0 < K) :
    ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (2 * K / Real.sqrt (Real.sqrt n)) <
          ⨆ f : 𝓕, ‖(Real.sqrt p.2)⁻¹ *
              ∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
            (Real.sqrt n)⁻¹ * ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) +
        ENNReal.ofReal (C / K) :=
  measure_lt_randomNormalizedSum_sub_le P _ (integrable_centered_of_mem P h𝓕)
    (integral_centered_of_mem P h𝓕) hC0 hC hn hM hK

/-- **Theorem 3.6.6, rate statement, for `IsDonskerL2` classes** (p. 491): under the hypotheses
of `IsDonskerL2.exists_piSumOuterMean_centered_le` (a pointwise measurable `L₂(P)`-Donsker class
with an integrable envelope `G`, `t² P(G > t) → 0`), there is `C ≥ 0` such that for all `n ≥ 1`
and `M, K > 0`, `P*(‖𝔾_{Nₙ} − 𝔾ₙ‖_𝓕 > 2K n^{−1/4}) ≤ M⁻² + C √M / K + C / K`. -/
theorem IsDonskerL2.exists_measure_lt_randomEmpProc_sub_le (hD : IsDonskerL2 P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGt : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < ENNReal.ofReal (G z)})
      atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (2 * K / Real.sqrt (Real.sqrt n)) <
          ⨆ f : 𝓕, ‖(Real.sqrt p.2)⁻¹ *
              ∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
            (Real.sqrt n)⁻¹ * ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) +
        ENNReal.ofReal (C / K) := by
  obtain ⟨C, hC0, hC⟩ := hD.exists_piSumOuterMean_centered_le hpm hGi hG hGt
  have hi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hGi.mono' (hpm.1 f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f hf z)
  exact ⟨C, hC0, fun n hn M K hM hK => measure_lt_randomEmpProc_sub_le P hi hC0 hC hn hM hK⟩

/-- **Theorem 3.6.6, rate statement, for countable VC-subgraph classes** (p. 491): with a
measurable square-integrable envelope (members are then integrable), there is `C ≥ 0`
such that for all `n ≥ 1` and `M, K > 0`,
`P*(‖𝔾_{Nₙ} − 𝔾ₙ‖_𝓕 > 2K n^{−1/4}) ≤ M⁻² + C √M / K + C / K`. -/
theorem exists_measure_lt_randomEmpProc_sub_le_of_vcSubgraph (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (hVC : IsVCSubgraph 𝓕) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (2 * K / Real.sqrt (Real.sqrt n)) <
          ⨆ f : 𝓕, ‖(Real.sqrt p.2)⁻¹ *
              ∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
            (Real.sqrt n)⁻¹ * ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) +
        ENNReal.ofReal (C / K) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_piSumOuterMean_centered_le_of_vcSubgraph P h𝓕c h𝓕m hVC hFm hF0 hF hF2
  have h𝓕i : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    (hF2.integrable one_le_two).mono' (h𝓕m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hF f hf z)
  exact ⟨C, hC0, fun n hn M K hM hK => measure_lt_randomEmpProc_sub_le P h𝓕i hC0 hC hn hM hK⟩

end EmpiricalKacRate

/-! ### The central limit theorem for the Poisson law -/

section PoissonCLT

/-- `∫ k dPo(r) = r`. -/
theorem integral_poisson_id (r : ℝ≥0) : ∫ k, (k : ℝ) ∂poissonMeasure r = r := by
  rw [integral_poissonMeasure]
  simpa [smul_eq_mul] using (hasSum_poisson_mul_self r).tsum_eq

/-- `Var(Po(r)) = r`. -/
theorem variance_poisson_id (r : ℝ≥0) : Var[fun k : ℕ => (k : ℝ); poissonMeasure r] = r := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable, integral_poisson_id]
  exact integral_poisson_sub_sq r

/-- `k ↦ k` is in `L₂(Po(r))`. -/
theorem memLp_poisson_id (r : ℝ≥0) : MemLp (fun k : ℕ => (k : ℝ)) 2 (poissonMeasure r) := by
  have h : MemLp (fun k : ℕ => (k : ℝ) - r) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
      (integrable_poisson_sub_sq r)
  convert h.add (memLp_const (r : ℝ)) using 1
  funext k
  simp

/-- Weak convergence depends only on the laws of measurable maps: if `Xα` on `(Ωα, μα)` and
`X'α` on `(Ω'α, μ'α)` are measurable with the same laws, then `X'α ⇝ L` gives `Xα ⇝ L`. -/
theorem weakConv_of_map_eq {ι : Type*} {l : Filter ι} {Ω Ω' : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ω' i)] {μ : ∀ i, Measure (Ω i)}
    {μ' : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (μ' i)] {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {X' : ∀ i, Ω' i → D}
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hlaw : ∀ i, (μ i).map (X i) = (μ' i).map (X' i)) {L : Measure D}
    (h : WeakConv μ' X' l L) : WeakConv μ X l L := by
  intro f
  refine (h f).congr fun i => ?_
  rw [outerExp_comp_eq_integral_map (hX' i), outerExp_comp_eq_integral_map (hX i), hlaw i]

/-- **Central limit theorem for the Poisson law** (used without proof in §3.6.2, p. 490, for
`√n (Nₙ/n − 1) ⇝ N(0, 1)`): under `Nₙ ~ Po(n)`, `n^{−1/2}(Nₙ − n) ⇝ N(0, 1)`. The proof writes
`Po(n)` as the law of a sum of `n` i.i.d. `Po(1)` variables (`map_sum_pi_poissonMeasure`) and
applies the classical central limit theorem. -/
theorem weakConv_poisson_standardized :
    WeakConv (fun n : ℕ => poissonMeasure (n : ℝ≥0))
      (fun n (k : ℕ) => (Real.sqrt n)⁻¹ * ((k : ℝ) - n)) atTop (gaussianReal 0 1) := by
  set Q : Measure (ℕ → ℕ) := canonLaw (poissonMeasure 1)
  set Y : ℕ → (ℕ → ℕ) → ℝ := fun k ω => (ω k : ℝ)
  have hcast : Measurable fun k : ℕ => (k : ℝ) := measurable_of_countable _
  have hY2 : MemLp (Y 0) 2 Q := by
    have : MemLp (fun k : ℕ => (k : ℝ)) 2 (Q.map (canonSample 0)) := by
      rw [map_canonSample]; exact memLp_poisson_id 1
    exact this.comp_of_map (measurable_canonSample 0).aemeasurable
  have hind : iIndepFun Y Q :=
    (iIndepFun_canonSample (poissonMeasure 1)).comp (fun _ k => (k : ℝ)) (fun _ => hcast)
  have hid : ∀ k, IdentDistrib (Y k) (Y 0) Q Q := fun k =>
    (identDistrib_canonSample (poissonMeasure 1) k).comp hcast
  have hvar : Var[Y 0; Q] = 1 := by
    have := variance_map (μ := Q) (Y := canonSample 0) hcast.aemeasurable
      (measurable_canonSample 0).aemeasurable
    rw [map_canonSample, variance_poisson_id] at this
    rw [← NNReal.coe_one, this]
    rfl
  have hmean : Q[Y 0] = 1 := by
    have := integral_map (μ := Q) (measurable_canonSample 0).aemeasurable
      hcast.aestronglyMeasurable
    rw [map_canonSample, integral_poisson_id] at this
    rw [show Y 0 = fun ω => ((canonSample 0 ω : ℕ) : ℝ) from rfl, ← this]
    simp
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := id)
    (P' := gaussianReal 0 Var[Y 0; Q].toNNReal) HasLaw.id hY2 hind hid
  rw [hvar, hmean] at hclt
  have hmeas : ∀ n : ℕ, Measurable fun ω : ℕ → ℕ =>
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * 1) := fun n =>
    ((Finset.measurable_sum _ fun k _ => hcast.comp (measurable_pi_apply k)).sub_const
      _).const_mul _
  have hw := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => Q) hmeas
    measurable_id).2 hclt
  rw [Measure.map_id] at hw
  simp only [Real.toNNReal_one] at hw
  refine weakConv_of_map_eq (fun _ => measurable_of_countable _) hmeas (fun n => ?_) hw
  -- the law of `n^{−1/2}(∑_{k<n} Yₖ − n)` is that of `n^{−1/2}(Nₙ − n)`
  set φ : ℕ → ℝ := fun k => (Real.sqrt n)⁻¹ * ((k : ℝ) - n)
  have hS : Q.map (fun ω : ℕ → ℕ => ∑ k ∈ Finset.range n, ω k) = poissonMeasure (n : ℝ≥0) := by
    have hsp := measurePreserving_seqSplitAt (poissonMeasure 1) n
    have hc : (fun ω : ℕ → ℕ => ∑ k ∈ Finset.range n, ω k) =
        (fun p : (Fin n → ℕ) × (ℕ → ℕ) => ∑ i, p.1 i) ∘ seqSplitAt n := by
      funext ω
      simp [seqSplitAt, Finset.sum_range]
    have hsum : Measurable fun y : Fin n → ℕ => ∑ i, y i :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have hsum' : Measurable fun p : (Fin n → ℕ) × (ℕ → ℕ) => ∑ i, p.1 i :=
      hsum.comp measurable_fst
    rw [hc, ← Measure.map_map hsum' hsp.measurable,
      hsp.map_eq, show (fun p : (Fin n → ℕ) × (ℕ → ℕ) => ∑ i, p.1 i) =
        (fun y : Fin n → ℕ => ∑ i, y i) ∘ Prod.fst from rfl,
      ← Measure.map_map hsum measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, map_sum_pi_poissonMeasure, mul_one]
  have hfac : (fun ω : ℕ → ℕ => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * 1)) =
      φ ∘ fun ω : ℕ → ℕ => ∑ k ∈ Finset.range n, ω k := by
    funext ω
    simp [φ, Y]
  rw [hfac, ← Measure.map_map (measurable_of_countable _)
    (Finset.measurable_sum _ fun k _ => measurable_pi_apply k), hS]

end PoissonCLT

/-! ### The Kac central limit theorem: Donsker ⇒ Kac -/

section KacCLT

/-- From a rate bound of the form in `measure_lt_kacEmpirical_sub_le` to convergence in outer
probability at the scale `√n`: if `μₙ(Xₙ > K n^{1/4}) ≤ M⁻² + C √M / K` for all `n ≥ 1` and
`M, K > 0`, then `μₙ(Xₙ > ε √n) → 0` for every `ε > 0`. -/
theorem tendsto_measure_lt_sqrt_of_rate {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ≥0∞} {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      μ n {ω | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) < X n ω} ≤
        ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ENNReal.ofReal (ε * Real.sqrt n) < X n ω}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδt
  · exact Eventually.of_forall fun _ => le_top
  set d := δ.toReal with hd
  have hd0 : 0 < d := ENNReal.toReal_pos hδ.ne' hδt
  set M := Real.sqrt (2 / d) with hMdef
  have hM : 0 < M := Real.sqrt_pos.2 (by positivity)
  have hM2 : 1 / M ^ 2 = d / 2 := by
    rw [hMdef, Real.sq_sqrt (by positivity)]
    field_simp
  have hq : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hq.eventually_ge_atTop (2 * C * Real.sqrt M / (ε * d)),
    eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hqn : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.2 hs
  have hqq : Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = Real.sqrt n :=
    Real.mul_self_sqrt hs.le
  have hK : 0 < ε * Real.sqrt (Real.sqrt n) := mul_pos hε hqn
  have heq : ε * Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = ε * Real.sqrt n := by
    rw [mul_assoc, hqq]
  have hb := h n hn0 M _ hM hK
  rw [heq] at hb
  refine hb.trans ?_
  have hsmall : C * Real.sqrt M / (ε * Real.sqrt (Real.sqrt n)) ≤ d / 2 := by
    rw [div_le_iff₀ hK]
    have := (div_le_iff₀ (mul_pos hε hd0)).1 hn
    nlinarith
  rw [hM2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  calc ENNReal.ofReal (d / 2 + C * Real.sqrt M / (ε * Real.sqrt (Real.sqrt n)))
      ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal (by linarith)
    _ = δ := ENNReal.ofReal_toReal hδt

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)}

/-- The mean `f ↦ Pf` as an element of `ℓ^∞(𝓕)`, under `‖P‖_𝓕 = sup_f |Pf| < ∞`. -/
noncomputable def meanLInfOf
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|)) : LInf 𝓕 :=
  ⟨fun f => ∫ z, (f : 𝒳 → ℝ) z ∂P, memℓp_infty_iff.2 ⟨hP.choose, by
    rintro _ ⟨f, rfl⟩
    show ‖∫ z, (f : 𝒳 → ℝ) z ∂P‖ ≤ _
    rw [Real.norm_eq_abs]
    exact hP.choose_spec (mem_range_self f)⟩⟩

@[simp]
theorem meanLInfOf_apply (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|))
    (f : 𝓕) : meanLInfOf P hP f = ∫ z, (f : 𝒳 → ℝ) z ∂P := rfl

/-- **The standardized Kac process** (§3.6.2, p. 490) as an element of `ℓ^∞(𝓕)`:
`𝐙ₙ(f) = n^{−1/2}(𝐍ₙ f − n P f) = n^{−1/2}(∑_{i<k} f(ωᵢ) − n Pf)` at the sample `ω` and the
sample size `k` (in the book `k = Nₙ ~ Po(n)`), under pointwise finiteness and `‖P‖_𝓕 < ∞`
(the condition on p. 490 for bounded sample paths). -/
noncomputable def kacProcLInf (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|)) (n k : ℕ) (ω : ℕ → 𝒳) :
    LInf 𝓕 :=
  ⟨fun f => (Real.sqrt n)⁻¹ * (∑ i ∈ range k, (f : 𝒳 → ℝ) (ω i) - n * ∫ z, (f : 𝒳 → ℝ) z ∂P),
    memℓp_infty_iff.2 ⟨(Real.sqrt n)⁻¹ *
      (∑ i ∈ range k, (hB (ω i)).choose + |(k : ℝ) - n| * hP.choose), by
      rintro _ ⟨f, rfl⟩
      show ‖(Real.sqrt n)⁻¹ * (∑ i ∈ range k, (f : 𝒳 → ℝ) (ω i) -
        n * ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
      have e : ∑ i ∈ range k, (f : 𝒳 → ℝ) (ω i) - n * ∫ z, (f : 𝒳 → ℝ) z ∂P =
          ∑ i ∈ range k, ((f : 𝒳 → ℝ) (ω i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) +
            ((k : ℝ) - n) * ∫ z, (f : 𝒳 → ℝ) z ∂P := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => (hB (ω i)).choose_spec (mem_range_self f))) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hP.choose_spec (mem_range_self f)) (abs_nonneg _)⟩⟩

@[simp]
theorem kacProcLInf_apply (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|)) (n k : ℕ) (ω : ℕ → 𝒳)
    (f : 𝓕) :
    kacProcLInf P hB hP n k ω f =
      (Real.sqrt n)⁻¹ * (∑ i ∈ range k, (f : 𝒳 → ℝ) (ω i) - n * ∫ z, (f : 𝒳 → ℝ) z ∂P) :=
  rfl

/-- The Kac decomposition `𝐙ₙ = 𝔾ₙ + n^{−1/2}(Nₙ − n) P + n^{−1/2}(S_{Nₙ} − Sₙ)`, a
rearrangement of the representation on p. 490, evaluated at `f`; here the remainder is
written as `(𝔾ₙ + n^{−1/2}(k − n)P − 𝐙ₙ)(f)`. -/
theorem empProcLInfOf_add_sub_kacProcLInf_apply (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|)) (n k : ℕ) (ω : ℕ → 𝒳)
    (f : 𝓕) :
    (empProcLInfOf P hB (fun i : Fin n => canonSample i ω) +
        ((Real.sqrt n)⁻¹ * ((k : ℝ) - n)) • meanLInfOf P hP - kacProcLInf P hB hP n k ω) f =
      (Real.sqrt n)⁻¹ * (∑ i ∈ range n, ((f : 𝒳 → ℝ) (ω i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
        ∑ i ∈ range k, ((f : 𝒳 → ℝ) (ω i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)) := by
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, empProcLInfOf_apply, meanLInfOf_apply, kacProcLInf_apply,
    empProc]
  simp only [canonSample, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, card_range, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (f : 𝒳 → ℝ) (ω i)) n]
  ring

variable [IsProbabilityMeasure P]

/-- **Kac central limit theorem, "Donsker ⇒ Kac"** (Theorem 3.6.6, p. 491, with the limit
identified on p. 490). Let `𝓕` be a nonempty class of measurable, `P`-integrable functions
(hypotheses `hFm`, `hi`) with pointwise finiteness and `‖P‖_𝓕 < ∞`, such that `𝔾ₙ ⇝ ν` in
`ℓ^∞(𝓕)` for a tight Borel law `ν` and
`E*‖∑_{i<m} (δ_{Xᵢ} − P)‖_𝓕 ≤ C √m` for all `m`. Then on `(𝒳^∞, P^∞) × (ℕ, Po(n))` the Kac
process `𝐙ₙ = n^{−1/2}(𝐍ₙ − nP)` converges weakly in `ℓ^∞(𝓕)` to a tight Borel law `ν'`, whose
marginals are those of `𝔾 + ξ P` for independent `𝔾 ∼ ν` and `ξ ∼ N(0, 1)`: at
`(f₁, …, f_k)` the marginal of `ν'` is the convolution of that of `ν` with the law of
`ξ (Pf₁, …, Pf_k)`. The mean bound is the form in which the Donsker property enters (the book
uses Lemma 2.3.11 for it; see `IsDonskerL2.kac_weakConv` for a class where it is derived). -/
theorem exists_weakConv_kacProcLInf [Nonempty 𝓕] (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hi : ∀ f ∈ 𝓕, Integrable f P) (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, piSumOuterMean P
      (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m)) :
    ∃ ν' : Measure (LInf 𝓕), IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
        (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν' ∧
      ∀ k (c : Fin k → 𝓕), ν'.map (coordVec c) =
        ν.map (coordVec c) ∗
          (gaussianReal 0 1).map (fun r : ℝ => r • coordVec c (meanLInfOf P hP)) := by
  set m := meanLInfOf P hP
  have hsm : Continuous fun r : ℝ => r • m := continuous_id.smul continuous_const
  have hV : WeakConv (fun n : ℕ => poissonMeasure (n : ℝ≥0))
      (fun n (k : ℕ) => ((Real.sqrt n)⁻¹ * ((k : ℝ) - n)) • m) atTop
      ((gaussianReal 0 1).map fun r : ℝ => r • m) :=
    WeakConv.map (X := fun (n : ℕ) (k : ℕ) => (Real.sqrt (n : ℝ))⁻¹ * ((k : ℝ) - (n : ℝ)))
      (g := fun r : ℝ => r • m) weakConv_poisson_standardized hsm
  have htV := isTight_map_of_continuous (isTight_of_polishSpace (gaussianReal 0 1)) hsm
  have hUm : ∀ (n : ℕ) k (c : Fin k → 𝓕), Measurable fun ω : ℕ → 𝒳 =>
      coordVec c (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) :=
    fun n k c => measurable_coordVec_empProcLInfOf hFm hB c n
  have hVm : ∀ (n : ℕ) k (c : Fin k → 𝓕), Measurable fun j : ℕ =>
      coordVec c (((Real.sqrt n)⁻¹ * ((j : ℝ) - n)) • m) :=
    fun _ _ _ => measurable_of_countable _
  obtain ⟨ν', hν', htν', hw', hmarg⟩ := exists_weakConv_add_prod hUm hVm ht htV hw hV
  refine ⟨ν', hν', htν', hw'.of_distTendstoOuterProb ?_, fun k c => ?_⟩
  · intro ε hε
    have hrate := tendsto_measure_lt_sqrt_of_rate
      (μ := fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
      (X := fun n p => ⨆ f : 𝓕, ‖∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) -
        ∫ z, (f : 𝒳 → ℝ) z ∂P) - ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) -
          ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ) hC0
      (fun n hn M K hM hK => measure_lt_kacEmpirical_sub_le P hi hC0 hC hn hM hK) hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    refine measure_mono fun p hp => ?_
    simp only [mem_ofPred_eq] at hp ⊢
    by_contra hcon
    rw [not_lt] at hcon
    refine (not_lt.2 ?_) hp
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le hε.le fun f => ?_
    rw [empProcLInfOf_add_sub_kacProcLInf_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.2 hs), abs_sub_comm]
    have h1 := (le_iSup (fun f : 𝓕 => ‖∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) -
        ∫ z, (f : 𝒳 → ℝ) z ∂P) - ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) -
          ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ) f).trans hcon
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    calc (Real.sqrt n)⁻¹ * |∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
          ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)|
        ≤ (Real.sqrt n)⁻¹ * (ε * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs.le)
      _ = ε := by field_simp
  · rw [hmarg, Measure.map_map (continuous_coordVec c).measurable hsm.measurable]
    rfl

/-- **Kac central limit theorem for `IsDonskerL2` classes** (Theorem 3.6.6, "Donsker ⇒ Kac",
p. 491): a nonempty pointwise measurable class satisfying the library's `L₂(P)` Donsker property,
with an integrable envelope `G` such that `t² P(G > t) → 0`, is `P`-Kac. The Kac process
`𝐙ₙ = n^{−1/2}(𝐍ₙ − nP)` converges weakly in `ℓ^∞(𝓕)` to a tight Borel law whose marginals are
those of `𝔾 + ξ P`, with `𝔾` the (tight) Donsker limit and `ξ ∼ N(0, 1)` independent of it.
Pointwise measurability and the envelope condition are assumed; the book derives the envelope
condition from the Donsker property (Corollary 2.3.13, p. 179). -/
theorem IsDonskerL2.kac_weakConv [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGt : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < ENNReal.ofReal (G z)})
      atTop (𝓝 0)) :
    ∃ (hB : IsPointwiseCenteredBounded P 𝓕)
      (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|))
      (ν ν' : Measure (LInf 𝓕)),
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
        (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν' ∧
      ∀ k (c : Fin k → 𝓕), ν'.map (coordVec c) =
        ν.map (coordVec c) ∗
          (gaussianReal 0 1).map (fun r : ℝ => r • coordVec c (meanLInfOf P hP)) := by
  have hFm : ∀ f ∈ 𝓕, Measurable f := fun f hf => hpm.1 f hf
  have hi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hGi.mono' (hFm f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f hf z)
  have hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|) := by
    refine ⟨∫ z, G z ∂P, ?_⟩
    rintro _ ⟨f, rfl⟩
    show |∫ z, (f : 𝒳 → ℝ) z ∂P| ≤ _
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hG f f.2 z)
  obtain ⟨C, hC0, hC⟩ := hD.exists_piSumOuterMean_centered_le hpm hGi hG hGt
  obtain ⟨hB, ν, hν, ht, hw⟩ := hD.isDonsker hFm hGi hG
  obtain ⟨ν', hν', htν', hw', hmarg⟩ :=
    exists_weakConv_kacProcLInf P hFm hi hB hP ht hw hC0 hC
  exact ⟨hB, hP, ν, ν', hw, hν, ht, hν', htν', hw', hmarg⟩

end KacCLT

/-! ### Non-vacuity -/

/-- The rate statement applies to the rational half-line indicators `{1_{(−∞, q]} : q ∈ ℚ}`
under any law on `ℝ` (a countable VC-subgraph class with envelope `1`). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (2 * K / Real.sqrt (Real.sqrt n)) <
          ⨆ f : indicatorClass (range fun q : ℚ => Iic (q : ℝ)), ‖(Real.sqrt p.2)⁻¹ *
              ∑ i ∈ range p.2, ((f : ℝ → ℝ) (p.1 i) - ∫ z, (f : ℝ → ℝ) z ∂P) -
            (Real.sqrt n)⁻¹ * ∑ i ∈ range n, ((f : ℝ → ℝ) (p.1 i) - ∫ z, (f : ℝ → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) +
        ENNReal.ofReal (C / K) := by
  refine exists_measure_lt_randomEmpProc_sub_le_of_vcSubgraph P
    ((countable_range _).image _) ?_
    (isVCSubgraph_indicatorClass (isVCClass_Iic.mono ?_)) (F := fun _ => 1) measurable_const
    (fun _ => zero_le_one) ?_ (memLp_const 1)
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact measurable_const.indicator measurableSet_Iic
  · rintro _ ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ z
    by_cases h : z ∈ Iic (q : ℝ) <;> simp [Set.indicator, h]

/-- The Kac central limit theorem applies to all upper half-line indicators
`{1_{[t, ∞)} : t ∈ ℝ}` (an uncountable class) under any law on `ℝ`: they form a `P`-Kac class. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    haveI : Nonempty realHalfLineClass := ⟨⟨_, 0, rfl⟩⟩
    ∃ (hB : IsPointwiseCenteredBounded P realHalfLineClass)
      (hP : BddAbove (range fun f : realHalfLineClass => |∫ z, (f : ℝ → ℝ) z ∂P|))
      (ν ν' : Measure (LInf realHalfLineClass)),
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : Set (LInf realHalfLineClass), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : Set (LInf realHalfLineClass), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
        (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν' ∧
      ∀ k (c : Fin k → realHalfLineClass), ν'.map (coordVec c) =
        ν.map (coordVec c) ∗
          (gaussianReal 0 1).map (fun r : ℝ => r • coordVec c (meanLInfOf P hP)) := by
  have : Nonempty realHalfLineClass := ⟨⟨_, 0, rfl⟩⟩
  refine IsDonskerL2.kac_weakConv P (isDonskerL2_realHalfLineClass P)
    isPointwiseMeasurable_realHalfLineClass (G := fun _ => 1) (integrable_const 1) ?_ ?_
  · rintro _ ⟨t, rfl⟩ z
    by_cases h : z ∈ Ici t <;> simp [Set.indicator, h]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have he : {z : ℝ | (t : ℝ≥0∞) < ENNReal.ofReal 1} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      simp only [mem_ofPred_eq, ENNReal.ofReal_one] at hz
      exact absurd hz (not_lt.2 (by exact_mod_cast ht))
    rw [he, measure_empty, mul_zero]

end EmpiricalProcess
