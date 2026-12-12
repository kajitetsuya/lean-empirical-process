/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootCondMaxScore

/-!
# Cattaneo, Jansson and Nagasawa (2020): display (10) for conditional maximum score

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), for the
`n`-dependent weighted single-index criteria

`mₙ(z, θ) = wₙ(z) 1(x₁(z) + ⟪x₂(z), θ⟫ ≥ 0)`, `qₙ > 0`, `nqₙ = rₙ³`,

and in particular for the conditional maximum score estimator of Section 4.3 (p. 2213;
Supplemental Material, Condition CMS and Corollary CMS, p. 22), where `wₙ = y Kₙ(w)`,
`Kₙ(w) = κ(w/bₙ)/bₙᵈ`, `qₙ = bₙᵈ` and `rₙ = (nbₙᵈ)^{1/3}`.

## Main declarations

* `tendsto_efronMeasure_exists_le_bootCount_of_log`: the largest multiplicity in Efron's
  resampling is `o_P(rₙ)` for every `rₙ → ∞` with `log n = o(rₙ)` (from `P(max ≥ k) ≤ n/k!`).
* `tendsto_near_indexTilt_iff_indexCrit_seq_iid`,
  `tendsto_near_reshape_indexTilt_iff_indexCrit_seq`: near maximizers of the paper's sample and
  reshaped bootstrap criteria and of the tilted ones coincide, for `n`-dependent weights with
  `rₙ³|wₙ|/n` bounded.
* `tendsto_inv_mul_intervalIntegral_of_locUnif_shift`, `tendsto_indexCov_seq_of_tendsto`,
  `locallyUniformCovariance_indexTilt_seq`: Condition CRA (iv), locally uniform in `θ`
  (Supplemental Material, Condition CRA₀ (iv), p. 14), for `n`-dependent weights.
* `condWeakConvOuterProb_indexBootstrap_argmax_seq`: **Theorem 1, display (10)**, for
  `n`-dependent weighted index criteria.
* `condWeakConvOuterProb_cmsBootstrap_argmax`: **Theorem 1, display (10), for the conditional
  maximum score estimator**.

## Deviations

* `log n / rₙ → 0`, i.e. `nbₙᵈ / (log n)³ → ∞` for conditional maximum score (the paper:
  `nbₙᵈ → ∞`; both hold together with the paper's `nbₙ^{d+3P} → 0` for `bₙᵈ = n^{−a}`,
  `d/(d + 3P) < a < 1`). The library verifies Condition CRA for a tilted criterion `m̃ₙ`,
  equal to `mₙ` except at ties `x₁ + ⟪x₂, θ⟫ = 0`. A bootstrap sample repeats a tied data
  point as often as Efron's resampling draws it, and the bound used here for the difference of
  the two reshaped bootstrap criteria is `sup|wₙ| dim E (Kₙ + 1)/n = O((Kₙ + 1)/rₙ³)`, `Kₙ` the
  largest multiplicity, which must be `o_P(rₙ⁻²)`, i.e. `Kₙ = o_P(rₙ)`. Since `Kₙ` grows like
  `log n / log log n` (a classical occupancy fact, not used in the proofs), this bound needs
  `rₙ` to grow faster than that; `log n / rₙ → 0` is a convenient sufficient condition. The
  condition comes from the tilted representation; the paper verifies Condition CRA for `m_CMS`
  directly and states no such condition.
* The other deviations are those of `weakConv_cmsEstimator_argmax` (display (9)) and of
  `condWeakConvOuterProb_indexBootstrap_argmax` (`Θ` convex, the limit process and the
  population parts of Condition CRA (i)–(ii) as hypotheses, measurability of `θ̂ₙ` and `θ̃*ₙ`).

**Literature input.** None.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Nat

/-! ### The largest multiplicity in Efron's resampling at a general rate -/

section Multiplicity

/-- **The largest multiplicity in Efron's resampling is `o_P(rₙ)` when `log n = o(rₙ)`**: if
`rₙ → ∞` and `log n / rₙ → 0`, then `P(max_i #{j : v_j = i} ≥ c rₙ) → 0` for every `c > 0`.
Proof: `P(max ≥ k) ≤ n/k!` (`efronMeasure_exists_le_bootCount_le`) with `k = ⌈c rₙ⌉`, and
`n ≤ 2^k` once `2 log n ≤ c rₙ`. The case `rₙ = n^{1/3}` is
`tendsto_efronMeasure_exists_le_bootCount`. The bound `n/k!` would also give the conclusion
under the weaker `log n / (rₙ log rₙ) → 0`; see
`tendsto_efronMeasure_exists_le_bootCount_of_log_mul_log`. -/
theorem tendsto_efronMeasure_exists_le_bootCount_of_log {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hlog : Tendsto (fun n : ℕ => Real.log n / r n) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => efronMeasure n {v | ∃ i, c * r n ≤ bootCount v i}) atTop (𝓝 0) := by
  set k : ℕ → ℕ := fun n => ⌈c * r n⌉₊ with hkdef
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp (hr.const_mul_atTop hc)
  have hfac : Tendsto (fun n => (2 : ℝ) ^ k n / ((k n)! : ℝ)) atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (2 : ℝ)).comp hk
  have hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((k n)! : ℝ) ≤ (2 : ℝ) ^ k n / ((k n)! : ℝ) := by
    filter_upwards [hlog.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by positivity)),
      hr.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hrn hn0
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hkf : (0 : ℝ) < (k n)! := Nat.cast_pos.2 (Nat.factorial_pos _)
    refine div_le_div_of_nonneg_right ?_ hkf.le
    have h1 : 2 * Real.log n ≤ c * r n := by
      rw [div_lt_iff₀ hrn] at hn; linarith
    have h2 : c * r n ≤ k n := Nat.le_ceil _
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn0)
    have hk0 : (0 : ℝ) ≤ k n := Nat.cast_nonneg _
    have h3 : Real.log n ≤ Real.log ((2 : ℝ) ^ k n) := by
      rw [Real.log_pow]; nlinarith
    exact (Real.log_le_log_iff hn0' (by positivity)).1 h3
  have hreal : Tendsto (fun n : ℕ => (n : ℝ) / ((k n)! : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfac
      (Eventually.of_forall fun n => by positivity) hbound
  have hE := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun _ => zero_le)
    fun n => (measure_mono fun v hv => ?_).trans (efronMeasure_exists_le_bootCount_le n (k n))
  obtain ⟨i, hi⟩ := hv
  exact ⟨i, Nat.ceil_le.2 hi⟩

end Multiplicity

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Near maximizers for `n`-dependent weights -/

section NearMaxSeq

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- `k(c rₙ + 1)Wₙ/n ≤ ε/rₙ²` for all large `n` when `rₙ → ∞`, `rₙ³Wₙ ≤ A n`, `k ≥ 0`
and `c = ε/(2(k|A| + 1))`. -/
private theorem eventually_seq_boot_div_le {r W : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {A : ℝ} (hrW : ∀ᶠ n in atTop, r n ^ 3 * W n ≤ A * n) {k : ℝ}
    (hk : 0 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, W n * k * (ε / (2 * (k * |A| + 1)) * r n + 1) / n ≤ ε / r n ^ 2 := by
  set c := ε / (2 * (k * |A| + 1)) with hcdef
  have hkA : 0 < k * |A| + 1 := by positivity
  have hc : k * |A| * c ≤ ε / 2 := by
    rw [hcdef, show k * |A| * (ε / (2 * (k * |A| + 1))) =
      ε / 2 * (k * |A| / (k * |A| + 1)) by field_simp]
    have : k * |A| / (k * |A| + 1) ≤ 1 := (div_le_one hkA).2 (by linarith)
    nlinarith
  filter_upwards [hrW, hr.eventually_ge_atTop (2 * k * |A| / ε + 1), eventually_gt_atTop 0]
    with n hn hrn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hr0 : 0 < r n := lt_of_lt_of_le (by positivity) hrn
  have hA : r n ^ 3 * W n ≤ |A| * n := hn.trans (mul_le_mul_of_nonneg_right (le_abs_self A)
    hn0'.le)
  have h2k : k * |A| ≤ ε / 2 * r n := by
    have h1 : 2 * k * |A| / ε ≤ r n := by linarith
    have h2 := (div_le_iff₀ hε).1 h1
    linarith
  rw [div_le_div_iff₀ hn0' (by positivity)]
  -- `W k (c r + 1) r² = k c (r³ W) + k (r³ W) / r`
  have e : W n * k * (c * r n + 1) * r n ^ 2 = k * c * (r n ^ 3 * W n) +
      k * (r n ^ 3 * W n) / r n := by
    field_simp
  rw [e]
  have hc0 : 0 ≤ c := by positivity
  have t1 : k * c * (r n ^ 3 * W n) ≤ k * c * (|A| * n) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have t2 : k * (r n ^ 3 * W n) / r n ≤ k * (|A| * n) / r n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hk) hr0.le
  have t3 : k * (|A| * n) / r n ≤ ε / 2 * n := by
    rw [div_le_iff₀ hr0]
    nlinarith
  have t4 : k * c * (|A| * n) ≤ ε / 2 * n := by nlinarith
  linarith

/-- **Near maximizers of the paper's sample criterion and of the tilted one coincide for
`n`-dependent weights**, for i.i.d. data on a general probability space: if `|wₙ| ≤ Wₙ`,
`rₙ → ∞`, `rₙ³Wₙ ≤ A n` and the regressors have null ties, near maximizers (up to `o_P(rₙ⁻²)`)
of `n⁻¹∑ᵢ mₙ(Xᵢ, θ)` and `n⁻¹∑ᵢ m̃ₙ(Xᵢ, θ)` coincide (both directions). -/
theorem tendsto_near_indexTilt_iff_indexCrit_seq_iid {P : Measure Z} [IsProbabilityMeasure P]
    {w : ℕ → Z → ℝ} {x1 : Z → ℝ} {x2 : Z → E} (hx1 : Measurable x1) (hx2 : Measurable x2)
    {W : ℕ → ℝ} (hW : ∀ n z, |w n z| ≤ W n) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {A : ℝ} (hrW : ∀ᶠ n in atTop, r n ^ 3 * W n ≤ A * n)
    (hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0) (θ0 : E)
    {Θ : Set E} {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit (w n) x1 x2 (θhat n ω) (X i ω) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit (w n) x1 x2 θ (X i ω)}) atTop (𝓝 0)) ↔
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit (w n) x1 x2 θ0 (θhat n ω) (X i ω) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit (w n) x1 x2 θ0 θ (X i ω)}) atTop (𝓝 0)) := by
  obtain ⟨z0⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hW0 : ∀ n, 0 ≤ W n := fun n => (abs_nonneg _).trans (hW n z0)
  have hclose : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ → Set Ω,
      Tendsto (fun n => μ (B n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ ω ∉ B n, ∀ θ, |(n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit (w n) x1 x2 θ (X i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit (w n) x1 x2 θ0 θ (X i ω)| ≤ ε / r n ^ 2 := by
    intro ε hε
    refine ⟨fun n => {ω | (fun i : Fin n => indexPt x1 x2 (X i ω)) ∈ msManyTies n}, ?_, ?_⟩
    · simp only [measure_indexPt_msManyTies hx1 hx2 hnull hX hlawn]
      exact tendsto_const_nhds
    · have hk : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
      filter_upwards [eventually_seq_boot_div_le hr hrW hk hε, hr.eventually_gt_atTop 0]
        with n hn hrn ω hω θ
      rw [abs_sub_comm]
      refine (abs_sampleMean_indexTilt_sub_le (x := fun i => X i ω) (hW n) hω θ0 θ).trans
        (le_trans ?_ hn)
      have hc : 0 ≤ ε / (2 * (Module.finrank ℝ E * |A| + 1)) * r n := by positivity
      have := hW0 n
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have h1 : 1 ≤ ε / (2 * (Module.finrank ℝ E * |A| + 1)) * r n + 1 := by linarith
      calc W n * (Module.finrank ℝ E : ℝ) = W n * Module.finrank ℝ E * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  constructor
  · exact tendsto_near_of_close (Ω := fun _ => Ω) (μ := fun _ => μ)
      (F := fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit (w n) x1 x2 θ (X i ω))
      (G := fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit (w n) x1 x2 θ0 θ (X i ω))
      (θh := θhat) (r := r) hclose
  · refine tendsto_near_of_close (Ω := fun _ => Ω) (μ := fun _ => μ)
      (G := fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit (w n) x1 x2 θ (X i ω))
      (F := fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit (w n) x1 x2 θ0 θ (X i ω))
      (θh := θhat) (r := r) fun ε hε => ?_
    obtain ⟨B, hB, hn⟩ := hclose ε hε
    exact ⟨B, hB, hn.mono fun n hn x hx θ => by rw [abs_sub_comm]; exact hn x hx θ⟩

/-- **Near maximizers of the paper's reshaped bootstrap criterion and of the tilted one coincide
for `n`-dependent weights**: for i.i.d. data on `(Ω, μ)` with `|wₙ| ≤ Wₙ`, `rₙ → ∞`,
`rₙ³Wₙ ≤ A n`, null ties, and Efron multiplicities `o_P(rₙ)` (`hmult`; see
`tendsto_efronMeasure_exists_le_bootCount_of_log`), near maximizers (up to `o_P(rₙ⁻²)`) of the
two reshaped bootstrap criteria coincide, for any `θ̂ₙ`, `H̃ₙ` (both directions). Outside the null
event of ties they differ by at most `Wₙ dim E (Kₙ + 1)/n`, `Kₙ` the largest multiplicity
(`abs_reshape_indexTilt_sub_le`). The case `wₙ = w`, `rₙ = n^{1/3}` is
`tendsto_near_reshape_indexTilt_iff_indexCrit`. -/
theorem tendsto_near_reshape_indexTilt_iff_indexCrit_seq [IsProbabilityMeasure μ]
    {P : Measure Z} [IsProbabilityMeasure P]
    {w : ℕ → Z → ℝ} {x1 : Z → ℝ} {x2 : Z → E} (hx1 : Measurable x1) (hx2 : Measurable x2)
    {W : ℕ → ℝ} (hW : ∀ n z, |w n z| ≤ W n) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {A : ℝ} (hrW : ∀ᶠ n in atTop, r n ^ 3 * W n ≤ A * n)
    (hmult : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => efronMeasure n
      {v | ∃ i, c * r n ≤ bootCount v i}) atTop (𝓝 0))
    (hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0) (θ0 : E)
    {Θ : Set E} {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ}
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0)) ↔
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z)
          (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z)
          (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0)) := by
  have hclose : ∀ ε : ℝ, 0 < ε → ∃ B : ∀ n, Set (Ω × (Fin n → Fin n)),
      Tendsto (fun n => (μ.prod (efronMeasure n)) (B n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ p ∉ B n, ∀ θ,
        |reshape (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun j => X (p.2 j) p.1))
            (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (Ht n p.1) θ -
          reshape (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z)
              (fun j => X (p.2 j) p.1))
            (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z)
              (fun i : Fin n => X i p.1))
            (θhat n p.1) (Ht n p.1) θ| ≤ ε / r n ^ 2 := by
    intro ε hε
    set k : ℝ := (Module.finrank ℝ E : ℝ) with hkdef
    have hk : 0 ≤ k := Nat.cast_nonneg _
    set c : ℝ := ε / (2 * (k * |A| + 1)) with hcdef
    have hc : 0 < c := by positivity
    refine ⟨fun n => {ω | (fun i : Fin n => indexPt x1 x2 (X i ω)) ∈ msManyTies n} ×ˢ univ ∪
      univ ×ˢ {v : Fin n → Fin n | ∃ i, c * r n ≤ bootCount v i}, ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmult c hc)
        (fun n => zero_le) fun n => ?_
      refine (measure_union_le _ _).trans (le_of_eq ?_)
      rw [Measure.prod_prod, Measure.prod_prod, measure_indexPt_msManyTies hx1 hx2 hnull hX hlawn,
        zero_mul, zero_add, measure_univ, one_mul]
    · filter_upwards [eventually_seq_boot_div_le hr hrW hk hε] with n hn p hp θ
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, mem_ofPred_eq,
        not_exists, not_le] at hp
      have hK : ∀ i, (bootCount p.2 i : ℝ) ≤ c * r n := fun i => (hp.2 i).le
      rw [abs_sub_comm]
      refine (abs_reshape_indexTilt_sub_le (x := fun i => X i p.1) (hW n) hp.1 p.2 hK θ0
        (θhat n p.1) (Ht n p.1) θ).trans (le_of_eq_of_le ?_ hn)
      ring
  constructor
  · exact tendsto_near_of_close (μ := fun n => μ.prod (efronMeasure n))
      (F := fun n p θ => reshape (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z)
        (fun j => X (p.2 j) p.1)) (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z)
          (fun i : Fin n => X i p.1)) (θhat n p.1) (Ht n p.1) θ)
      (G := fun n p θ => reshape (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z)
        (fun j => X (p.2 j) p.1)) (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z)
          (fun i : Fin n => X i p.1)) (θhat n p.1) (Ht n p.1) θ)
      (θh := fun n p => θt n p.1 p.2) (r := r) hclose
  · refine tendsto_near_of_close (μ := fun n => μ.prod (efronMeasure n))
      (G := fun n p θ => reshape (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z)
        (fun j => X (p.2 j) p.1)) (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z)
          (fun i : Fin n => X i p.1)) (θhat n p.1) (Ht n p.1) θ)
      (F := fun n p θ => reshape (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z)
        (fun j => X (p.2 j) p.1)) (sampleMean (fun z θ => indexTiltCrit (w n) x1 x2 θ0 θ z)
          (fun i : Fin n => X i p.1)) (θhat n p.1) (Ht n p.1) θ)
      (θh := fun n p => θt n p.1 p.2) (r := r) fun ε hε => ?_
    obtain ⟨B, hB, hn⟩ := hclose ε hε
    exact ⟨B, hB, hn.mono fun n hn x hx θ => by rw [abs_sub_comm]; exact hn x hx θ⟩

end NearMaxSeq

/-! ### Condition CRA (iv), locally uniform in `θ`, for `n`-dependent weights -/

section CovarianceSeq

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] in
/-- **Averages over shrinking shifted intervals of locally uniformly convergent functions**: if
the `gₙ` are bounded and measurable, `gₙ → L` uniformly near `t₀` (for every `ε > 0` there is
`ρ > 0` with `|gₙ(x) − L| ≤ ε` for `|x − t₀| < ρ` and all large `n`), `δₙ → 0`, `δₙ > 0` and
`|cₙ − t₀| ≤ Aδₙ`, then `δₙ⁻¹ ∫_{cₙ + δₙa}^{cₙ + δₙb} gₙ → (b − a) L`. This combines
`tendsto_inv_mul_intervalIntegral_of_locUnif` (`cₙ = t₀`) and
`tendsto_inv_mul_intervalIntegral_shift` (`gₙ = g` continuous at `t₀`). -/
theorem tendsto_inv_mul_intervalIntegral_of_locUnif_shift {g : ℕ → ℝ → ℝ} {t0 L : ℝ}
    (hgm : ∀ n, Measurable (g n)) {B : ℝ} (hgB : ∀ n x, |g n x| ≤ B)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x, |x - t0| < ρ → |g n x - L| ≤ ε)
    {δ c : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ᶠ n in atTop, 0 < δ n) {A : ℝ}
    (hc : ∀ᶠ n in atTop, |c n - t0| ≤ A * δ n) (a b : ℝ) :
    Tendsto (fun n => (δ n)⁻¹ * ∫ x in c n + δ n * a..c n + δ n * b, g n x) atTop
      (𝓝 ((b - a) * L)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D := |b - a| + 1 with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨ρ, hρ, hρg⟩ := hg (ε / (2 * D)) (by positivity)
  set V := |A| + |a| + |b| + 1 with hVdef
  have hδρ : ∀ᶠ n in atTop, V * δ n < ρ := by
    have : Tendsto (fun n => V * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul V
    exact this.eventually (gt_mem_nhds hρ)
  filter_upwards [hδpos, hc, hδρ, hρg] with n hn hcn hVn hgn
  set lo := c n + δ n * a
  set hi := c n + δ n * b
  have hint : IntervalIntegrable (g n) volume lo hi :=
    (intervalIntegrable_const (c := B)).mono_fun' (hgm n).aestronglyMeasurable
      (ae_of_all _ fun x => (le_of_eq (Real.norm_eq_abs _)).trans (hgB n x))
  set I := ∫ x in lo..hi, (g n x - L) with hIdef
  have hsplit : ∫ x in lo..hi, g n x = I + δ n * (b - a) * L := by
    rw [hIdef, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [lo, hi]
    ring
  have hbd : ∀ x ∈ Set.uIoc lo hi, ‖g n x - L‖ ≤ ε / (2 * D) := by
    intro x hx
    have hx' := Set.uIoc_subset_uIcc hx
    rw [Set.mem_uIcc] at hx'
    have ha1 : δ n * a ≤ δ n * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hn.le
    have ha2 : -(δ n * |a|) ≤ δ n * a := by nlinarith [neg_abs_le a]
    have hb1 : δ n * b ≤ δ n * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hn.le
    have hb2 : -(δ n * |b|) ≤ δ n * b := by nlinarith [neg_abs_le b]
    have ha0 : 0 ≤ δ n * |a| := mul_nonneg hn.le (abs_nonneg a)
    have hb0 : 0 ≤ δ n * |b| := mul_nonneg hn.le (abs_nonneg b)
    have h1 : |x - c n| ≤ δ n * (|a| + |b|) := by
      rw [abs_le, mul_add]
      simp only [lo, hi] at hx'
      rcases hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hA : A * δ n ≤ |A| * δ n := mul_le_mul_of_nonneg_right (le_abs_self A) hn.le
    have h2 : |x - t0| < ρ := by
      calc |x - t0| ≤ |x - c n| + |c n - t0| := abs_sub_le _ _ _
        _ ≤ δ n * (|a| + |b|) + A * δ n := add_le_add h1 hcn
        _ ≤ V * δ n := by rw [hVdef]; nlinarith
        _ < ρ := hVn
    rw [Real.norm_eq_abs]
    exact hgn x h2
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [← hIdef, Real.norm_eq_abs] at hI
  have hlen : |hi - lo| = δ n * |b - a| := by
    rw [show hi - lo = δ n * (b - a) by simp only [lo, hi]; ring, abs_mul, abs_of_pos hn]
  rw [hlen] at hI
  rw [Real.dist_eq, hsplit]
  have e : (δ n)⁻¹ * (I + δ n * (b - a) * L) - (b - a) * L = (δ n)⁻¹ * I := by
    field_simp
    ring
  rw [e, abs_mul, abs_inv, abs_of_pos hn]
  calc (δ n)⁻¹ * |I| ≤ (δ n)⁻¹ * (ε / (2 * D) * (δ n * |b - a|)) := by gcongr
    _ = ε / (2 * D) * |b - a| := by field_simp
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg (b - a)]

variable {P : Measure Z} {w : ℕ → Z → ℝ} {x1 : Z → ℝ} {x2 : Z → E} {f : E → ℝ → ℝ}
  {ψn : ℕ → E → ℝ → ℝ} {ψ : E → ℝ → ℝ}

omit [MeasurableSpace Ω] in
/-- **The covariance display of Condition CRA (iv) along base points, for `n`-dependent
weights**: if `√qₙ wₙ` has a weighted conditional density `ψₙ ≤ B_ψ`, `ψₙ(x₂, ·)` converges to
`ψ(x₂, −⟪x₂, θ₀⟫)` uniformly near `−⟪x₂, θ₀⟫` for almost every `x₂`, `‖θₙ − θ₀‖ ≤ δₙ`, `δₙ > 0`
and `δₙ → 0`, then
`(qₙ/δₙ) E[(m̃ₙ(θₙ + δₙs) − m̃ₙ(θₙ))(m̃ₙ(θₙ + δₙt) − m̃ₙ(θₙ))] → C(s, t) = indexCov P x₂ ψ θ₀ s t`.
It contains `tendsto_indexCov_seq` (`θₙ = θ₀`, `δₙ = 1/rₙ`) and `tendsto_indexCov_of_tendsto`
(`wₙ = w`, `qₙ = 1`, `ψₙ = ψ`). This is the computation of the Supplemental Material, pp. 23–24,
at base points `θₙ` near `θ₀`, as required by Condition CRA₀ (iv) (p. 14). -/
theorem tendsto_indexCov_seq_of_tendsto [IsProbabilityMeasure P] (hw : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n)
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψn n))
    (hψm : ∀ n, Measurable (Function.uncurry (ψn n)))
    {Bψ : ℝ} (hψ0 : ∀ n v t, 0 ≤ ψn n v t) (hψB : ∀ n v t, ψn n v t ≤ Bψ)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) (θ0 : E)
    (hψc : ∀ᵐ z ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪x2 z, θ0⟫| < ρ → |ψn n (x2 z) x - ψ (x2 z) (-⟪x2 z, θ0⟫)| ≤ ε)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ᶠ n in atTop, 0 < δ n) {θn : ℕ → E}
    (hθn : ∀ᶠ n in atTop, ‖θn n - θ0‖ ≤ δ n) (s t : E) :
    Tendsto (fun n => q n / δ n * ∫ z, (indexTiltCrit (w n) x1 x2 θ0 (θn n + δ n • s) z -
      indexTiltCrit (w n) x1 x2 θ0 (θn n) z) * (indexTiltCrit (w n) x1 x2 θ0 (θn n + δ n • t) z -
        indexTiltCrit (w n) x1 x2 θ0 (θn n) z) ∂P) atTop (𝓝 (indexCov P x2 ψ θ0 s t)) := by
  have hfv : ∀ n v, Measurable (ψn n v) := fun n v =>
    (hψm n).comp (measurable_const.prodMk measurable_id)
  have hfvB : ∀ n v x, |ψn n v x| ≤ Bψ := fun n v x => by
    rw [abs_of_nonneg (hψ0 n v x)]; exact hψB n v x
  have hB : 0 ≤ Bψ := (hψ0 0 0 0).trans (hψB 0 0 0)
  set lo : ℝ → E → ℝ := fun ρ v => msLo (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫) with hlo
  set hi : ℝ → E → ℝ := fun ρ v => msHi (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫) with hhi
  set T : ℝ → E → Set (E × ℝ) := fun ρ θ =>
    {p | lo ρ p.1 ≤ p.2 + ⟪p.1, θ⟫ ∧ p.2 + ⟪p.1, θ⟫ < hi ρ p.1} with hT
  have h1m : Measurable fun v : E => ⟪v, s⟫ := (continuous_id.inner continuous_const).measurable
  have h2m : Measurable fun v : E => ⟪v, t⟫ := (continuous_id.inner continuous_const).measurable
  have hloM : ∀ ρ, Measurable (lo ρ) := fun ρ => by
    simp only [hlo, msLo]
    exact (((measurable_const.mul h1m).max measurable_const).min
      ((measurable_const.mul h2m).max measurable_const)).neg
  have hhiM : ∀ ρ, Measurable (hi ρ) := fun ρ => by
    simp only [hhi, msHi]
    exact ((measurable_const.mul h1m).neg.max measurable_const).min
      ((measurable_const.mul h2m).neg.max measurable_const)
  have hTm : ∀ ρ θ, MeasurableSet (T ρ θ) := fun ρ θ =>
    (measurableSet_le ((hloM ρ).comp measurable_fst) (measurable_msIndexPair θ)).inter
      (measurableSet_lt (measurable_msIndexPair θ) ((hhiM ρ).comp measurable_fst))
  set G : ℕ → ℝ → E → E → ℝ := fun n ρ θ v =>
    ∫ x in -⟪v, θ⟫ + lo ρ v..-⟪v, θ⟫ + hi ρ v, ψn n v x with hG
  have hslice : ∀ ρ θ v, Prod.mk v ⁻¹' T ρ θ =
      Ico (-⟪v, θ⟫ + lo ρ v) (-⟪v, θ⟫ + hi ρ v) := by
    intro ρ θ v; ext x
    simp only [hT, mem_preimage, mem_ofPred_eq, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hlohi : ∀ ρ v, lo ρ v ≤ hi ρ v := fun ρ v =>
    (msLo_le_zero _ _).trans (msHi_nonneg _ _)
  have hL : ∀ n ρ θ v, ∫⁻ x, (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (ψn n v x) =
      ENNReal.ofReal (G n ρ θ v) := by
    intro n ρ θ v
    have e1 : (fun x => (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (ψn n v x)) =
        (Prod.mk v ⁻¹' T ρ θ).indicator fun x => ENNReal.ofReal (ψn n v x) := by
      funext x
      by_cases hx : (v, x) ∈ T ρ θ
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Prod.mk v ⁻¹' T ρ θ from hx)]
        simp
      · rw [indicator_of_notMem hx,
          indicator_of_notMem (show x ∉ Prod.mk v ⁻¹' T ρ θ from hx)]
        simp
    rw [e1, lintegral_indicator (measurable_prodMk_left (hTm ρ θ)), hslice,
      ← ofReal_integral_eq_lintegral_ofReal, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hlohi ρ v])]
    · have : IsFiniteMeasure (volume.restrict
          (Ico (-⟪v, θ⟫ + lo ρ v) (-⟪v, θ⟫ + hi ρ v))) := ⟨by simp⟩
      exact Integrable.of_bound (hfv n v).aestronglyMeasurable Bψ
        (ae_of_all _ fun x => (le_of_eq (Real.norm_eq_abs _)).trans (hfvB n v x))
    · exact ae_of_all _ fun x => hψ0 n v x
  have hGnn : ∀ n ρ θ v, 0 ≤ G n ρ θ v := fun n ρ θ v =>
    intervalIntegral.integral_nonneg (by linarith [hlohi ρ v]) fun x _ => hψ0 n v x
  have hGm : ∀ n ρ θ, Measurable fun z => G n ρ θ (x2 z) := by
    intro n ρ θ
    have hmeasL : Measurable fun v : E =>
        ∫⁻ x, (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (ψn n v x) :=
      Measurable.lintegral_prod_right' (f := fun p : E × ℝ =>
        (T ρ θ).indicator 1 p * ENNReal.ofReal (ψn n p.1 p.2))
        ((measurable_one.indicator (hTm ρ θ)).mul (ENNReal.measurable_ofReal.comp (hψm n)))
    have heq : (fun v => G n ρ θ v) = fun v =>
        (∫⁻ x, (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (ψn n v x)).toReal := by
      funext v; rw [hL n ρ θ v, ENNReal.toReal_ofReal (hGnn n ρ θ v)]
    rw [show (fun z => G n ρ θ (x2 z)) = (fun v => G n ρ θ v) ∘ x2 from rfl, heq]
    exact hmeasL.ennreal_toReal.comp hx2
  -- the expectation of the product is `E Gₙ(x₂)`
  have hprod : ∀ n ρ θ, q n * ∫ z, (indexTiltCrit (w n) x1 x2 θ0 (θ + ρ • s) z -
      indexTiltCrit (w n) x1 x2 θ0 θ z) * (indexTiltCrit (w n) x1 x2 θ0 (θ + ρ • t) z -
        indexTiltCrit (w n) x1 x2 θ0 θ z) ∂P = ∫ z, G n ρ θ (x2 z) ∂P := by
    intro n ρ θ
    have hae : (fun z => q n * ((indexTiltCrit (w n) x1 x2 θ0 (θ + ρ • s) z -
        indexTiltCrit (w n) x1 x2 θ0 θ z) * (indexTiltCrit (w n) x1 x2 θ0 (θ + ρ • t) z -
          indexTiltCrit (w n) x1 x2 θ0 θ z))) =ᵐ[P]
        fun z => (Real.sqrt (q n) * w n z) ^ 2 * (T ρ θ).indicator 1 (x2 z, x1 z) := by
      filter_upwards [indexTiltCrit_ae_eq (w := w n) hx1 hx2 hd hfB θ0 (θ + ρ • s),
        indexTiltCrit_ae_eq (w := w n) hx1 hx2 hd hfB θ0 (θ + ρ • t),
        indexTiltCrit_ae_eq (w := w n) hx1 hx2 hd hfB θ0 θ] with z h1 h2 h3
      rw [h1, h2, h3]
      have hidx : ∀ u : E, x1 z + ⟪x2 z, θ + ρ • u⟫ = (x1 z + ⟪x2 z, θ⟫) + ρ * ⟪x2 z, u⟫ :=
        fun u => by
          simp only [inner_add_right, inner_smul_right]; ring
      simp only [indexCrit, hidx]
      rw [← mul_sub, ← mul_sub, mul_mul_mul_comm, ← sq, ind_incr_mul_ind_incr, mul_pow,
        Real.sq_sqrt (hq n), mul_assoc]
      simp only [Set.indicator, hT, mem_ofPred_eq, Pi.one_apply]
      rw [ite_and]
    rw [← integral_const_mul, integral_congr_ae hae]
    have hInd : Measurable fun z => (T ρ θ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z) :=
      (measurable_one.indicator (hTm ρ θ)).comp (hx2.prodMk hx1)
    have hvm : Measurable fun z => Real.sqrt (q n) * w n z := measurable_const.mul (hw n)
    have hlint : ∫⁻ z, ENNReal.ofReal ((Real.sqrt (q n) * w n z) ^ 2 *
        (T ρ θ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z)) ∂P =
        ∫⁻ z, ENNReal.ofReal (G n ρ θ (x2 z)) ∂P := by
      have e2 : (fun z => ENNReal.ofReal ((Real.sqrt (q n) * w n z) ^ 2 *
          (T ρ θ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z))) =
          fun z => ENNReal.ofReal ((Real.sqrt (q n) * w n z) ^ 2) *
            (T ρ θ).indicator (1 : E × ℝ → ℝ≥0∞) (x2 z, x1 z) := by
        funext z
        by_cases hz : (x2 z, x1 z) ∈ T ρ θ
        · simp [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
      rw [e2, hψ n _ (measurable_one.indicator (hTm ρ θ))]
      exact lintegral_congr fun z => hL n ρ θ (x2 z)
    have h1 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z =>
      (Real.sqrt (q n) * w n z) ^ 2 * (T ρ θ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z))
      (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (indicator_nonneg
        (fun _ _ => zero_le_one) _)) ((hvm.pow_const 2).mul hInd).aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z => G n ρ θ (x2 z))
      (ae_of_all _ fun z => hGnn n ρ θ (x2 z)) (hGm n ρ θ).aestronglyMeasurable
    rw [h1, h2, hlint]
  -- dominated convergence for `δₙ⁻¹ Gₙ(x₂)`
  have hbound : ∀ n ρ θ v, |ρ⁻¹ * G n ρ θ v| ≤ Bψ * (‖v‖ * ‖s‖) := by
    intro n ρ θ v
    have hlen : hi ρ v - lo ρ v ≤ |ρ| * (‖v‖ * ‖s‖) := by
      have := msHi_sub_msLo_le_abs (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫)
      rw [abs_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
    have hGle : |G n ρ θ v| ≤ Bψ * (hi ρ v - lo ρ v) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -⟪v, θ⟫ + lo ρ v)
        (b := -⟪v, θ⟫ + hi ρ v) (C := Bψ) (f := ψn n v) fun x _ => by
          rw [Real.norm_eq_abs]; exact hfvB n v x
      rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith [hlohi ρ v])]; ring
    have hρρ : |ρ⁻¹| * |ρ| ≤ 1 := by
      rw [← abs_mul]
      rcases eq_or_ne ρ 0 with h | h
      · simp [h]
      · rw [inv_mul_cancel₀ h, abs_one]
    rw [abs_mul]
    calc |ρ⁻¹| * |G n ρ θ v| ≤ |ρ⁻¹| * (Bψ * (|ρ| * (‖v‖ * ‖s‖))) :=
          mul_le_mul_of_nonneg_left (hGle.trans (mul_le_mul_of_nonneg_left hlen hB))
            (abs_nonneg _)
      _ = (|ρ⁻¹| * |ρ|) * (Bψ * (‖v‖ * ‖s‖)) := by ring
      _ ≤ 1 * (Bψ * (‖v‖ * ‖s‖)) := mul_le_mul_of_nonneg_right hρρ (by positivity)
      _ = Bψ * (‖v‖ * ‖s‖) := one_mul _
  have hpoint : ∀ v : E, (∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪v, θ0⟫| < ρ → |ψn n v x - ψ v (-⟪v, θ0⟫)| ≤ ε) → Tendsto
      (fun n => (δ n)⁻¹ * G n (δ n) (θn n) v)
      atTop (𝓝 (ψ v (-⟪v, θ0⟫) * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫)) := by
    intro v hcv
    have hc : ∀ᶠ n in atTop, |-⟪v, θn n⟫ - -⟪v, θ0⟫| ≤ ‖v‖ * δ n := by
      filter_upwards [hθn] with n hn
      rw [show -⟪v, θn n⟫ - -⟪v, θ0⟫ = -⟪v, θn n - θ0⟫ by rw [inner_sub_right]; ring, abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg v))
    have h3 := tendsto_inv_mul_intervalIntegral_of_locUnif_shift (g := fun n => ψn n v)
      (fun n => hfv n v) (fun n => hfvB n v) hcv hδ hδpos hc
      (msLo ⟪v, s⟫ ⟪v, t⟫) (msHi ⟪v, s⟫ ⟪v, t⟫)
    rw [msHi_sub_msLo, mul_comm] at h3
    refine h3.congr' ?_
    filter_upwards [hδpos] with n hn
    simp only [hG, hlo, hhi]
    rw [msLo_smul hn.le, msHi_smul hn.le]
  have hdom := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n z => (δ n)⁻¹ * G n (δ n) (θn n) (x2 z))
    (f := fun z => ψ (x2 z) (-⟪x2 z, θ0⟫) * twoSidedBrownianCov 1 ⟪x2 z, s⟫ ⟪x2 z, t⟫)
    (fun z => Bψ * (‖x2 z‖ * ‖s‖))
    (fun n => (measurable_const.mul (hGm n (δ n) (θn n))).aestronglyMeasurable)
    ((hx2i.mul_const _).const_mul Bψ)
    (fun n => Eventually.of_forall fun z =>
      (le_of_eq (Real.norm_eq_abs _)).trans (hbound n (δ n) (θn n) (x2 z)))
    (hψc.mono fun z hz => hpoint (x2 z) hz)
  refine hdom.congr fun n => ?_
  rw [div_eq_inv_mul, mul_assoc, hprod n (δ n) (θn n), integral_const_mul]

omit [MeasurableSpace Ω] in
/-- **Condition CRA (iv), locally uniform in `θ`, for `n`-dependent weights** (Supplemental
Material, Condition CRA₀ (iv), p. 14; for conditional maximum score, the computation on
pp. 23–24): under the hypotheses of `tendsto_indexCov_seq_of_tendsto`, for every `δₙ > 0` with
`δₙ = O(rₙ⁻¹)`, `sup_{θ ∈ Θ, ‖θ − θ₀‖ ≤ δₙ} |(qₙ/δₙ) E[(m̃ₙ(θ + δₙs) − m̃ₙ(θ))(m̃ₙ(θ + δₙt) −
m̃ₙ(θ))] − C(s, t)| → 0`. The positivity condition on `C` in Condition CRA (iv) is not part of
`LocallyUniformCovariance`. The case `wₙ = w`, `qₙ = 1` is `locallyUniformCovariance_indexTilt`. -/
theorem locallyUniformCovariance_indexTilt_seq [IsProbabilityMeasure P]
    (hw : ∀ n, Measurable (w n)) (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n)
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψn n))
    (hψm : ∀ n, Measurable (Function.uncurry (ψn n)))
    {Bψ : ℝ} (hψ0 : ∀ n v t, 0 ≤ ψn n v t) (hψB : ∀ n v t, ψn n v t ≤ Bψ)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) (θ0 : E)
    (hψc : ∀ᵐ z ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪x2 z, θ0⟫| < ρ → |ψn n (x2 z) x - ψ (x2 z) (-⟪x2 z, θ0⟫)| ≤ ε)
    {Θ : Set E} (hθ0 : θ0 ∈ Θ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    LocallyUniformCovariance P Θ θ0 r q (fun n => indexTiltCrit (w n) x1 x2 θ0)
      (indexCov P x2 ψ θ0) := by
  intro δ hδpos ⟨C, hC⟩ s t ε hε
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hr) (hδpos.mono fun n hn => hn.le) hC
  have hS : ∀ᶠ n in atTop, ({θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ δ n} : Set E).Nonempty :=
    hδpos.mono fun n hn => ⟨θ0, hθ0, by rw [sub_self, norm_zero]; exact hn.le⟩
  have h := eventually_forall_mem_of_seq (S := fun n => {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ δ n})
    (p := fun n θ => |q n / δ n * ∫ z, (indexTiltCrit (w n) x1 x2 θ0 (θ + δ n • s) z -
      indexTiltCrit (w n) x1 x2 θ0 θ z) * (indexTiltCrit (w n) x1 x2 θ0 (θ + δ n • t) z -
        indexTiltCrit (w n) x1 x2 θ0 θ z) ∂P - indexCov P x2 ψ θ0 s t| ≤ ε) hS
    (fun u hu => by
      have hlim := tendsto_indexCov_seq_of_tendsto hw hx1 hx2 hd hfB hq hψ hψm hψ0 hψB hx2i θ0
        hψc hδ hδpos (hu.mono fun n hn => hn.2) s t
      filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn
      rw [Real.dist_eq] at hn
      exact hn.le)
  filter_upwards [h] with n hn θ hθ hθδ
  exact hn θ ⟨hθ, hθδ⟩

end CovarianceSeq

/-! ### Display (10) for `n`-dependent weights -/

section Display10Seq

/-- **Theorem 1, display (10), for `n`-dependent weighted single-index criteria** (Cattaneo,
Jansson and Nagasawa (2020), Condition CRA, p. 2209, and Theorem 1, p. 2210): for
`mₙ(z, θ) = wₙ(z) 1(x₁(z) + ⟪x₂(z), θ⟫ ≥ 0)`, `qₙ > 0`, `nqₙ = rₙ³`, `rₙ → ∞` with
`log n / rₙ → 0`, i.i.d. data `Xᵢ ∼ P` on `(Ω, μ)`, a measurable `θ̂ₙ ∈ Θ` maximizing
`M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(Xᵢ, θ)` up to `o_P(rₙ⁻²)`, any `H̃ₙ →_P H₀ = −D²M₀(θ₀)`, Efron's resampling
`v ∼ efronMeasure n` and a jointly measurable `θ̃*ₙ ∈ Θ` maximizing the reshaped bootstrap
criterion `M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (with the paper's criterion `mₙ`
throughout) up to `o_P(rₙ⁻²)`, `rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` conditionally on the data in outer
probability, with `ŝ` the limit of display (9) (`weakConv_indexEstimator_argmax_seq`).

**Conditions.** Those of `weakConv_indexEstimator_argmax_seq` (weights `qₙ|wₙ| ≤ C̄`,
`qₙ E wₙ² ≤ A₀`; a bounded conditional density of `x₁` given `x₂`, `E‖x₂‖ < ∞`; the weighted
densities `ψₙ`, `φₙ`; Condition CRA (i)–(ii) in the paper's form; the limit process), plus
`log n / rₙ → 0` (`hlog`; see the module docstring), the i.i.d. structure and the
measurability of `θ̂ₙ` and `θ̃*ₙ`.

**Derived here**: Condition CRA (iii)–(v) for the tilted criterion with (iv) locally uniform in
`θ` (`locallyUniformCovariance_indexTilt_seq`), the separability and measurability conditions
on balls, Pollard's maximal inequality for the sample and the bootstrap sample
(`exists_pollard_indexTilt`, `exists_pollard_indexTilt_boot`), Lemmas A.1 and A.3 for `θ̂ₙ`
(`tendstoOuterProb_and_boundedOuterProb_of_CRA_iid`), and the passage from near maximizers of
the paper's criteria to near maximizers of the tilted ones
(`tendsto_near_indexTilt_iff_indexCrit_seq_iid`,
`tendsto_near_reshape_indexTilt_iff_indexCrit_seq`).

**Literature input.** None.

**Non-vacuity.** `condWeakConvOuterProb_cmsExample_bootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootCondMaxScoreBootstrapExample`) verifies every hypothesis
(through `condWeakConvOuterProb_cmsBootstrap_argmax`) for a conditional maximum score law with
a kernel weight and `bₙ → 0`. -/
theorem condWeakConvOuterProb_indexBootstrap_argmax_seq (P : Measure Z) [IsProbabilityMeasure P]
    {w : ℕ → Z → ℝ} {x1 : Z → ℝ} {x2 : Z → E} (hw : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q r : ℕ → ℝ} (hq : ∀ n, 0 < q n) (hr0 : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3)
    (hlog : Tendsto (fun n : ℕ => Real.log n / r n) atTop (𝓝 0))
    {Cbar : ℝ} (hqW : ∀ n z, q n * |w n z| ≤ Cbar)
    {A0 : ℝ} (hmom0 : ∀ᶠ n in atTop, q n * ∫ z, w n z ^ 2 ∂P ≤ A0)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f)
    {B : ℝ} (hfB : ∀ v t, f v t ≤ B) (hx2i : Integrable (fun z => ‖x2 z‖) P)
    {ψn : ℕ → E → ℝ → ℝ} {ψ : E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψn n))
    (hψm : ∀ n, Measurable (Function.uncurry (ψn n)))
    {Bψ : ℝ} (hψ0 : ∀ n v t, 0 ≤ ψn n v t) (hψB : ∀ n v t, ψn n v t ≤ Bψ)
    {φn : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |w n z|) x1 x2 (φn n))
    {Bφ : ℝ} (hφ0 : ∀ n v t, 0 ≤ φn n v t) (hφB : ∀ n v t, φn n v t ≤ Bφ)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    (hψc : ∀ᵐ z ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪x2 z, θ0⟫| < ρ → |ψn n (x2 z) x - ψ (x2 z) (-⟪x2 z, θ0⟫)| ≤ ε)
    {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      |∫ z, indexCrit (w n) x1 x2 θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, indexCrit (w n) x1 x2 θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2c : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    (hpd : ∀ h : E, h ≠ 0 → D2M0 θ0 h h < 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P x2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M0 θ0 s s / 2 < G0 ω (sl ω) + D2M0 θ0 (sl ω) (sl ω) / 2)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit (w n) x1 x2 (θhat n ω) (X i ω) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit (w n) x1 x2 θ (X i ω)}) atTop (𝓝 0))
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} (hH : TendstoOuterProb μ Ht atTop fun _ => -D2M0 θ0)
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω v, θt n ω v ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun v => r n • (θt n ω v - θhat n ω)) atTop
      (P'.map sl) := by
  set m : ℕ → E → Z → ℝ := fun n => indexTiltCrit (w n) x1 x2 θ0 with hmdef
  set W : ℕ → ℝ := fun n => Cbar / q n with hWdef
  have hW : ∀ n z, |w n z| ≤ W n := fun n z => by
    rw [hWdef, le_div_iff₀ (hq n), mul_comm]; exact hqW n z
  have hm : ∀ n θ, Measurable (m n θ) := fun n => measurable_indexTiltCrit (hw n) hx1 hx2 θ0
  have hmi : ∀ n θ, Integrable (m n θ) P := fun n =>
    integrable_indexTiltCrit (hw n) hx1 hx2 (hW n) θ0
  have hMeq : ∀ n θ, ∫ z, m n θ z ∂P = ∫ z, indexCrit (w n) x1 x2 θ z ∂P := fun n θ =>
    integral_indexTiltCrit_eq hx1 hx2 hd hfB θ0 θ
  obtain ⟨z0⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hCbar : 0 ≤ Cbar := (mul_nonneg (hq 0).le (abs_nonneg _)).trans (hqW 0 z0)
  have hΘcl : IsClosed Θ := hΘ.isClosed
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero hx1 hx2 hd hfB
  -- Condition CRA (i)–(ii)
  obtain ⟨κ, hκ, hcoer⟩ := exists_coercive_of_posDef (-D2M0 θ0) fun h hh => by
    simp only [neg_apply]; linarith [hpd h hh]
  have hDMm : ∀ n : ℕ, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ := by
    intro n θ hθ
    have := hDM n θ hθ
    simp only [← hMeq] at this
    exact this
  have hdet' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, m n θ z ∂P - M0 θ| ≤ ε :=
    fun ε hε => (hdet ε hε).mono fun n hn θ hθ => by rw [hMeq]; exact hn θ hθ
  -- Condition CRA (iii)
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_indexTilt_le hx1 hx2 θ0
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hcn.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpt : ∀ n δ z, q n * indexEnv (w n) x1 x2 θ0 δ z ^ 2 =
      (Real.sqrt (q n) * w n z) ^ 2 * msEnv θ0 δ (indexPt x1 x2 z) := fun n δ z => by
    rw [indexEnv, mul_pow, sq_abs, msEnv_sq, mul_pow, Real.sq_sqrt (hq n).le]; ring
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η →
      q n * ∫ z, indexEnv (w n) x1 x2 θ0 δ z ^ 2 ∂P ≤ (2 * Bψ * ∫ z, ‖x2 z‖ ∂P) * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [← integral_const_mul]
      simp_rw [hpt]
      have := integral_sq_mul_band_le_of_weightDensity
        (v := fun z => Real.sqrt (q n) * w n z) (measurable_const.mul (hw n)) hx1 hx2
        (hψ n) (hψ0 n) (hψB n) hx2i θ0 hδ.le
      linarith
  -- separability and measurability on closed balls
  have hpsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (Z → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → Z → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 m (closedBall 0 R) n s z)) := by
    intro R hR n
    obtain ⟨S, hSc, hS⟩ := exists_countable_approx_cubeRootClass_indexTilt (w n) x1 x2 θ0 hΘc
      hΘcl hη hint r hR n (hr0 n)
    refine ⟨cubeRootClass Θ r θ0 m (closedBall 0 R) n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨v, hvS, -, hvz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 m (closedBall 0 R) n (v k),
      fun k => mem_image_of_mem _ (hvS k), fun z => tendsto_const_nhds.congr' (by
        filter_upwards [hvz z] with k hk; exact hk.symm)⟩
  have hclassm : ∀ (K : Set E) (n : ℕ) (s : K),
      Measurable (cubeRootClass Θ r θ0 m K n s) := fun K n s =>
    measurable_cubeRootClass hm n s
  have hsmeas : ∀ R : ℝ, 0 < R → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 m (closedBall 0 R)) n) δ) (x, e) := by
    intro R hR n δ _ e
    obtain ⟨S, hSc, hS⟩ := exists_countable_approx_cubeRootClass_indexTilt (w n) x1 x2 θ0 hΘc
      hΘcl hη hint r hR n (hr0 n)
    refine measurable_indepSignedSup_of_approx (fun i u => (hclassm _ n u).const_mul _) hSc
      (fun u => ?_) δ e
    obtain ⟨v, hvS, hv, hvz⟩ := hS u
    exact ⟨v, hvS, hv, fun i y => (tendsto_const_nhds.congr' (by
      filter_upwards [hvz y] with k hk; exact hk.symm)).const_mul _⟩
  -- Pollard's maximal inequality for the sample; Lemmas A.1 and A.3
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_indexTilt hx1 hx2 θ0
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P|) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((fun n : ℕ => ∫ z, w n z ^ 2 ∂P) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (hCp P (w n) (hw n) (hW n) (by omega)).1 Θ hΘc η hη hint⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, indexEnv (w n) x1 x2 θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (hCp P (w n) (hw n) (hW n) (by omega)).2 δ hδ⟩
  have hrW3 : ∀ᶠ n in atTop, r n ^ 3 * W n ≤ Cbar * n := by
    filter_upwards [hrq] with n hn
    rw [← hn, hWdef]
    have := hq n
    exact le_of_eq (by field_simp)
  have hnear' := (tendsto_near_indexTilt_iff_indexCrit_seq_iid hx1 hx2 hW hr hrW3 hnull θ0 hX
    hlawn).1 hnear
  obtain ⟨hθhat, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_of_CRA_iid P hX hlawn hη
    hint hr hrq (Eventually.of_forall hq) (m := m) (M0 := M0) hdet' hwsep hDMm hD2M
    hD2unif hD2c hD1 hκ hcoer (e0 := fun n => ∫ z, w n z ^ 2 ∂P) (A0 := A0) hmax0 hmom0 hmax
    hmom hθhatΘ hnear'
  -- Condition CRA (iv), locally uniform
  have hcovU := locallyUniformCovariance_indexTilt_seq hw hx1 hx2 hd hfB (fun n => (hq n).le) hψ
    hψm hψ0 hψB hx2i θ0 hψc hθ0 hr (Θ := Θ)
  -- Pollard's maximal inequality for the bootstrap sample
  obtain ⟨Cb, -, hCb⟩ := exists_pollard_indexTilt_boot hx1 hx2 θ0
  have hmax0b : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((fun n : ℕ => ∫ z, w n z ^ 2 ∂P) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m n θ z) p.1 θ|)).trans
      ((hCb P (w n) (hw n) (hW n) (by omega)).1 Θ hΘc η hη hint)⟩
  have hmaxb : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((∫ z, indexEnv (w n) x1 x2 θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m n θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ)).trans
      ((hCb P (w n) (hw n) (hW n) (by omega)).2 δ hδ)⟩
  -- near maximization of the tilted reshaped bootstrap criterion
  have hnearb' := (tendsto_near_reshape_indexTilt_iff_indexCrit_seq hx1 hx2 hW hr hrW3
    (fun c hc => tendsto_efronMeasure_exists_le_bootCount_of_log hr hlog hc) hnull θ0 hX
    hlawn).1 hnearb
  -- the limit process
  set H : E →L[ℝ] E →L[ℝ] ℝ := D2M0 θ0
  have hquad : ∀ s : E, -(1 / 2) * (-H) s s = H s s / 2 := fun s => by
    simp only [neg_apply]; ring
  have hpath' : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * (-H) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * (-H) s s <
        G0 ω (sl ω) + -(1 / 2) * (-H) (sl ω) (sl ω) := by
    filter_upwards [hsl] with ω hω
    simp only [hquad]
    refine ⟨((hG0c ω).add ?_).upperSemicontinuous, hω⟩
    have : Continuous fun s : E => H s s := by fun_prop
    exact this.div_const 2
  have hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    have : IsFiniteMeasure (P'.map sl) := Measure.isFiniteMeasure_map _ _
    obtain ⟨K, hK, hKc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P'.map sl)) (ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨K, hK, ?_⟩
    have h := hKc _ rfl
    rwa [Measure.map_apply hslm hK.isClosed.measurableSet.compl] at h
  have hXG : ∀ s, Measurable ((fun s ω => G0 ω s) s) := hG0m
  have hXc : ∀ ω, Continuous fun s => (fun s ω => G0 ω s) s ω := hG0c
  exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_closedBall P
    hX hlawn hη hint hr hrq (Eventually.of_forall hq) (m := m) hm (fun n θ _ => hmi n θ) hDMm
    hD2M hD2unif hD2c hD1
    (dbar := fun n δ => indexEnv (w n) x1 x2 θ0 δ)
    (fun n δ => measurable_indexEnv (hw n) hx1 hx2 θ0 δ)
    (fun n δ θ _ hθ z => abs_indexTiltCrit_sub_le_indexEnv (w n) x1 x2 θ0 hθ z)
    (fun n δ => MemLp.of_bound (measurable_indexEnv (hw n) hx1 hx2 θ0 δ).aestronglyMeasurable
      (W n) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (indexEnv_nonneg _ _ _ _ _ _)]
        exact (indexEnv_le _ _ _ _ _ _).trans (hW n z)))
    hmom hJ0 (Eventually.of_forall fun n δ _ _ x => (hJ (w n) (hw n)).2 Θ δ x)
    (fun R _ ε hε => ⟨Cbar, Eventually.of_forall fun n => by
      have : {z : Z | Cbar < q n * indexEnv (w n) x1 x2 θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (mul_le_mul_of_nonneg_left (indexEnv_le _ _ _ _ _ _) (hq n).le).trans (hqW n z)
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R _ => ⟨2 * Bφ * ∫ z, ‖x2 z‖ ∂P, Eventually.of_forall fun n θ θ' _ _ => by
      have hle : ∫ z, |m n θ z - m n θ' z| ∂P ≤
          ∫ z, Real.sqrt |w n z| ^ 2 * msEnv θ' ‖θ - θ'‖ (indexPt x1 x2 z) ∂P := by
        refine integral_mono ((hmi n θ).sub (hmi n θ')).abs ?_ fun z => ?_
        · refine Integrable.of_bound (((continuous_abs.measurable.comp (hw n)).sqrt.pow_const
            2).mul ((measurable_msEnv θ' _).comp (measurable_indexPt hx1 hx2))).aestronglyMeasurable
            (W n) (Eventually.of_forall fun z => ?_)
          rw [Real.sq_sqrt (abs_nonneg _), Real.norm_eq_abs, abs_mul, abs_abs,
            abs_of_nonneg (msEnv_nonneg _ _ _)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (msEnv_le_one _ _ _)).trans (hW n z)
        · rw [Real.sq_sqrt (abs_nonneg _)]
          exact abs_indexTiltCrit_sub_le_indexEnv (w n) x1 x2 θ0 le_rfl z
      refine hle.trans ((integral_sq_mul_band_le_of_weightDensity
        (continuous_abs.measurable.comp (hw n)).sqrt hx1 hx2 (hφ n) (hφ0 n) (hφB n) hx2i θ'
        (norm_nonneg _)).trans (le_of_eq (by ring)))⟩)
    hcovU hpsep hsmeas hθhatm hθhat hθhatΘ hrate hH hκ hcoer
    (e0 := fun n => ∫ z, w n z ^ 2 ∂P) (A0 := A0)
    hmax0b hmom0 hmaxb hmom
    (G0K := fun K ω => restrictLInf (hG0c ω) K)
    (fun K hK ω s => restrictLInf_apply (hG0c ω) hK s)
    (fun K hK => (measurable_restrictLInf_path (X := fun s ω => G0 ω s) hXG hXc hK).aemeasurable)
    (fun K hK ε hε => exists_isCompact_le_map_restrictLInf_path (X := fun s ω => G0 ω s)
      hXG hXc hK ε hε)
    (fun K hK k u => map_coordVec_map_restrictLInf_path hG0 hXG hXc hK u)
    hθtm hθtΘ hnearb' hslm hpath' hltight

end Display10Seq

/-! ### Display (10) for conditional maximum score -/

section Display10CMS

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace Z] in
/-- **Theorem 1, display (10), for the conditional maximum score estimator** (Cattaneo, Jansson
and Nagasawa (2020), Section 4.3, p. 2213, and Corollary CMS of the Supplemental Material,
p. 22; `qₙ = bₙᵈ`, `rₙ = (nbₙᵈ)^{1/3}`): for a bounded measurable kernel `κ`, bandwidths
`bₙ > 0` with `log n / (nbₙᵈ)^{1/3} → 0` (which implies `nbₙᵈ → ∞`), i.i.d. data on
`(Ω, μ)`, a measurable
approximate maximizer `θ̂ₙ ∈ Θ` of `M̂ₙ(θ) = n⁻¹∑ᵢ yᵢ 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0) Kₙ(wᵢ)` (up to
`o_P(rₙ⁻²)`), any `H̃ₙ →_P H₀ = −D²M₀(θ₀)`, Efron's resampling and a jointly measurable
approximate maximizer `θ̃*ₙ ∈ Θ` of the reshaped bootstrap criterion built from `m_n^CMS`,
`(nbₙᵈ)^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` conditionally on the data in outer probability, with `ŝ` the
limit of display (9) (`weakConv_cmsEstimator_argmax`).

The conditions are those of `weakConv_cmsEstimator_argmax` (see
`EmpiricalProcess.Literature.CubeRootCondMaxScore` for what is assumed), except `nbₙᵈ → ∞`,
which is derived from `hlog`, plus
`log n / (nbₙᵈ)^{1/3} → 0` (`hlog`, equivalently `nbₙᵈ/(log n)³ → ∞`; the paper requires only
`nbₙᵈ → ∞`; see the module docstring), the i.i.d. structure, and measurability of `θ̂ₙ` and
`θ̃*ₙ`. The paper takes `H̃ₙ = H̃ₙ^CMS`, a kernel estimator whose consistency (the
analogue of Lemma MS for CMS) is not formalized; here any consistent `H̃ₙ` is allowed, which is
Theorem 1's hypothesis.

**Literature input.** None.

**Non-vacuity.** `condWeakConvOuterProb_cmsExample_bootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootCondMaxScoreBootstrapExample`): a law with `d = 1`, the
uniform kernel and `bₙ = (n + 1)^{−1/2}`, with every hypothesis discharged. -/
theorem condWeakConvOuterProb_cmsBootstrap_argmax (P : Measure ((Bool × Bool × ℝ × E) × F))
    [IsProbabilityMeasure P] {κ : F → ℝ} (hκm : Measurable κ) {Kκ : ℝ}
    (hκ : ∀ u, |κ u| ≤ Kκ) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hlog : Tendsto (fun n : ℕ => Real.log n /
      ((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ)) atTop (𝓝 0))
    {A0 : ℝ} (hmom0 : ∀ᶠ n in atTop,
      b n ^ Module.finrank ℝ F * ∫ z, cmsWeight κ (b n) z ^ 2 ∂P ≤ A0)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt cmsX1 cmsX2)) f)
    {B : ℝ} (hfB : ∀ v t, f v t ≤ B) (hx2i : Integrable (fun z => ‖cmsX2 z‖) P)
    {ψn : ℕ → E → ℝ → ℝ} {ψ : E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P
      (fun z => Real.sqrt (b n ^ Module.finrank ℝ F) * cmsWeight κ (b n) z) cmsX1 cmsX2 (ψn n))
    (hψm : ∀ n, Measurable (Function.uncurry (ψn n)))
    {Bψ : ℝ} (hψ0 : ∀ n v t, 0 ≤ ψn n v t) (hψB : ∀ n v t, ψn n v t ≤ Bψ)
    {φn : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |cmsWeight κ (b n) z|) cmsX1 cmsX2
      (φn n))
    {Bφ : ℝ} (hφ0 : ∀ n v t, 0 ≤ φn n v t) (hφB : ∀ n v t, φn n v t ≤ Bφ)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    (hψc : ∀ᵐ z ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪cmsX2 z, θ0⟫| < ρ → |ψn n (cmsX2 z) x - ψ (cmsX2 z) (-⟪cmsX2 z, θ0⟫)| ≤ ε)
    {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, cmsCrit κ (b n) θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, cmsCrit κ (b n) θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2c : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n : ℕ => ((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ) * ‖DM n θ0‖)
      atTop (𝓝 0))
    (hpd : ∀ h : E, h ≠ 0 → D2M0 θ0 h h < 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P cmsX2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M0 θ0 s s / 2 < G0 ω (sl ω) + D2M0 θ0 (sl ω) (sl ω) / 2)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → (Bool × Bool × ℝ × E) × F}
    (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit κ (b n) (θhat n ω) (X i ω) +
          ε / (((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit κ (b n) θ (X i ω)}) atTop (𝓝 0))
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} (hH : TendstoOuterProb μ Ht atTop fun _ => -D2M0 θ0)
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω v, θt n ω v ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => cmsCrit κ (b n) θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => cmsCrit κ (b n) θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) +
          ε / (((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => cmsCrit κ (b n) θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => cmsCrit κ (b n) θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun v =>
        ((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ) • (θt n ω v - θhat n ω)) atTop
      (P'.map sl) := by
  set q : ℕ → ℝ := fun n => b n ^ Module.finrank ℝ F with hqdef
  set r : ℕ → ℝ := fun n => ((n : ℝ) * q n) ^ (1 / 3 : ℝ) with hrdef
  have hq : ∀ n, 0 < q n := fun n => pow_pos (hb n) _
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (by have := hq n; positivity) _
  -- `log n / rₙ → 0` and `rₙ > 0` give `rₙ ≥ log n` eventually, hence `rₙ → ∞`
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hlog.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n hn hn0
    have hrpos : 0 < r n := Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.2 hn0) (hq n)) _
    have h := (div_lt_iff₀ hrpos).1 hn
    show Real.log n ≤ r n
    linarith
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := hq n; positivity)]
    norm_num
  exact condWeakConvOuterProb_indexBootstrap_argmax_seq P (w := fun n => cmsWeight κ (b n))
    (fun n => measurable_cmsWeight hκm (b n)) measurable_cmsX1 measurable_cmsX2 hq hr0 hr hrq
    hlog (fun n z => mul_abs_cmsWeight_le hκ (hb n) z) hmom0 hd hfB hx2i hψ hψm hψ0 hψB hφ hφ0
    hφB hΘ hΘc hη hint hψc hdet hwsep hDM hD2M hD2unif hD2c hD1 hpd hG0m hG0c hG0 hslm hsl hX
    hlawn hθhatm hθhatΘ hnear hH hθtm hθtΘ hnearb

end Display10CMS

end CubeRoot

end EmpiricalProcess
