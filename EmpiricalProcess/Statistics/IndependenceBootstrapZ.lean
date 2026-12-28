/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.IndependenceBootstrapCLT
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess

/-!
# The bootstrap independence process `Ẑₙ` and the bootstrap test of independence

van der Vaart and Wellner (2023), §3.9, Theorem 3.9.3 and the discussion after it
(pp. 515–516).

## Main results

* `weakConv_map_of_eventually_dist_le`: a Slutsky step — if `Yα ⇝ ν` in a normed space and
  `Wα` is uniformly close to `Φ(Yα)` on bounded sets of `Yα` for a continuous `Φ`, then
  `Wα ⇝ ν ∘ Φ⁻¹`.
* `indepLimitMap`: the bounded linear map
  `w ↦ (t ↦ w(f_t × g_t) − w(f_t × 1) Qg_t − Pf_t w(1 × g_t))` of the proof of Theorem 3.9.3.
* `map_multivariateGaussian_mulVec`: linear images of centered Gaussian laws on `ℝᵏ`.
* `ae_weakConv_indepBootZ`: **Theorem 3.9.3, second assertion**: for almost every data
  sequence, `Ẑₙ = √n(Ĥₙ − P̂ₙ × Q̂ₙ)` converges conditionally to a tight law whose marginals are
  centered Gaussian with covariance `(P f_s f_t − Pf_s Pf_t)(Q g_s g_t − Qg_s Qg_t)`, the
  covariance of the limit `Z_{P×Q}` of the independence process under `H = P × Q` (p. 514).
* `outerUpperQuantile`, `tendsto_outerUpperQuantile_of_weakConv`: the upper `α`-quantile
  `inf {t : P*(T > t) ≤ α}` of an arbitrary statistic `T` converges when `T ⇝ L` and `L` crosses
  `α` strictly.
* `ae_tendsto_indepBootCritVal`: the bootstrap critical values `ĉₙ` of `K̂ₙ = ‖Ẑₙ‖` converge to
  the upper `α`-quantile `c` of `‖Z_{P×Q}‖`, given almost every data sequence (p. 516).
* `tendsto_measure_lt_indepBootCritVal`, `tendsto_measure_indepBootCritVal_lt_one`: asymptotic
  level `α` and consistency of the bootstrap test of independence (p. 516).
* Non-vacuity: `ae_weakConv_indepBootZ_indicator_example` (one pair of half-line indicators
  under an arbitrary law on `ℝ²`, nondegenerate Gaussian limit);
  `tendsto_measure_indepBootCritVal_lt_one_zero_example` (degenerate). `isVCClass_of_finite`:
  finite classes of sets are VC-classes.

## Deviations from the book

* The index set of `Ĝₙ` is an arbitrary semimetric space `S` with functions `f'_s`, `g'_s`
  and three maps `jfg`, `jf`, `jg : T → S` with `(f'_{jfg t}, g'_{jfg t}) = (f_t, g_t)`,
  `(f'_{jf t}, g'_{jf t}) = (f_t, 1)` and `(f'_{jg t}, g'_{jg t}) = (1, g_t)`: the proof of the
  book applies the convergence of `Ĝₙ` at `f × 1` and `1 × g`, so the conditions of Theorem 3.9.3
  (here those of `ae_weakConv_indepBoot`) are imposed on the class
  `𝓕 × 𝓖 ∪ 𝓕 × {1} ∪ {1} × 𝓖`. When `1 ∈ 𝓕` and `1 ∈ 𝓖` one may take `S = T`.
* The limit is described by its finite-dimensional laws (centered Gaussian with the covariance
  of `Z_{P×Q}`) and its tightness; these determine it (Lemma 1.5.3). The book's description
  `𝔾_{P×Q}(f × g) − 𝔾_{P×Q}(f × 1)Qg − Pf 𝔾_{P×Q}(1 × g)` is the construction in the proof.
* Critical values are defined with outer probabilities, `ĉₙ = inf {t : P*(K̂ₙ > t) ≤ α}`
  (`outerUpperQuantile`), so no measurability of `K̂ₙ` is needed; the book's `t > 0` changes
  nothing for `α < 1`. Convergence of `ĉₙ` needs the strict crossing
  `IsStrictUpperQuantile` of the law of `‖Z_{P×Q}‖` at its upper `α`-quantile, a hypothesis
  here: the book states no condition; positive density of the norm near `c` (the condition of
  p. 509) suffices. For a tight limit with centered normal marginals it holds by Corollary
  A.2.10, and `EmpiricalProcess.Statistics.IndependenceCriticalValuesGaussian` states the
  results without it.
* The level and consistency statements are about outer probabilities in the data; they assume
  that each `ĉₙ` is almost everywhere strongly measurable in the data, which turns the almost
  sure convergence of `ĉₙ` into convergence in probability (without it, almost sure convergence
  of arbitrary maps does not imply convergence in outer probability). The convergence of the
  test statistics under the null hypothesis (Theorem 3.9.1 with the identification of its limit)
  and their divergence under alternatives (`tendsto_measure_norm_indepProc_add_smul_le`) are
  hypotheses of these statements. The exact level `α` in `tendsto_measure_lt_indepBootCritVal`
  also needs the law of `‖Z‖` to have no atom at `c`, `ν ∘ ‖·‖⁻¹ {c} = 0` (a hypothesis).

The four Glivenko–Cantelli hypotheses of `ae_weakConv_indepBootZ` (on `{f'_s f'_t}`,
`{g'_s g'_t}`, `{f'_s}`, `{g'_s}`) are derived from the book's conditions in
`EmpiricalProcess.Statistics.IndependenceBootstrapEntropy`
(`ae_weakConv_indepBootZ_of_uniformEntropy`).

## Not formalized

* A non-degenerate end-to-end example of the bootstrap test of independence (convergence of
  `ĉₙ` and exact level). The strict crossing of `‖Z_{P×Q}‖` holds for every tight centered
  Gaussian limit by Corollary A.2.10
  (`EmpiricalProcess.Statistics.IndependenceCriticalValuesGaussian`).
* The conditional weak convergence of the whole permutation independence process
  (pp. 516–517); the finite-dimensional limits (Problem 3.9.1) are `ae_tendsto_dBL_permIndepLaw`
  in `EmpiricalProcess.Statistics.PermutationIndependence`, and the convergence of the
  permutation critical values for finitely many index pairs is in
  `EmpiricalProcess.Statistics.PermutationIndependenceTest`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction Matrix

/-! ### A Slutsky step -/

section Slutsky

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- The tail of the norm under a finite measure vanishes: `ν{‖w‖ ≥ M} → 0` as `M → ∞`. -/
theorem tendsto_measure_le_norm_atTop (ν : Measure E) [IsFiniteMeasure ν] :
    Tendsto (fun M : ℕ => ν {w | (M : ℝ) ≤ ‖w‖}) atTop (𝓝 0) := by
  have hanti : Antitone fun M : ℕ => {w : E | (M : ℝ) ≤ ‖w‖} := fun m n hmn w hw =>
    show (m : ℝ) ≤ ‖w‖ from (Nat.cast_le.2 hmn).trans hw
  have hinter : (⋂ M : ℕ, {w : E | (M : ℝ) ≤ ‖w‖}) = ∅ := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖w‖
    exact ⟨M, hM⟩
  have := tendsto_measure_iInter_atTop (μ := ν)
    (fun M => (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at this

/-- **A Slutsky step** (the use of Slutsky's lemma and the continuous mapping theorem in the
proof of Theorem 3.9.3, p. 516; Lemma 1.10.2 (i) and Theorem 1.3.6): let `Yα ⇝ ν` in a
seminormed space `E` with `ν` a Borel probability measure, let `Φ : E → F` be continuous, and let
`Wα` be uniformly close to `Φ(Yα)` on bounded sets: for every `ε > 0` and `M`, eventually
`d(Wα, Φ(Yα)) ≤ ε` whenever `‖Yα‖ ≤ M`. Then `Wα ⇝ ν ∘ Φ⁻¹`. No measurability of `Yα` or `Wα`
is needed. -/
theorem weakConv_map_of_eventually_dist_le {Y : ∀ i, Ω i → E} {ν : Measure E}
    [IsProbabilityMeasure ν] (hY : WeakConv μ Y l ν) {Φ : E → F} (hΦ : Continuous Φ)
    {W : ∀ i, Ω i → F}
    (hW : ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∀ᶠ i in l, ∀ ω, ‖Y i ω‖ ≤ M → dist (W i ω) (Φ (Y i ω)) ≤ ε) :
    WeakConv μ W l (ν.map Φ) := by
  have : IsProbabilityMeasure (ν.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  refine (hY.map hΦ).of_distTendstoOuterProb fun ε hε => ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨M, hM⟩ := ((tendsto_measure_le_norm_atTop ν).eventually
    (gt_mem_nhds (ENNReal.half_pos hη.ne'))).exists
  have hlim : limsup (fun i => μ i {ω | Y i ω ∈ {w : E | (M : ℝ) ≤ ‖w‖}}) l < η / 2 :=
    (hY.limsup_measure_le_of_isClosed (isClosed_le continuous_const continuous_norm)).trans_lt hM
  filter_upwards [eventually_lt_of_limsup_lt hlim, hW (ε / 2) (half_pos hε) M] with i hi hWi
  refine (measure_mono fun ω hω => ?_).trans (hi.le.trans ENNReal.half_le_self)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have := hWi ω hlt.le
  rw [dist_comm] at this
  linarith

end Slutsky

/-! ### The limit map of the proof of Theorem 3.9.3 -/

section LimitMap

variable {S T : Type*}

/-- **The limit map of Theorem 3.9.3** (p. 516): for `a, b, c : T → S` and bounded
`U, V ∈ ℓ^∞(T)`, `w ↦ (t ↦ w(a t) − w(b t) U(t) − w(c t) V(t))` from `ℓ^∞(S)` to `ℓ^∞(T)`.
With `w = 𝔾_{P×Q}` on the enlarged class, `a t = f_t × g_t`, `b t = f_t × 1`, `c t = 1 × g_t`,
`U(t) = Qg_t`, `V(t) = Pf_t`, this is the book's
`𝔾_{P×Q}(f × g) − 𝔾_{P×Q}(f × 1)Qg − Pf 𝔾_{P×Q}(1 × g)`. -/
noncomputable def indepLimitMap (a b c : T → S) (U V : LInf T) (w : LInf S) : LInf T :=
  lInfPrecomp a w - lInfMulMap b id w U - lInfMulMap c id w V

@[simp] theorem indepLimitMap_apply (a b c : T → S) (U V : LInf T) (w : LInf S) (t : T) :
    indepLimitMap a b c U V w t = w (a t) - w (b t) * U t - w (c t) * V t := rfl

/-- `indepLimitMap` is Lipschitz with constant `1 + ‖U‖ + ‖V‖`. -/
theorem lipschitzWith_indepLimitMap (a b c : T → S) (U V : LInf T) :
    LipschitzWith (1 + ‖U‖₊ + ‖V‖₊) (indepLimitMap a b c U V) := by
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  refine lp.norm_le_of_forall_le (by positivity) fun t => ?_
  have h1 := abs_apply_sub_le w w' (a t)
  have h2 := abs_apply_sub_le w w' (b t)
  have h3 := abs_apply_sub_le w w' (c t)
  have hU := abs_apply_le_norm U t
  have hV := abs_apply_le_norm V t
  rw [Real.norm_eq_abs]
  have e : (indepLimitMap a b c U V w - indepLimitMap a b c U V w') t =
      (w (a t) - w' (a t)) - (w (b t) - w' (b t)) * U t - (w (c t) - w' (c t)) * V t := by
    rw [FunLike.coe_sub, Pi.sub_apply, indepLimitMap_apply, indepLimitMap_apply]
    ring
  rw [e]
  calc |(w (a t) - w' (a t)) - (w (b t) - w' (b t)) * U t - (w (c t) - w' (c t)) * V t|
      ≤ |w (a t) - w' (a t)| + |w (b t) - w' (b t)| * |U t| +
          |w (c t) - w' (c t)| * |V t| := by
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
        · rw [abs_mul]
        · rw [abs_mul]
    _ ≤ ‖w - w'‖ + ‖w - w'‖ * ‖U‖ + ‖w - w'‖ * ‖V‖ := by
        gcongr
    _ = (1 + ‖U‖ + ‖V‖) * ‖w - w'‖ := by ring

theorem continuous_indepLimitMap (a b c : T → S) (U V : LInf T) :
    Continuous (indepLimitMap a b c U V) :=
  (lipschitzWith_indepLimitMap a b c U V).continuous

end LimitMap

/-! ### Linear images of centered Gaussian laws -/

section GaussianImage

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **The image of a centered Gaussian law under a linear map** of `ℝ^ι` to `ℝ^κ`:
`N(0, S) ∘ (v ↦ A v)⁻¹ = N(0, A S Aᵀ)`, for positive semidefinite `S`. -/
theorem map_multivariateGaussian_mulVec {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (A : Matrix κ ι ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) C).map
        (fun v => (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ κ)) =
      multivariateGaussian 0 (A * C * Aᵀ) := by
  have hC' : (A * C * Aᵀ).PosSemidef := by
    have := hC.mul_mul_conjTranspose_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hm : Continuous fun v : EuclideanSpace ℝ ι =>
      (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ κ) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hC', charFun_apply, integral_map hm.aemeasurable
    (by fun_prop)]
  have hin : ∀ v : EuclideanSpace ℝ ι,
      inner ℝ (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ κ) t =
        inner ℝ v (WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp) : EuclideanSpace ℝ ι) := fun v => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
  simp_rw [hin]
  rw [← charFun_apply, charFun_multivariateGaussian hC]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec t.ofLp A]

end GaussianImage

/-! ### The bootstrap process on a product class -/

section BootProcess

variable {𝒳 𝒴 S : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- `n^{-1/2} ∑ᵢ (uᵢ − K) = √n (n⁻¹ ∑ᵢ uᵢ − K)` for `n > 0`. -/
theorem inv_sqrt_mul_sum_sub_eq {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (K : ℝ) :
    (√(n : ℝ))⁻¹ * ∑ i, (u i - K) = √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, u i - K) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨r, hr, hrn, hrs⟩ : ∃ r : ℝ, 0 < r ∧ (n : ℝ) = r * r ∧ √(n : ℝ) = r :=
    ⟨√(n : ℝ), Real.sqrt_pos.2 hn', (Real.mul_self_sqrt hn'.le).symm, rfl⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hrs, hrn]
  field_simp

/-- `(ℙₙ × ℚₙ)(φ × ψ) = ℙₙφ ℚₙψ` for `n > 0`. -/
theorem integral_indepBootLaw_mul (z : ℕ → 𝒳 × 𝒴) {n : ℕ} (hn : 0 < n) {φ : 𝒳 → ℝ}
    {ψ : 𝒴 → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫ p, φ p.1 * ψ p.2 ∂indepBootLaw z n =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i).1) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (z i).2) := by
  rw [indepBootLaw, integral_prod_mul, integral_indepBootMarginalFst z hn hφ,
    integral_indepBootMarginalSnd z hn hψ]

open Classical in
/-- **The bootstrap process** `Ĝₙ = √n(Ĥₙ − ℙₙ × ℚₙ)` of Theorem 3.9.3 (p. 515) on the class
`{f'_s × g'_s : s ∈ S}`, at the bootstrap sample `x = ((X̂₁, Ŷ₁), …, (X̂ₙ, Ŷₙ))` drawn given the
data sequence `z`: `s ↦ n^{-1/2} ∑ᵢ (f'_s(X̂ᵢ) g'_s(Ŷᵢ) − (ℙₙ × ℚₙ)(f'_s × g'_s))`, as an
element of `ℓ^∞(S)` (`0` if this function is unbounded; under an envelope it is bounded,
`indepBootProc_apply`). -/
noncomputable def indepBootProc (f' : S → 𝒳 → ℝ) (g' : S → 𝒴 → ℝ) (z : ℕ → 𝒳 × 𝒴) (n : ℕ)
    (x : Fin n → 𝒳 × 𝒴) : LInf S :=
  if h : BddAbove (range fun s => ‖(√(n : ℝ))⁻¹ * ∑ i, (f' s (x i).1 * g' s (x i).2 -
      ∫ p, f' s p.1 * g' s p.2 ∂indepBootLaw z n)‖) then
    ⟨fun s => (√(n : ℝ))⁻¹ * ∑ i, (f' s (x i).1 * g' s (x i).2 -
      ∫ p, f' s p.1 * g' s p.2 ∂indepBootLaw z n), memℓp_infty_iff.2 h⟩
  else 0

/-- Under measurable envelopes `|f'_s| ≤ F`, `|g'_s| ≤ G`, `indepBootProc` is the bootstrap
process. -/
theorem indepBootProc_apply {f' : S → 𝒳 → ℝ} {g' : S → 𝒴 → ℝ} {F : 𝒳 → ℝ} {G : 𝒴 → ℝ}
    (hFm : Measurable F) (hGm : Measurable G) (hfF : ∀ s x, |f' s x| ≤ F x)
    (hgG : ∀ s y, |g' s y| ≤ G y) (z : ℕ → 𝒳 × 𝒴) (n : ℕ) (x : Fin n → 𝒳 × 𝒴) (s : S) :
    indepBootProc f' g' z n x s = (√(n : ℝ))⁻¹ * ∑ i, (f' s (x i).1 * g' s (x i).2 -
      ∫ p, f' s p.1 * g' s p.2 ∂indepBootLaw z n) := by
  have hI : Integrable (fun p : 𝒳 × 𝒴 => F p.1 * G p.2) (indepBootLaw z n) :=
    (integrable_indepBootMarginalFst z n hFm).mul_prod (integrable_indepBootMarginalSnd z n hGm)
  have hpt : ∀ s (p : 𝒳 × 𝒴), |f' s p.1 * g' s p.2| ≤ F p.1 * G p.2 := fun s p => by
    rw [abs_mul]
    exact mul_le_mul (hfF s p.1) (hgG s p.2) (abs_nonneg _) ((abs_nonneg _).trans (hfF s p.1))
  have hb : BddAbove (range fun s => ‖(√(n : ℝ))⁻¹ * ∑ i, (f' s (x i).1 * g' s (x i).2 -
      ∫ p, f' s p.1 * g' s p.2 ∂indepBootLaw z n)‖) := by
    refine ⟨(√(n : ℝ))⁻¹ * ∑ i, (F (x i).1 * G (x i).2 +
      ∫ p, F p.1 * G p.2 ∂indepBootLaw z n), ?_⟩
    rintro _ ⟨s, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add (hpt s (x i)) ?_)))
      (inv_nonneg.2 (Real.sqrt_nonneg _))
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hI (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hpt s p)
  simp only [indepBootProc, hb, ↓reduceDIte]; rfl

/-- **The decomposition of `Ẑₙ`** (proof of Theorem 3.9.3, p. 515), in terms of the bootstrap
process `Ĝₙ` (`indepBootProc`) on a class containing `f_t × g_t`, `f_t × 1` and `1 × g_t`
(at `jfg t`, `jf t`, `jg t`): for `n > 0`,
`Ẑₙ(f_t, g_t) = Ĝₙ(f_t × g_t) − Ĝₙ(f_t × 1) ℚₙg_t − ℙₙf_t Ĝₙ(1 × g_t)
  − n^{-1/2} Ĝₙ(f_t × 1) Ĝₙ(1 × g_t)`. -/
theorem sqrt_mul_bootIndep_eq {T : Type*} {f' : S → 𝒳 → ℝ} {g' : S → 𝒴 → ℝ} {F : 𝒳 → ℝ}
    {G : 𝒴 → ℝ} (hfm : ∀ s, Measurable (f' s)) (hgm : ∀ s, Measurable (g' s))
    (hFm : Measurable F) (hGm : Measurable G) (hfF : ∀ s x, |f' s x| ≤ F x)
    (hgG : ∀ s y, |g' s y| ≤ G y) {f : T → 𝒳 → ℝ} {g : T → 𝒴 → ℝ} {jfg jf jg : T → S}
    (hfa : ∀ t, f' (jfg t) = f t) (hga : ∀ t, g' (jfg t) = g t)
    (hfb : ∀ t, f' (jf t) = f t) (hgb : ∀ t, g' (jf t) = fun _ => 1)
    (hfc : ∀ t, f' (jg t) = fun _ => 1) (hgc : ∀ t, g' (jg t) = g t)
    (z : ℕ → 𝒳 × 𝒴) {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳 × 𝒴) (t : T) :
    √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, f t (x i).1 * g t (x i).2 -
        ((n : ℝ)⁻¹ * ∑ i, f t (x i).1) * ((n : ℝ)⁻¹ * ∑ i, g t (x i).2)) =
      indepBootProc f' g' z n x (jfg t) -
        indepBootProc f' g' z n x (jf t) * ((n : ℝ)⁻¹ * ∑ i : Fin n, g t (z i).2) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, f t (z i).1) * indepBootProc f' g' z n x (jg t) -
        (√(n : ℝ))⁻¹ * (indepBootProc f' g' z n x (jf t) * indepBootProc f' g' z n x (jg t)) := by
  have h1 : (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne']
  have hX : ∀ s, indepBootProc f' g' z n x s = √(n : ℝ) *
      ((n : ℝ)⁻¹ * ∑ i, f' s (x i).1 * g' s (x i).2 -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, f' s (z i).1) * ((n : ℝ)⁻¹ * ∑ i : Fin n, g' s (z i).2)) :=
    fun s => by
      rw [indepBootProc_apply hFm hGm hfF hgG, integral_indepBootLaw_mul z hn (hfm s) (hgm s),
        inv_sqrt_mul_sum_sub_eq hn]
  rw [hX, hX, hX]
  simp only [hfa, hga, hfb, hgb, hfc, hgc, mul_one, one_mul, h1]
  exact bootIndep_algebra (Nat.cast_pos.2 hn) _ _ _ _ _

end BootProcess

/-! ### Three-term linear combinations of coordinates -/

section Compress

variable {k : ℕ}

/-- The matrix of `v ↦ (∑_r κ_r(j) v_{(r, j)})_j` from `ℝ^{3k}` (indexed through
`Fin 3 × Fin k ≃ Fin (3k)`) to `ℝ^k`. -/
noncomputable def threeCombMatrix (κ : Fin 3 → Fin k → ℝ) : Matrix (Fin k) (Fin (3 * k)) ℝ :=
  Matrix.of fun j i => if (finProdFinEquiv.symm i).2 = j then κ (finProdFinEquiv.symm i).1 j
    else 0

theorem sum_threeCombMatrix_mul (κ : Fin 3 → Fin k → ℝ) (j : Fin k) (v : Fin (3 * k) → ℝ) :
    ∑ i, threeCombMatrix κ j i * v i = ∑ r, κ r j * v (finProdFinEquiv (r, j)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [threeCombMatrix, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem threeCombMatrix_mul_mul_transpose_apply (κ : Fin 3 → Fin k → ℝ)
    (M : Matrix (Fin (3 * k)) (Fin (3 * k)) ℝ) (j l : Fin k) :
    (threeCombMatrix κ * M * (threeCombMatrix κ)ᵀ) j l = ∑ r, ∑ r', κ r j * κ r' l *
      M (finProdFinEquiv (r, j)) (finProdFinEquiv (r', l)) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_threeCombMatrix_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, mul_comm (M _ _) (threeCombMatrix κ l _)]
  rw [sum_threeCombMatrix_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  ring

end Compress

/-! ### Theorem 3.9.3 for `Ẑₙ` -/

section IndepBootZ

variable {𝒳 𝒴 S T : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace S]

/-- **Theorem 3.9.3, second assertion** (van der Vaart and Wellner (2023), §3.9, pp. 515–516):
the bootstrap independence process `Ẑₙ = √n(Ĥₙ − P̂ₙ × Q̂ₙ)`,
`Ẑₙ(f_t, g_t) = √n(Ĥₙ(f_t × g_t) − P̂ₙf_t Q̂ₙg_t)`, converges to the limit of the independence
process under `P × Q`, given almost every data sequence.

Setting: `H` a law on `𝒳 × 𝒴` with marginals `P`, `Q`; `{f'_s × g'_s : s ∈ S}` a class
satisfying the hypotheses of `ae_weakConv_indepBoot` (the book's conditions on `𝓕 × 𝓖`, see
there for the deviations), containing `f_t × g_t`, `f_t × 1` and `1 × g_t` at `jfg t`, `jf t`,
`jg t` for every `t ∈ T`. `Zb z n x` is any element of `ℓ^∞(T)` with the defining values at the
bootstrap sample `x`.

Conclusion: there is a tight Borel law `ν` on `ℓ^∞(T)` whose marginals are centered Gaussian
with covariance `(P f_s f_t − Pf_s Pf_t)(Q g_s g_t − Qg_s Qg_t)` (the covariance of
`Z_{P×Q}`, p. 514) such that `Ẑₙ ⇝ ν` under the bootstrap laws `(ℙₙ × ℚₙ)ⁿ` for `H^∞`-almost
every data sequence `z`, under both the null hypothesis and alternatives.

**Proof** (the book's): `Ĝₙ ⇝ 𝔾_{P×Q}` on the class (`ae_weakConv_indepBoot`);
`Ẑₙ = Φ(Ĝₙ) + Rₙ` with `Φ = indepLimitMap` (`sqrt_mul_bootIndep_eq`), where
`‖Rₙ‖ ≤ ‖Ĝₙ‖ (sup_t |ℚₙg_t − Qg_t| + sup_t |ℙₙf_t − Pf_t|) + n^{-1/2} ‖Ĝₙ‖²` and the suprema
tend to zero almost surely by the Glivenko–Cantelli hypotheses; the Slutsky step
`weakConv_map_of_eventually_dist_le` concludes. The covariance of `Φ(𝔾_{P×Q})` is computed with
`map_multivariateGaussian_mulVec`. -/
theorem ae_weakConv_indepBootZ [Nonempty S] (hS : TotallyBounded (univ : Set S))
    (H : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure H] {f' : S → 𝒳 → ℝ} {g' : S → 𝒴 → ℝ}
    (hfm : ∀ s, Measurable (f' s)) (hgm : ∀ s, Measurable (g' s)) {F : 𝒳 → ℝ} {G : 𝒴 → ℝ}
    (hFm : Measurable F) (hGm : Measurable G)
    (hfF : ∀ s x, |f' s x| ≤ F x) (hgG : ∀ s y, |g' s y| ≤ G y)
    (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) H)
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) H)
    (hρ : ∀ s t, ∫ p, (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2
      ∂(H.map Prod.fst).prod (H.map Prod.snd) ≤ dist s t ^ 2)
    (hJ : Tendsto (uniformEntropyIntegral (range fun s (p : 𝒳 × 𝒴) => f' s p.1 * g' s p.2)
      (fun p => F p.1 * G p.2)) (𝓝[>] 0) (𝓝 0))
    (hsep : ∃ 𝓖 : Set (𝒳 × 𝒴 → ℝ), 𝓖 ⊆ range (fun s (p : 𝒳 × 𝒴) => f' s p.1 * g' s p.2) ∧
      𝓖.Countable ∧ ∀ s, ∃ φ : ℕ → 𝒳 × 𝒴 → ℝ, (∀ k, φ k ∈ 𝓖) ∧
        ∀ p, Tendsto (fun k => φ k p) atTop (𝓝 (f' s p.1 * g' s p.2)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (fun _ s (p : 𝒳 × 𝒴) => f' s p.1 * g' s p.2) n) δ) (x, e))
    (hGCff : IsGlivenkoCantelli H
      (range fun q : S × S => fun z : 𝒳 × 𝒴 => f' q.1 z.1 * f' q.2 z.1))
    (hGCgg : IsGlivenkoCantelli H
      (range fun q : S × S => fun z : 𝒳 × 𝒴 => g' q.1 z.2 * g' q.2 z.2))
    (hGCf : IsGlivenkoCantelli H (range fun s => fun z : 𝒳 × 𝒴 => f' s z.1))
    (hGCg : IsGlivenkoCantelli H (range fun s => fun z : 𝒳 × 𝒴 => g' s z.2))
    {f : T → 𝒳 → ℝ} {g : T → 𝒴 → ℝ} {jfg jf jg : T → S}
    (hfa : ∀ t, f' (jfg t) = f t) (hga : ∀ t, g' (jfg t) = g t)
    (hfb : ∀ t, f' (jf t) = f t) (hgb : ∀ t, g' (jf t) = fun _ => 1)
    (hfc : ∀ t, f' (jg t) = fun _ => 1) (hgc : ∀ t, g' (jg t) = g t)
    {Zb : (ℕ → 𝒳 × 𝒴) → ∀ n, (Fin n → 𝒳 × 𝒴) → LInf T}
    (hZb : ∀ z n x t, Zb z n x t = √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, f t (x i).1 * g t (x i).2 -
      ((n : ℝ)⁻¹ * ∑ i, f t (x i).1) * ((n : ℝ)⁻¹ * ∑ i, g t (x i).2))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → T) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ w, φ (coordVec c w) ∂ν =
          ∫ v, φ v ∂(multivariateGaussian 0 (Matrix.of fun j l =>
            ((∫ x, f (c j) x * f (c l) x ∂H.map Prod.fst) -
              (∫ x, f (c j) x ∂H.map Prod.fst) * ∫ x, f (c l) x ∂H.map Prod.fst) *
            ((∫ y, g (c j) y * g (c l) y ∂H.map Prod.snd) -
              (∫ y, g (c j) y ∂H.map Prod.snd) * ∫ y, g (c l) y ∂H.map Prod.snd)))) ∧
      ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        (Zb z) atTop ν := by
  set P := H.map Prod.fst
  set Q := H.map Prod.snd
  have hFP : Integrable (fun x => F x ^ 2) P :=
    (integrable_map_measure (hFm.pow_const 2).aestronglyMeasurable
      measurable_fst.aemeasurable).2 hF2
  have hGQ : Integrable (fun y => G y ^ 2) Q :=
    (integrable_map_measure (hGm.pow_const 2).aestronglyMeasurable
      measurable_snd.aemeasurable).2 hG2
  have hFL : MemLp F 2 P := (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 hFP
  have hGL : MemLp G 2 Q := (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).2 hGQ
  have hFi : Integrable F P := hFL.integrable one_le_two
  have hGi : Integrable G Q := hGL.integrable one_le_two
  have hsqP : ∀ s, Integrable (fun x => f' s x ^ 2) P := fun s =>
    hFP.mono' ((hfm s).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f' s x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfF s x) 2)
  have hsqQ : ∀ s, Integrable (fun y => g' s y ^ 2) Q := fun s =>
    hGQ.mono' ((hgm s).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (g' s y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgG s y) 2)
  -- the bounded centring functions `U(t) = Qg_t`, `V(t) = Pf_t`
  have hUb : ∀ t, |∫ y, g t y ∂Q| ≤ ∫ y, G y ∂Q := fun t => by
    rw [← Real.norm_eq_abs, ← hgc t]
    exact norm_integral_le_of_norm_le hGi (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hgG _ y)
  have hVb : ∀ t, |∫ x, f t x ∂P| ≤ ∫ x, F x ∂P := fun t => by
    rw [← Real.norm_eq_abs, ← hfb t]
    exact norm_integral_le_of_norm_le hFi (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hfF _ x)
  set U : LInf T := ⟨fun t => ∫ y, g t y ∂Q, memℓp_infty_iff.2 ⟨∫ y, G y ∂Q, by
    rintro _ ⟨t, rfl⟩; exact hUb t⟩⟩
  set V : LInf T := ⟨fun t => ∫ x, f t x ∂P, memℓp_infty_iff.2 ⟨∫ x, F x ∂P, by
    rintro _ ⟨t, rfl⟩; exact hVb t⟩⟩
  have hU : ∀ t, U t = ∫ y, g t y ∂Q := fun t => rfl
  have hV : ∀ t, V t = ∫ x, f t x ∂P := fun t => rfl
  set Φ := indepLimitMap jfg jf jg U V
  have hΦ : Continuous Φ := continuous_indepLimitMap jfg jf jg U V
  -- `Ĝₙ ⇝ 𝔾_{P×Q}` on the enlarged class
  obtain ⟨ν', hν', htν', hmν', -, hw'⟩ := ae_weakConv_indepBoot hS H hfm hgm hFm hGm hfF hgG
    hF2 hG2 hρ hJ hsep hmeas hGCff hGCgg hGCf hGCg
    (X := fun z n x => indepBootProc f' g' z n x)
    (fun z n x s => indepBootProc_apply hFm hGm hfF hgG z n x s)
  refine ⟨ν'.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 hν',
    isTight_map_of_continuous htν' hΦ, ?_, ?_⟩
  · -- the marginals
    intro k c φ
    set c' : Fin (3 * k) → S := fun i =>
      ![jfg, jf, jg] (finProdFinEquiv.symm i).1 (c (finProdFinEquiv.symm i).2)
    set κ : Fin 3 → Fin k → ℝ := ![fun _ => 1, fun j => -U (c j), fun j => -V (c j)]
    set A := threeCombMatrix κ
    set L : EuclideanSpace ℝ (Fin (3 * k)) → EuclideanSpace ℝ (Fin k) :=
      fun v => WithLp.toLp 2 (A *ᵥ v.ofLp)
    have hL : Continuous L :=
      (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
    have hcomp : ∀ w, coordVec c (Φ w) = L (coordVec c' w) := fun w => by
      ext j
      simp only [coordVec, L, Matrix.mulVec, dotProduct]
      rw [sum_threeCombMatrix_mul]
      simp only [c', Equiv.symm_apply_apply, Fin.sum_univ_three, κ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Φ,
        indepLimitMap_apply]
      ring
    -- the covariance matrix of the enlarged class and its image
    set C' : Matrix (Fin (3 * k)) (Fin (3 * k)) ℝ := Matrix.of fun i i' =>
      ∫ p, (f' (c' i) p.1 * g' (c' i) p.2 - ∫ q, f' (c' i) q.1 * g' (c' i) q.2 ∂P.prod Q) *
        (f' (c' i') p.1 * g' (c' i') p.2 - ∫ q, f' (c' i') q.1 * g' (c' i') q.2 ∂P.prod Q)
        ∂P.prod Q
    have hC' : C'.PosSemidef := by
      refine posSemidef_of_covariance (P := P.prod Q)
        (f := fun s (p : 𝒳 × 𝒴) => f' s p.1 * g' s p.2) (fun s => ?_) c'
      refine (memLp_two_iff_integrable_sq (((hfm s).comp measurable_fst).mul
        ((hgm s).comp measurable_snd)).aestronglyMeasurable).2 ?_
      show Integrable (fun p : 𝒳 × 𝒴 => (f' s p.1 * g' s p.2) ^ 2) (P.prod Q)
      simp_rw [mul_pow]
      exact (hsqP s).mul_prod (hsqQ s)
    have hentry : ∀ s s', ∫ p, (f' s p.1 * g' s p.2 - ∫ q, f' s q.1 * g' s q.2 ∂P.prod Q) *
        (f' s' p.1 * g' s' p.2 - ∫ q, f' s' q.1 * g' s' q.2 ∂P.prod Q) ∂P.prod Q =
        (∫ x, f' s x * f' s' x ∂P) * (∫ y, g' s y * g' s' y ∂Q) -
          ((∫ x, f' s x ∂P) * (∫ y, g' s y ∂Q)) * ((∫ x, f' s' x ∂P) * ∫ y, g' s' y ∂Q) :=
      fun s s' => integral_prod_centered_mul_eq (hfm s) (hfm s') (hgm s) (hgm s') (hsqP s)
        (hsqP s') (hsqQ s) (hsqQ s')
    have hmat : A * C' * Aᵀ = Matrix.of fun j l =>
        ((∫ x, f (c j) x * f (c l) x ∂P) - (∫ x, f (c j) x ∂P) * ∫ x, f (c l) x ∂P) *
        ((∫ y, g (c j) y * g (c l) y ∂Q) - (∫ y, g (c j) y ∂Q) * ∫ y, g (c l) y ∂Q) := by
      ext j l
      rw [threeCombMatrix_mul_mul_transpose_apply]
      simp only [C', Matrix.of_apply, hentry, Fin.sum_univ_three, c', κ,
        Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      simp only [hfa, hga, hfb, hgb, hfc, hgc, hU, hV, mul_one, one_mul, integral_const,
        probReal_univ, smul_eq_mul]
      ring
    rw [integral_map (f := fun w => φ (coordVec c w)) hΦ.aemeasurable
      (φ.continuous.comp (continuous_coordVec c)).aestronglyMeasurable]
    simp_rw [hcomp]
    have h1 := hmν' (3 * k) c' (φ.compContinuous ⟨L, hL⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h1
    rw [h1, ← integral_map hL.aemeasurable φ.continuous.aestronglyMeasurable]
    have h2 := map_multivariateGaussian_mulVec hC' A
    simp only [C'] at h2
    rw [h2, hmat]
  · -- almost sure convergence
    have hmapP : ∀ {φ : 𝒳 → ℝ}, Measurable φ → ∫ x, φ x ∂P = ∫ z, φ z.1 ∂H := fun hφ =>
      integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable
    have hmapQ : ∀ {φ : 𝒴 → ℝ}, Measurable φ → ∫ y, φ y ∂Q = ∫ z, φ z.2 ∂H := fun hφ =>
      integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable
    filter_upwards [hw', hGCf.ae_eventually_forall_abs_sub_le,
      hGCg.ae_eventually_forall_abs_sub_le] with z hz hA hB
    have hA' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, f t (z i).1 - V t| ≤ ε := fun ε hε =>
      (hA ε hε).mono fun n hn t => by
        have h := hn _ ⟨jf t, rfl⟩
        simp only [hfb] at h
        rwa [hV, hmapP (φ := f t) (hfb t ▸ hfm (jf t))]
    have hB' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, g t (z i).2 - U t| ≤ ε := fun ε hε =>
      (hB ε hε).mono fun n hn t => by
        have h := hn _ ⟨jg t, rfl⟩
        simp only [hgc] at h
        rwa [hU, hmapQ (φ := g t) (hgc t ▸ hgm (jg t))]
    refine weakConv_map_of_eventually_dist_le hz hΦ fun ε hε M => ?_
    set M' := max M 0 with hM'
    have hM'0 : 0 ≤ M' := le_max_right _ _
    set δ := ε / (3 * (M' + 1)) with hδdef
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hδM : M' * δ ≤ ε / 3 := by
      rw [hδdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsq : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * M' ^ 2) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (M' ^ 2)
      simpa using this
    filter_upwards [hA' δ hδ, hB' δ hδ, hsq.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 3 by
      positivity)), eventually_gt_atTop 0] with n hAn hBn hsqn hn x hx
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le hε.le fun t => ?_
    rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply, hZb,
      sqrt_mul_bootIndep_eq hfm hgm hFm hGm hfF hgG hfa hga hfb hgb hfc hgc z hn x t]
    simp only [Φ, indepLimitMap_apply]
    set Xb := indepBootProc f' g' z n x (jf t)
    set Xc := indepBootProc f' g' z n x (jg t)
    set r := (√(n : ℝ))⁻¹
    have hr : 0 ≤ r := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hXb : |Xb| ≤ M' := (abs_apply_le_norm _ _).trans (hx.trans (le_max_left _ _))
    have hXc : |Xc| ≤ M' := (abs_apply_le_norm _ _).trans (hx.trans (le_max_left _ _))
    have e : indepBootProc f' g' z n x (jfg t) - Xb * ((n : ℝ)⁻¹ * ∑ i : Fin n, g t (z i).2) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, f t (z i).1) * Xc - r * (Xb * Xc) -
        (indepBootProc f' g' z n x (jfg t) - Xb * U t - Xc * V t) =
        -(Xb * ((n : ℝ)⁻¹ * ∑ i : Fin n, g t (z i).2 - U t)) -
          Xc * ((n : ℝ)⁻¹ * ∑ i : Fin n, f t (z i).1 - V t) - r * (Xb * Xc) := by
      ring
    rw [e]
    have hXX : |Xb * Xc| ≤ M' ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hXb hXc (abs_nonneg _) hM'0
    calc |-(Xb * ((n : ℝ)⁻¹ * ∑ i : Fin n, g t (z i).2 - U t)) -
          Xc * ((n : ℝ)⁻¹ * ∑ i : Fin n, f t (z i).1 - V t) - r * (Xb * Xc)|
        ≤ |Xb| * |(n : ℝ)⁻¹ * ∑ i : Fin n, g t (z i).2 - U t| +
            |Xc| * |(n : ℝ)⁻¹ * ∑ i : Fin n, f t (z i).1 - V t| + r * |Xb * Xc| := by
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (le_of_eq ?_)) ?_)
          · rw [abs_neg, abs_mul, abs_mul]
          · rw [abs_mul, abs_of_nonneg hr]
      _ ≤ M' * δ + M' * δ + r * M' ^ 2 := by
          gcongr
          · exact hBn t
          · exact hAn t
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
      _ = ε := by ring

end IndepBootZ

/-! ### Upper quantiles of outer tails -/

section OuterQuantile

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The upper `α`-quantile of a statistic under outer probability**:
`inf {t : P*(T > t) ≤ α}` (the book's `ĉₙ = inf {t > 0 : P_{X̂,Ŷ}(K̂ₙ > t) ≤ α}`, p. 515, with
the conditional law replaced by the outer probability of the bootstrap laws). Junk value `0`
when the set is empty or unbounded below. -/
noncomputable def outerUpperQuantile (μ : Measure Ω) (K : Ω → ℝ) (α : ℝ) : ℝ :=
  sInf {t : ℝ | μ {ω | t < K ω} ≤ ENNReal.ofReal α}

/-- For a measurable statistic, `outerUpperQuantile` is the upper quantile of its law. -/
theorem outerUpperQuantile_eq_upperQuantile {μ : Measure Ω} {K : Ω → ℝ} (hK : Measurable K)
    (α : ℝ) : outerUpperQuantile μ K α = upperQuantile (μ.map K) α := by
  unfold outerUpperQuantile upperQuantile
  congr 1
  ext t
  rw [mem_ofPred_eq, mem_ofPred_eq, Measure.map_apply hK measurableSet_Ioi]
  rfl

/-- The outer upper quantile lies in `[a, b]` when `P*(T > b) ≤ α < P*(T > a)`. -/
theorem outerUpperQuantile_mem_Icc {μ : Measure Ω} {K : Ω → ℝ} {α a b : ℝ}
    (hb : μ {ω | b < K ω} ≤ ENNReal.ofReal α) (ha : ENNReal.ofReal α < μ {ω | a < K ω}) :
    outerUpperQuantile μ K α ∈ Icc a b := by
  have hlow : ∀ t ∈ {t : ℝ | μ {ω | t < K ω} ≤ ENNReal.ofReal α}, a ≤ t := by
    intro t ht
    by_contra h
    push Not at h
    refine absurd (le_trans (measure_mono ?_) ht) (not_le.2 ha)
    intro ω hω
    exact h.trans (show a < K ω from hω)
  exact ⟨le_csInf ⟨b, hb⟩ hlow, csInf_le ⟨a, hlow⟩ hb⟩

/-- **Convergence of critical values from weak convergence of the statistics** (the step
"`ĉₙ → inf {t : P(‖Z_{P×Q}‖ > t) ≤ α}`", p. 516, for one data sequence): if `Tα ⇝ L` and `L`
crosses `α` strictly at `c`, then `inf {t : P*(Tα > t) ≤ α} → c`. No measurability of `Tα` is
needed. -/
theorem tendsto_outerUpperQuantile_of_weakConv {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} {K : ∀ i, Ω i → ℝ} {L : Measure ℝ} [IsProbabilityMeasure L] {α c : ℝ}
    (hK : WeakConv μ K l L) (hc : IsStrictUpperQuantile L α c) :
    Tendsto (fun i => outerUpperQuantile (μ i) (K i) α) l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  -- the upper tail
  have hup : limsup (fun i => μ i {ω | K i ω ∈ Ici (c + ε / 2)}) l < ENNReal.ofReal α := by
    refine (hK.limsup_measure_le_of_isClosed isClosed_Ici).trans_lt
      (lt_of_le_of_lt (measure_mono fun x (hx : c + ε / 2 ≤ x) => ?_)
        (hc (ε / 4) (by positivity)).1)
    show c + ε / 4 < x
    linarith
  -- the lower tail
  have hlo : ENNReal.ofReal α < liminf (fun i => 1 - μ i {ω | K i ω ∉ Ioi (c - ε / 2)}) l :=
    (hc (ε / 2) hε2).2.trans_le (hK.le_liminf_one_sub_measure_of_isOpen isOpen_Ioi)
  filter_upwards [eventually_lt_of_limsup_lt hup, eventually_lt_of_lt_liminf hlo] with i h1 h2
  have hb : μ i {ω | c + ε / 2 < K i ω} ≤ ENNReal.ofReal α :=
    by
      refine le_trans (measure_mono ?_) h1.le
      intro ω hω
      exact (show c + ε / 2 < K i ω from hω).le
  have ha : ENNReal.ofReal α < μ i {ω | c - ε / 2 < K i ω} := by
    refine h2.trans_le ?_
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = μ i univ := measure_univ.symm
      _ ≤ μ i ({ω | c - ε / 2 < K i ω} ∪ {ω | K i ω ∉ Ioi (c - ε / 2)}) :=
          measure_mono fun ω _ => by
            by_cases h : c - ε / 2 < K i ω
            · exact Or.inl h
            · exact Or.inr h
      _ ≤ _ := measure_union_le _ _
  have hmem := outerUpperQuantile_mem_Icc hb ha
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hmem.1, hmem.2]

/-- Almost sure convergence of almost everywhere strongly measurable statistics gives
convergence in outer probability (the step from "`ĉₙ → c` almost surely" to the asymptotic
level, p. 516). -/
theorem tendstoOuterProb_of_ae_tendsto {μ : Measure Ω} [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ}
    {c : ℝ} (hYm : ∀ n, AEStronglyMeasurable (Y n) μ)
    (hY : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 c)) :
    TendstoOuterProb μ Y atTop fun _ => c := by
  have h := tendstoInMeasure_of_tendsto_ae (g := fun _ => c) hYm hY
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)) (fun _ => bot_le) fun n =>
      measure_mono fun ω (hω : ε < dist (Y n ω) c) => ?_
  show ENNReal.ofReal ε ≤ edist (Y n ω) c
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal hω.le

end OuterQuantile

/-! ### The bootstrap test of independence -/

section BootTest

variable {𝒳 𝒴 T : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **The bootstrap critical value** of the test of independence (p. 515):
`ĉₙ = inf {t : P*_{X̂,Ŷ}(K̂ₙ > t) ≤ α}`, `K̂ₙ = ‖Ẑₙ‖`, with the outer probability under the
bootstrap laws `(ℙₙ × ℚₙ)ⁿ` given the data sequence `z`. -/
noncomputable def indepBootCritVal (Zb : (ℕ → 𝒳 × 𝒴) → ∀ n, (Fin n → 𝒳 × 𝒴) → LInf T)
    (α : ℝ) (n : ℕ) (z : ℕ → 𝒳 × 𝒴) : ℝ :=
  outerUpperQuantile (Measure.pi fun _ : Fin n => indepBootLaw z n) (fun x => ‖Zb z n x‖) α

variable {H : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure H]
  {Zb : (ℕ → 𝒳 × 𝒴) → ∀ n, (Fin n → 𝒳 × 𝒴) → LInf T} {ν : Measure (LInf T)}
  [IsProbabilityMeasure ν] {α c : ℝ}

/-- **Convergence of the bootstrap critical values** (p. 516): if `Ẑₙ ⇝ ν` given almost every
data sequence (`ae_weakConv_indepBootZ`) and the law of `‖Z‖`, `Z ∼ ν`, crosses `α` strictly
at `c`, then `ĉₙ → c` given almost every data sequence. -/
theorem ae_tendsto_indepBootCritVal
    (hZ : ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
      (Zb z) atTop ν)
    (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c) :
    ∀ᵐ z ∂canonLaw H, Tendsto (fun n => indepBootCritVal Zb α n z) atTop (𝓝 c) := by
  have : IsProbabilityMeasure (ν.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.aemeasurable).2 inferInstance
  filter_upwards [hZ] with z hz
  exact tendsto_outerUpperQuantile_of_weakConv (hz.map continuous_norm) hc

/-- **The bootstrap critical values converge in outer probability** (and are therefore bounded
in outer probability, as the consistency results of `EmpiricalProcess.Statistics.TwoSampleTests`
require), when each `ĉₙ` is almost everywhere strongly measurable in the data. -/
theorem tendstoOuterProb_indepBootCritVal
    (hZ : ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
      (Zb z) atTop ν)
    (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c)
    (hĉm : ∀ n, AEStronglyMeasurable (indepBootCritVal Zb α n) (canonLaw H)) :
    TendstoOuterProb (canonLaw H) (indepBootCritVal Zb α) atTop fun _ => c :=
  tendstoOuterProb_of_ae_tendsto hĉm (ae_tendsto_indepBootCritVal hZ hc)

/-- **Asymptotic level of the bootstrap test of independence** (p. 516): let the test
statistics be `Kₙ = ‖Zₙ‖` for processes `Zₙ` of the data converging weakly to a tight law `ν₀`
with the same finite-dimensional laws as `ν` (under the null hypothesis `H = P × Q`, Theorem
3.9.1 gives this for the independence process with `ν₀` the law of `Z_{P×Q}`, whose marginals
are those of `ae_weakConv_indepBootZ`). If `ν` is tight, `Ẑₙ ⇝ ν` given almost every data
sequence, `‖Z‖` crosses `α` strictly at `c` without an atom there, and the `ĉₙ` are almost
everywhere strongly measurable, then `P*(Kₙ > ĉₙ) → α`. -/
theorem tendsto_measure_lt_indepBootCritVal
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hZ : ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
      (Zb z) atTop ν)
    (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c) (hatom : ν.map (‖·‖) {c} = 0)
    (hĉm : ∀ n, AEStronglyMeasurable (indepBootCritVal Zb α n) (canonLaw H))
    {Zn : ℕ → (ℕ → 𝒳 × 𝒴) → LInf T} {ν₀ : Measure (LInf T)} [IsProbabilityMeasure ν₀]
    (htν₀ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₀ K)
    (hmarg : ∀ k (c : Fin k → T) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ w, φ (coordVec c w) ∂ν₀ = ∫ w, φ (coordVec c w) ∂ν)
    (hZn : WeakConv (fun _ : ℕ => canonLaw H) Zn atTop ν₀) :
    Tendsto (fun n => canonLaw H {z | indepBootCritVal Zb α n z < ‖Zn n z‖}) atTop
      (𝓝 (ENNReal.ofReal α)) := by
  have : IsProbabilityMeasure (ν.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.aemeasurable).2 inferInstance
  have hν : ν₀ = ν := measure_eq_of_integral_coordVec_eq htν₀ htν hmarg
  subst hν
  rw [← hc.measure_Ioi_eq hatom]
  exact tendsto_measure_lt_of_weakConv (hZn.map continuous_norm)
    (tendstoOuterProb_indepBootCritVal hZ hc hĉm) hatom

/-- **Consistency of the bootstrap test of independence** (p. 516): if the test statistics
diverge in outer probability (`P*(Kₙ ≤ M) → 0` for every `M`; for the independence statistic
under an alternative with `‖H − P × Q‖_{𝓕×𝓖} > 0` this is
`tendsto_measure_norm_indepProc_add_smul_le`), then under the hypotheses of
`tendstoOuterProb_indepBootCritVal` the power `P*(Kₙ > ĉₙ)` tends to `1`. -/
theorem tendsto_measure_indepBootCritVal_lt_one
    (hZ : ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
      (Zb z) atTop ν)
    (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c)
    (hĉm : ∀ n, AEStronglyMeasurable (indepBootCritVal Zb α n) (canonLaw H))
    {Kn : ℕ → (ℕ → 𝒳 × 𝒴) → ℝ}
    (hK : ∀ M : ℝ, Tendsto (fun n => canonLaw H {z | Kn n z ≤ M}) atTop (𝓝 0)) :
    Tendsto (fun n => canonLaw H {z | indepBootCritVal Zb α n z < Kn n z}) atTop (𝓝 1) :=
  tendsto_measure_lt_one_of_tendsto_atTop hK
    (tendstoOuterProb_indepBootCritVal hZ hc hĉm).boundedInOuterProb

end BootTest

/-! ### Non-vacuity -/

section Examples

/-- A finite class of sets is a VC-class: a shattered set `s` has `2^{#s} ≤ #C` traces. -/
theorem isVCClass_of_finite {α : Type*} {C : Set (Set α)} (hC : C.Finite) : IsVCClass C := by
  classical
  refine ⟨hC.toFinset.card, fun s hs => ?_⟩
  have h1 : (trace C s).card ≤ hC.toFinset.card := by
    refine (Finset.card_le_card (t := hC.toFinset.image fun c => s.filter (· ∈ c)) ?_).trans
      Finset.card_image_le
    intro t ht
    obtain ⟨-, c, hc, hct⟩ := mem_trace.1 ht
    refine Finset.mem_image.2 ⟨c, hC.mem_toFinset.2 hc, ?_⟩
    ext a
    have := congrArg (a ∈ ·) hct
    simp only [mem_inter_iff, Finset.mem_coe, eq_iff_iff] at this
    simp only [Finset.mem_filter]
    exact this
  rw [hs.card_trace] at h1
  exact (Nat.lt_two_pow_self).le.trans h1

/-- **Non-vacuity of `ae_weakConv_indepBootZ`** (Theorem 3.9.3 for `Ẑₙ`): for an arbitrary law
`H` on `ℝ²` (dependence allowed), the one-point index set `T = Unit` with
`f = g = 1_{(−∞, 0]}`, and the enlarged class `S = Fin 3` of
`f × g`, `f × 1`, `1 × g`, satisfy all the hypotheses; so `Ẑₙ` converges, given almost every
data sequence, to a law with marginals `N(0, (p − p²)(q − q²))`, `p = P(−∞, 0]`,
`q = Q(−∞, 0]` (the integrals in the covariance are `p`, `p`, `q`, `q`), a nondegenerate limit
when `0 < p, q < 1`. The index set `T` has one point. Any `Zb` with the defining values exists,
since every function on `Unit` is bounded. -/
theorem ae_weakConv_indepBootZ_indicator_example (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    {Zb : (ℕ → ℝ × ℝ) → ∀ n, (Fin n → ℝ × ℝ) → LInf Unit}
    (hZb : ∀ z n x t, Zb z n x t = √(n : ℝ) *
      ((n : ℝ)⁻¹ * ∑ i, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (x i).1 *
          (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (x i).2 -
        ((n : ℝ)⁻¹ * ∑ i, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (x i).1) *
          ((n : ℝ)⁻¹ * ∑ i, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (x i).2))) :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      (∀ k (c : Fin k → Unit) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ w, φ (coordVec c w) ∂ν =
          ∫ v, φ v ∂(multivariateGaussian 0 (Matrix.of fun _ _ =>
            ((∫ x, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x *
                (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x ∂H.map Prod.fst) -
              (∫ x, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x ∂H.map Prod.fst) *
                ∫ x, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x ∂H.map Prod.fst) *
            ((∫ y, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) y *
                (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) y ∂H.map Prod.snd) -
              (∫ y, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) y ∂H.map Prod.snd) *
                ∫ y, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) y ∂H.map Prod.snd)))) ∧
      ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        (Zb z) atTop ν := by
  set ι : ℝ → ℝ := (Iic (0 : ℝ)).indicator fun _ => 1 with hι
  have hιm : Measurable ι := measurable_const.indicator measurableSet_Iic
  have hι01 : ∀ x, 0 ≤ ι x ∧ ι x ≤ 1 := fun x => by
    simp only [ι, indicator]; split_ifs <;> norm_num
  set f' : Fin 3 → ℝ → ℝ := ![ι, ι, fun _ => 1]
  set g' : Fin 3 → ℝ → ℝ := ![ι, fun _ => 1, ι]
  have hf'm : ∀ s, Measurable (f' s) := fun s => by
    fin_cases s
    · exact hιm
    · exact hιm
    · exact measurable_const
  have hg'm : ∀ s, Measurable (g' s) := fun s => by
    fin_cases s
    · exact hιm
    · exact measurable_const
    · exact hιm
  have hf'01 : ∀ s x, 0 ≤ f' s x ∧ f' s x ≤ 1 := fun s x => by
    fin_cases s
    · exact hι01 x
    · exact hι01 x
    · exact ⟨zero_le_one, le_rfl⟩
  have hg'01 : ∀ s y, 0 ≤ g' s y ∧ g' s y ≤ 1 := fun s y => by
    fin_cases s
    · exact hι01 y
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hι01 y
  have hf'1 : ∀ s x, |f' s x| ≤ 1 := fun s x => by
    rw [abs_of_nonneg (hf'01 s x).1]; exact (hf'01 s x).2
  have hg'1 : ∀ s y, |g' s y| ≤ 1 := fun s y => by
    rw [abs_of_nonneg (hg'01 s y).1]; exact (hg'01 s y).2
  set h : Fin 3 → ℝ × ℝ → ℝ := fun s p => f' s p.1 * g' s p.2
  have hhm : ∀ s, Measurable (h s) := fun s =>
    ((hf'm s).comp measurable_fst).mul ((hg'm s).comp measurable_snd)
  have hh01 : ∀ s p, 0 ≤ h s p ∧ h s p ≤ 1 := fun s p =>
    ⟨mul_nonneg (hf'01 s p.1).1 (hg'01 s p.2).1,
      by nlinarith [hf'01 s p.1, hg'01 s p.2]⟩
  have hGC : ∀ {𝓒 : Set (ℝ × ℝ → ℝ)}, 𝓒.Finite → (∀ c ∈ 𝓒, Measurable c) →
      (∀ c ∈ 𝓒, ∀ p, |c p| ≤ 1) → IsGlivenkoCantelli H 𝓒 := fun h𝓒 hm hc =>
    isGlivenkoCantelli_of_finite H h𝓒 hm measurable_const (integrable_const 1) hc
  let : MetricSpace (Fin 3) := MetricSpace.induced Fin.val Fin.val_injective inferInstance
  have hdist : ∀ s t : Fin 3, dist s t = |((s : ℕ) : ℝ) - (t : ℕ)| := fun s t => rfl
  have hff : ∀ q : Fin 3 × Fin 3, Measurable fun z : ℝ × ℝ => f' q.1 z.1 * f' q.2 z.1 :=
    fun q => ((hf'm _).comp measurable_fst).mul ((hf'm _).comp measurable_fst)
  have hgg : ∀ q : Fin 3 × Fin 3, Measurable fun z : ℝ × ℝ => g' q.1 z.2 * g' q.2 z.2 :=
    fun q => ((hg'm _).comp measurable_snd).mul ((hg'm _).comp measurable_snd)
  have hff1 : ∀ (q : Fin 3 × Fin 3) (z : ℝ × ℝ), |f' q.1 z.1 * f' q.2 z.1| ≤ 1 := fun q z => by
    rw [abs_mul]; nlinarith [hf'1 q.1 z.1, hf'1 q.2 z.1, abs_nonneg (f' q.1 z.1)]
  have hgg1 : ∀ (q : Fin 3 × Fin 3) (z : ℝ × ℝ), |g' q.1 z.2 * g' q.2 z.2| ≤ 1 := fun q z => by
    rw [abs_mul]; nlinarith [hg'1 q.1 z.2, hg'1 q.2 z.2, abs_nonneg (g' q.1 z.2)]
  have hρ : ∀ s t, ∫ p, (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2
      ∂(H.map Prod.fst).prod (H.map Prod.snd) ≤ dist s t ^ 2 := by
    intro s t
    by_cases hst : s = t
    · subst hst; simp
    · have hd : 1 ≤ dist s t := by
        rw [hdist]
        fin_cases s <;> fin_cases t <;> simp_all <;> norm_num
      have hle : ∀ p : ℝ × ℝ, (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2 ≤ 1 := fun p => by
        have := hh01 s p
        have := hh01 t p
        simp only [h] at *
        nlinarith
      have hint : Integrable (fun p : ℝ × ℝ => (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2)
          ((H.map Prod.fst).prod (H.map Prod.snd)) :=
        Integrable.of_bound (((hhm s).sub (hhm t)).pow_const 2).aestronglyMeasurable 1
          (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle p)
      calc _ ≤ ∫ _p, (1 : ℝ) ∂(H.map Prod.fst).prod (H.map Prod.snd) :=
            integral_mono hint (integrable_const 1) hle
        _ = 1 := by simp
        _ ≤ dist s t ^ 2 := by nlinarith
  obtain ⟨ν, hν, -, hm, hw⟩ := ae_weakConv_indepBootZ (S := Fin 3) (T := Unit)
    Set.finite_univ.totallyBounded H hf'm hg'm measurable_const measurable_const hf'1 hg'1
    (integrable_const _) (integrable_const _) hρ
    (tendsto_uniformEntropyIntegral_of_isVCClass (isVCClass_of_finite ((finite_range _).image _))
      (by rintro _ ⟨s, rfl⟩; exact hhm s) (measurable_const.mul measurable_const)
      (by rintro _ ⟨s, rfl⟩ p; rw [abs_of_nonneg (hh01 s p).1]; simpa using (hh01 s p).2))
    ⟨range h, subset_rfl, countable_range _,
      fun s => ⟨fun _ => h s, fun _ => mem_range_self s, fun _ => tendsto_const_nhds⟩⟩
    (fun n δ _ e => by
      simp only [indepSignedSup, closePairIncr]
      exact Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
        ((((hhm _).const_mul _).sub ((hhm _).const_mul _)).comp
          (measurable_pi_apply i)).const_mul _).eNorm)
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact hff q)
      (by rintro _ ⟨q, rfl⟩ p; exact hff1 q p))
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact hgg q)
      (by rintro _ ⟨q, rfl⟩ p; exact hgg1 q p))
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact (hf'm _).comp measurable_fst)
      (by rintro _ ⟨q, rfl⟩ p; exact hf'1 _ _))
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact (hg'm _).comp measurable_snd)
      (by rintro _ ⟨q, rfl⟩ p; exact hg'1 _ _))
    (f := fun _ => ι) (g := fun _ => ι) (jfg := fun _ => 0) (jf := fun _ => 1)
    (jg := fun _ => 2) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hZb
  exact ⟨ν, hν, hm, hw⟩

variable {𝒳 𝒴 T : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- The bootstrap critical value of the zero process is `0` for `α < 1`. -/
theorem indepBootCritVal_zero {α : ℝ} (hα1 : α < 1) (n : ℕ) (z : ℕ → 𝒳 × 𝒴) :
    indepBootCritVal (T := T) (fun _ _ _ => 0) α n z = 0 := by
  unfold indepBootCritVal
  have hpos : ∀ t : ℝ, t < 0 →
      {x : Fin n → 𝒳 × 𝒴 | t < ‖(0 : LInf T)‖} = univ := fun t ht => by
    rw [norm_zero]; exact eq_univ_of_forall fun _ => ht
  have hzero : {x : Fin n → 𝒳 × 𝒴 | (0 : ℝ) < ‖(0 : LInf T)‖} = ∅ := by
    rw [norm_zero]; exact eq_empty_of_forall_notMem fun _ hx => lt_irrefl (0 : ℝ) hx
  have hb : (Measure.pi fun _ : Fin n => indepBootLaw z n)
      {x | (0 : ℝ) < ‖(0 : LInf T)‖} ≤ ENNReal.ofReal α := by
    rw [hzero, measure_empty]; exact bot_le
  have ha : ∀ t : ℝ, t < 0 → ENNReal.ofReal α <
      (Measure.pi fun _ : Fin n => indepBootLaw z n) {x | t < ‖(0 : LInf T)‖} := fun t ht => by
    rw [hpos t ht, measure_univ]; exact ENNReal.ofReal_lt_one.2 hα1
  refine le_antisymm (outerUpperQuantile_mem_Icc hb (ha (-1) (by norm_num))).2 ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨a, h1, h2⟩ := exists_between hlt
  have := (outerUpperQuantile_mem_Icc hb (ha a h2)).1
  linarith

/-- **Non-vacuity of `ae_tendsto_indepBootCritVal` and `tendsto_measure_indepBootCritVal_lt_one`**
(degenerate: the bootstrap process is `0`, as for the classes `𝓕 = 𝓖 = {1}`, and the limit is
`δ₀`): for every `α ∈ (0, 1)` all hypotheses hold with `c = 0` and measurable (constant)
critical values, and the test with statistics `Kₙ = n` has power tending to `1`. A
non-degenerate example needs the strict crossing of the norm of a non-degenerate Gaussian limit,
which is not formalized; for the same reason `tendsto_measure_lt_indepBootCritVal` (which needs
no atom of `‖Z‖` at `c`) has no example here. -/
theorem tendsto_measure_indepBootCritVal_lt_one_zero_example (H : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure H] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ᵐ z ∂canonLaw H, Tendsto (fun n => indepBootCritVal (T := T) (fun _ _ _ => 0) α n z)
      atTop (𝓝 0)) ∧
    Tendsto (fun n => canonLaw H
      {z | indepBootCritVal (T := T) (fun _ _ _ => 0) α n z < (n : ℝ)}) atTop (𝓝 1) := by
  have hZ : ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
      (fun _ _ => (0 : LInf T)) atTop (Measure.dirac 0) :=
    Eventually.of_forall fun _ => weakConv_const_dirac 0
  have hc : IsStrictUpperQuantile ((Measure.dirac (0 : LInf T)).map (‖·‖)) α 0 := by
    rw [Measure.map_dirac' continuous_norm.measurable, norm_zero]
    exact isStrictUpperQuantile_dirac_zero hα0 hα1
  have hĉm : ∀ n, AEStronglyMeasurable (indepBootCritVal (T := T) (fun _ _ _ => 0) α n)
      (canonLaw H) := fun n => by
    have : indepBootCritVal (𝒳 := 𝒳) (𝒴 := 𝒴) (T := T) (fun _ _ _ => 0) α n = fun _ => 0 :=
      funext (indepBootCritVal_zero hα1 n)
    rw [this]
    exact aestronglyMeasurable_const
  refine ⟨ae_tendsto_indepBootCritVal (Zb := fun _ _ _ => 0) hZ hc,
    tendsto_measure_indepBootCritVal_lt_one (Zb := fun _ _ _ => 0) hZ hc hĉm fun M => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈M⌉₊] with n hn
  have : M < n := (Nat.le_ceil M).trans_lt (Nat.cast_lt.2 hn)
  rw [show {z : ℕ → 𝒳 × 𝒴 | (n : ℝ) ≤ M} = ∅ from
    eq_empty_of_forall_notMem fun _ hz => absurd hz (not_le.2 this), measure_empty]

end Examples

end EmpiricalProcess
