/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.RandomProjectionLimit
import EmpiricalProcess.Weak.RandomProjectionMatrix
import EmpiricalProcess.Weak.RandomProjectionMixture

/-!
# Random projections: Example 1.13.5 for general `p`

van der Vaart and Wellner (2023), Example 1.13.5 (random projection, p. 80), for every fixed
`p ≥ 1`. Let `Zₙ` have `p` independent standard Gaussian columns `z₁, …, z_p` in a
finite-dimensional inner product space `Eₙ` of dimension `dₙ → ∞` (the book: `Eₙ = ℝⁿ`, `Zₙ`
an `n × p` matrix with i.i.d. standard normal entries), independent of `Xₙ ∈ Eₙ` with law `μₙ`.
The coordinates of the projection of `Xₙ` onto the column space of `Zₙ` are
`Yₙ = (ZₙᵗZₙ)^{−1/2} Zₙᵗ Xₙ ∈ ℝᵖ`, whose conditional law given `Zₙ = z` is
`projCoordLaw μ n z`. The example asserts that `Yₙ | Zₙ ⇝ L` in probability for some `L` if and
only if the laws of `‖Xₙ‖² / dₙ` converge weakly and `⟨Xₙ, X̃ₙ⟩ / dₙ → 0` in probability for an
independent copy `X̃ₙ`; then `L` is the law of `R W`, for `R²` the weak limit of `‖Xₙ‖² / dₙ`
and `W` an independent standard normal vector in `ℝᵖ`.

## The proof (the book's steps)

1. Hoeffding's trick (Lemma 1.13.4) for random laws of the form "law of `Φₙ(Zₙ, X)`"
   (`condWeakConvOuterProb_map_iff`): the conditional convergence is equivalent to the weak
   convergence `(Yₙ, Ỹₙ) ⇝ L × L`, through characteristic functions on `ℝᵖ × ℝᵖ`.
2. The law of large numbers `dₙ⁻¹ ZₙᵗZₙ → I_p` (`tendsto_measure_entryDistOne_gram`) and the
   deterministic estimate `norm_projCoordVec_sub_le` give Slutsky's lemma with a random matrix
   factor (`WeakConv.of_tendsto_measure_dist_gt_mul_norm`, `weakConv_projCoord_pair_iff`):
   `(Yₙ, Ỹₙ)` and `dₙ^{−1/2}(Zₙᵗ Xₙ, Zₙᵗ X̃ₙ)` have the same weak limits.
3. Given `(Xₙ, X̃ₙ)` the latter `2p`-vector is centred Gaussian; by Fubini's theorem its
   characteristic function at `(s, t)` is `Ψₙ(‖s‖², ⟨s, t⟩, ‖t‖²)`
   (`charFun_scaledInnerVec_pair`).
4. The `p`-dimensional Gaussian-mixture criterion `tendsto_gaussMixGram_mul_iff` and Lévy's
   continuity theorem close the argument; the limit is identified through
   `charFun_rootMixVec`.

## Main declarations

* `condWeakConvOuterProb_map_iff`: Hoeffding's trick for random laws `law of Φₙ(Zₙ, X)`, for any
  measurable `Φₙ` into a finite-dimensional inner product space.
* `WeakConv.of_tendsto_measure_dist_gt_mul_norm`: Slutsky's lemma with a relative perturbation.
* `condWeakConv_projCoordLaw_iff`: **Example 1.13.5** for `p ≥ 1`.
* `condWeakConv_projCoordLaw_rootMixVec`: the "if" direction with the limit `R W`.
* `eq_rootMixVec_of_condWeakConv`: the limit is `R W` for `R² ∼ ρ`, the weak limit of the laws
  of `‖Xₙ‖² / dₙ`.

## Deviations

* The vectors live in finite-dimensional inner product spaces `Eₙ` with `dₙ = dim Eₙ → ∞`
  (the book: `Eₙ = ℝⁿ`); the normalization `n⁻¹` is `dₙ⁻¹`, expressed through the laws
  `scaledLaw μ n` of `Xₙ / √dₙ`.
* The Gaussian matrices are maps `Zₙ : Ω → Eₙᵖ` on one probability space whose laws are the
  products of `p` standard Gaussian laws on `Eₙ` (their joint law over `n` is irrelevant). The
  conditional law of `Yₙ` given `Zₙ` is the random law `projCoordLaw μ n (Zₙ ω)` (the library's
  random-law form of §1.13; independence of `Xₙ` and `Zₙ` is built into it). The book assumes
  `Zₙ` of rank `p` (true almost surely; not formalized), which is not needed: where `ZₙᵗZₙ` is
  singular, `(ZₙᵗZₙ)^{−1/2}` is the zero matrix, and that event lies in an event whose
  probability tends to zero.
* "`n⁻¹ ZₙᵗZₙ → I_p` in probability" is used in the entrywise distance
  `∑ᵢⱼ |(dₙ⁻¹ ZₙᵗZₙ − I_p)ᵢⱼ|`, and Slutsky's lemma is applied through the deterministic bound
  `norm_projCoordVec_sub_le` (from `‖(T − I) v‖ ≤ ‖(T² − I) v‖` for positive semidefinite `T`)
  rather than through continuity of `M ↦ M^{−1/2}`.
* For `p = 0` the conditions are not necessary (the coordinates are trivial); the equivalence
  assumes `p ≠ 0`, while the "if" direction `condWeakConv_projCoordLaw_rootMixVec` holds for
  every `p`.
* The joint convergence of the triple `n⁻¹(Xₙᵗ Xₙ, Xₙᵗ X̃ₙ, X̃ₙᵗ X̃ₙ)` (Problem 1.13.2) is
  replaced by the criterion `tendsto_gaussMixGram_mul_iff` for product limits, which is all the
  example needs.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set WithLp Matrix
open scoped RealInnerProductSpace BoundedContinuousFunction ENNReal

/-! ### Slutsky's lemma with a relative perturbation -/

section Slutsky

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {V : Type*} [NormedAddCommGroup V]
  [MeasurableSpace V] [OpensMeasurableSpace V]

/-- **Slutsky's lemma with a relative perturbation**: if `Wα ⇝ M` and
`d(W'α, Wα) ≤ ε ‖Wα‖` with outer probability tending to one, for every `ε > 0`, then
`W'α ⇝ M`. With `W'α = Aα Wα` for random matrices `Aα → I` in probability this is Slutsky's
lemma with a random matrix factor. -/
theorem WeakConv.of_tendsto_measure_dist_gt_mul_norm {W W' : ∀ i, Ω i → V} {M : Measure V}
    [IsProbabilityMeasure M] (h : WeakConv μ W l M)
    (hW : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ε * ‖W i ω‖ < dist (W' i ω) (W i ω)}) l (𝓝 0)) :
    WeakConv μ W' l M := by
  refine h.of_distTendstoOuterProb fun ε hε => ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hR : ∃ R : ℕ, M {w : V | (R : ℝ) + 1 ≤ ‖w‖} < η / 2 := by
    have hlim : Tendsto (fun R : ℕ => M {w : V | (R : ℝ) + 1 ≤ ‖w‖}) atTop (𝓝 0) := by
      have hanti : Antitone fun R : ℕ => {w : V | (R : ℝ) + 1 ≤ ‖w‖} := fun a b hab w hw => by
        simp only [mem_ofPred_eq] at hw ⊢
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith
      have hempty : ⋂ R : ℕ, {w : V | (R : ℝ) + 1 ≤ ‖w‖} = ∅ := by
        ext w
        simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
          not_le]
        obtain ⟨R, hR⟩ := exists_nat_gt ‖w‖
        exact ⟨R, by linarith⟩
      have := tendsto_measure_iInter_atTop (μ := M)
        (fun R => (measurableSet_le measurable_const measurable_norm).nullMeasurableSet)
        hanti ⟨0, measure_ne_top _ _⟩
      rwa [hempty, measure_empty] at this
    exact (hlim.eventually (gt_mem_nhds (ENNReal.half_pos hη.ne'))).exists
  obtain ⟨R, hRη⟩ := hR
  set F : Set V := {w | (R : ℝ) + 1 ≤ ‖w‖}
  have hF : IsClosed F := isClosed_le continuous_const continuous_norm
  have hRpos : (0 : ℝ) < R + 1 := by positivity
  have h1 : ∀ᶠ i in l, μ i {ω | W i ω ∈ F} < η / 2 :=
    eventually_lt_of_limsup_lt ((h.limsup_measure_le_of_isClosed hF).trans_lt hRη)
  have h2 : ∀ᶠ i in l,
      μ i {ω | ε / (R + 1) * ‖W i ω‖ < dist (W' i ω) (W i ω)} ≤ η / 2 :=
    (ENNReal.tendsto_nhds_zero.1 (hW _ (by positivity))) _ (ENNReal.half_pos hη.ne')
  filter_upwards [h1, h2] with i hi1 hi2
  calc μ i {ω | ε < dist (W i ω) (W' i ω)}
      ≤ μ i ({ω | W i ω ∈ F} ∪ {ω | ε / (R + 1) * ‖W i ω‖ < dist (W' i ω) (W i ω)}) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, mem_union] at hω ⊢
        by_contra hno
        push Not at hno
        obtain ⟨hW, hd⟩ := hno
        rw [dist_comm] at hω
        have : ε / (R + 1) * ‖W i ω‖ < ε / (R + 1) * (R + 1) :=
          mul_lt_mul_of_pos_left (not_le.1 hW) (by positivity)
        rw [div_mul_cancel₀ _ hRpos.ne'] at this
        linarith
    _ ≤ μ i {ω | W i ω ∈ F} + μ i {ω | ε / (R + 1) * ‖W i ω‖ < dist (W' i ω) (W i ω)} :=
        measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hi1.le hi2
    _ = η := ENNReal.add_halves η

omit [MeasurableSpace V] [OpensMeasurableSpace V] in
/-- A componentwise relative bound for pairs in `L²`-product norm. -/
theorem dist_toLp_prod_le {a a' b b' : V} {c : ℝ} (ha : ‖a' - a‖ ≤ c * ‖a‖)
    (hb : ‖b' - b‖ ≤ c * ‖b‖) :
    dist (toLp 2 (a', b')) (toLp 2 (a, b)) ≤ c * ‖(toLp 2 (a, b) : WithLp 2 (V × V))‖ := by
  have hc : 0 ≤ c ∨ (a = 0 ∧ b = 0) := by
    by_cases hc : 0 ≤ c
    · exact Or.inl hc
    · right
      push Not at hc
      constructor
      · by_contra h0
        have := norm_pos_iff.2 h0
        nlinarith [norm_nonneg (a' - a)]
      · by_contra h0
        have := norm_pos_iff.2 h0
        nlinarith [norm_nonneg (b' - b)]
  rcases hc with hc | ⟨rfl, rfl⟩
  · rw [dist_eq_norm, ← toLp_sub]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    simp only [WithLp.fst, WithLp.snd, Prod.fst_sub, Prod.snd_sub]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow] at h1 h2
    nlinarith
  · simp only [sub_zero] at ha hb
    have ha' : a' = 0 := norm_le_zero_iff.1 (by simpa using ha)
    have hb' : b' = 0 := norm_le_zero_iff.1 (by simpa using hb)
    simp [ha', hb']

end Slutsky

/-! ### Hoeffding's trick for random laws of the form `law of Φ(s, X)` -/

section Hoeffding

variable {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)] {X : ℕ → Type*}
  [∀ n, MeasurableSpace (X n)] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The joint law of `(Z, X, X̃)` with `Z ∼ νₙ` and `X, X̃ ∼ μₙ`, independent. -/
noncomputable def pairSample (ν : ∀ n, Measure (S n)) (μ : ∀ n, Measure (X n)) (n : ℕ) :
    Measure (S n × (X n × X n)) :=
  (ν n).prod ((μ n).prod (μ n))

/-- The pair `(Φ(z, x), Φ(z, x̃))` in the `L²` product `V × V`. -/
noncomputable def pairMap (Φ : ∀ n, S n → X n → V) (n : ℕ) (q : S n × (X n × X n)) :
    WithLp 2 (V × V) :=
  toLp 2 (Φ n q.1 q.2.1, Φ n q.1 q.2.2)

/-- The product `f(v₁) g(v₂)` on `V × V`. -/
noncomputable def pairMul (f g : V → ℝ) (v : WithLp 2 (V × V)) : ℝ := f (ofLp v).1 * g (ofLp v).2

instance {ν : ∀ n, Measure (S n)} {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (ν n)]
    [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) : IsProbabilityMeasure (pairSample ν μ n) := by
  unfold pairSample; infer_instance

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
theorem pairSample_fst {ν : ∀ n, Measure (S n)} {μ : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) (T : Set (S n)) :
    pairSample ν μ n {q | q.1 ∈ T} = ν n T := by
  have : {q : S n × (X n × X n) | q.1 ∈ T} = T ×ˢ univ := by ext q; simp
  rw [this, pairSample, Measure.prod_prod, measure_univ, mul_one]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem measurable_pairMap {Φ : ∀ n, S n → X n → V}
    (hΦ : ∀ n, Measurable fun q : S n × X n => Φ n q.1 q.2) (n : ℕ) :
    Measurable (pairMap Φ n) :=
  (MeasurableEquiv.toLp 2 (V × V)).measurable.comp (Measurable.prodMk
    ((hΦ n).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    ((hΦ n).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

/-- `e^{i⟨v, t⟩}` on `V × V` in terms of products of `cos` and `sin` of `⟨v₁, t₁⟩`, `⟨v₂, t₂⟩`. -/
theorem charFun_eq_pairMul (J : Measure (WithLp 2 (V × V))) [IsProbabilityMeasure J]
    (t : WithLp 2 (V × V)) :
    charFun J t =
      ((∫ v, pairMul (fun a => Real.cos ⟪a, (ofLp t).1⟫) (fun b => Real.cos ⟪b, (ofLp t).2⟫) v
          ∂J - ∫ v, pairMul (fun a => Real.sin ⟪a, (ofLp t).1⟫)
            (fun b => Real.sin ⟪b, (ofLp t).2⟫) v ∂J : ℝ) : ℂ) +
        ((∫ v, pairMul (fun a => Real.sin ⟪a, (ofLp t).1⟫) (fun b => Real.cos ⟪b, (ofLp t).2⟫) v
          ∂J + ∫ v, pairMul (fun a => Real.cos ⟪a, (ofLp t).1⟫)
            (fun b => Real.sin ⟪b, (ofLp t).2⟫) v ∂J : ℝ) : ℂ) * Complex.I := by
  have hb : ∀ (f g : V → ℝ), Continuous f → Continuous g → (∀ x, |f x| ≤ 1) →
      (∀ x, |g x| ≤ 1) → Integrable (pairMul f g) J := fun f g hf hg hf1 hg1 =>
    Integrable.of_bound (by unfold pairMul; fun_prop) 1 (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, pairMul, abs_mul]
      calc |f (ofLp v).1| * |g (ofLp v).2| ≤ 1 * 1 :=
            mul_le_mul (hf1 _) (hg1 _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  set t1 := (ofLp t).1
  set t2 := (ofLp t).2
  have hc : ∀ s : V, Continuous fun a : V => Real.cos ⟪a, s⟫ := fun s => by fun_prop
  have hs : ∀ s : V, Continuous fun a : V => Real.sin ⟪a, s⟫ := fun s => by fun_prop
  have hc1 : ∀ (s a : V), |Real.cos ⟪a, s⟫| ≤ 1 := fun s a => Real.abs_cos_le_one _
  have hs1 : ∀ (s a : V), |Real.sin ⟪a, s⟫| ≤ 1 := fun s a => Real.abs_sin_le_one _
  rw [charFun_apply]
  rw [show ((∫ v, pairMul (fun a => Real.cos ⟪a, t1⟫) (fun b => Real.cos ⟪b, t2⟫) v ∂J -
      ∫ v, pairMul (fun a => Real.sin ⟪a, t1⟫) (fun b => Real.sin ⟪b, t2⟫) v ∂J : ℝ) : ℂ) =
      ∫ v, ((pairMul (fun a => Real.cos ⟪a, t1⟫) (fun b => Real.cos ⟪b, t2⟫) v -
        pairMul (fun a => Real.sin ⟪a, t1⟫) (fun b => Real.sin ⟪b, t2⟫) v : ℝ) : ℂ) ∂J by
    rw [integral_complex_ofReal, integral_sub (hb _ _ (hc t1) (hc t2) (hc1 t1) (hc1 t2))
      (hb _ _ (hs t1) (hs t2) (hs1 t1) (hs1 t2))]]
  rw [show ((∫ v, pairMul (fun a => Real.sin ⟪a, t1⟫) (fun b => Real.cos ⟪b, t2⟫) v ∂J +
      ∫ v, pairMul (fun a => Real.cos ⟪a, t1⟫) (fun b => Real.sin ⟪b, t2⟫) v ∂J : ℝ) : ℂ) =
      ∫ v, ((pairMul (fun a => Real.sin ⟪a, t1⟫) (fun b => Real.cos ⟪b, t2⟫) v +
        pairMul (fun a => Real.cos ⟪a, t1⟫) (fun b => Real.sin ⟪b, t2⟫) v : ℝ) : ℂ) ∂J by
    rw [integral_complex_ofReal, integral_add (hb _ _ (hs t1) (hc t2) (hs1 t1) (hc1 t2))
      (hb _ _ (hc t1) (hs t2) (hc1 t1) (hs1 t2))]]
  rw [← integral_mul_const, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have hθ : ⟪v, t⟫ = ⟪(ofLp v).1, t1⟫ + ⟪(ofLp v).2, t2⟫ := by
      simp [WithLp.prod_inner_apply, t1, t2]
    simp only
    rw [hθ]
    apply Complex.ext
    · simp only [Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, pairMul, Real.cos_add]
      ring
    · simp only [Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, pairMul, Real.sin_add]
      ring
  · exact (hb _ _ (hc t1) (hc t2) (hc1 t1) (hc1 t2)).sub (hb _ _ (hs t1) (hs t2) (hs1 t1)
      (hs1 t2)) |>.ofReal
  · exact ((hb _ _ (hs t1) (hc t2) (hs1 t1) (hc1 t2)).add (hb _ _ (hc t1) (hs t2) (hc1 t1)
      (hs1 t2))).ofReal.mul_const _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem lipschitzWith_cos_inner (s : V) : LipschitzWith ‖s‖₊ fun a : V => Real.cos ⟪a, s⟫ :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simp only [coe_nnNorm, dist_eq_norm]
    calc |Real.cos ⟪a, s⟫ - Real.cos ⟪b, s⟫| ≤ |⟪a, s⟫ - ⟪b, s⟫| := Real.abs_cos_sub_cos_le _ _
      _ = |⟪a - b, s⟫| := by rw [inner_sub_left]
      _ ≤ ‖a - b‖ * ‖s‖ := abs_real_inner_le_norm _ _
      _ = ‖s‖ * ‖a - b‖ := mul_comm _ _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem lipschitzWith_sin_inner (s : V) : LipschitzWith ‖s‖₊ fun a : V => Real.sin ⟪a, s⟫ :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simp only [coe_nnNorm, dist_eq_norm]
    calc |Real.sin ⟪a, s⟫ - Real.sin ⟪b, s⟫| ≤ |⟪a, s⟫ - ⟪b, s⟫| := Real.abs_sin_sub_sin_le _ _
      _ = |⟪a - b, s⟫| := by rw [inner_sub_left]
      _ ≤ ‖a - b‖ * ‖s‖ := abs_real_inner_le_norm _ _
      _ = ‖s‖ * ‖a - b‖ := mul_comm _ _

theorem integral_pairMul_map_prod {L : Measure V} [IsProbabilityMeasure L] {f g : V → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ v, pairMul f g v ∂((L.prod L).map (toLp 2)) = (∫ x, f x ∂L) * ∫ y, g y ∂L := by
  have hm : Measurable (toLp 2 : V × V → WithLp 2 (V × V)) :=
    (MeasurableEquiv.toLp 2 (V × V)).measurable
  rw [integral_map hm.aemeasurable (by unfold pairMul; fun_prop)]
  exact integral_prod_mul f g

variable {ν : ∀ n, Measure (S n)} [∀ n, IsProbabilityMeasure (ν n)] {μ : ∀ n, Measure (X n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Φ : ∀ n, S n → X n → V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [∀ n, IsProbabilityMeasure (ν n)] in
theorem aestronglyMeasurable_integral_comp
    (hΦ : ∀ n, Measurable fun q : S n × X n => Φ n q.1 q.2) {f : V → ℝ} (hf : Continuous f)
    (n : ℕ) (ρ : Measure (S n)) :
    AEStronglyMeasurable (fun s => ∫ x, f (Φ n s x) ∂μ n) ρ :=
  ((hf.measurable.comp (hΦ n)).stronglyMeasurable.integral_prod_right' (ν := μ n)
    ).aestronglyMeasurable

/-- **The moment identity of Hoeffding's trick** (display (1.13.3)): for `Z ∼ νₙ` and the random
law `κₙ = law of Φₙ(Zₙ, X)` with `X ∼ μₙ` independent of `Zₙ`,
`E[∫ f dκₙ · ∫ g dκₙ] = E f(Φₙ(Z, X)) g(Φₙ(Z, X̃))`. -/
theorem integral_mul_integral_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Z : Ω → S n} (hZ : HasLaw Z (ν n) P)
    (hΦ : ∀ n, Measurable fun q : S n × X n => Φ n q.1 q.2) {f g : V → ℝ} (hf : Continuous f)
    (hg : Continuous g) {Cf Cg : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hgb : ∀ x, |g x| ≤ Cg) :
    ∫ ω, (∫ y, f y ∂(μ n).map (Φ n (Z ω))) * ∫ y, g y ∂(μ n).map (Φ n (Z ω)) ∂P =
      ∫ v, pairMul f g v ∂((pairSample ν μ n).map (pairMap Φ n)) := by
  have hΦs : ∀ s, Measurable (Φ n s) := fun s =>
    (hΦ n).comp (measurable_const.prodMk measurable_id)
  have hmap : ∀ (h : V → ℝ), Continuous h → ∀ s,
      ∫ y, h y ∂(μ n).map (Φ n s) = ∫ x, h (Φ n s x) ∂μ n := fun h hh s =>
    integral_map (hΦs s).aemeasurable hh.aestronglyMeasurable
  simp_rw [hmap f hf, hmap g hg]
  set G : S n → ℝ := fun s => (∫ x, f (Φ n s x) ∂μ n) * ∫ y, g (Φ n s y) ∂μ n
  have hG : AEStronglyMeasurable G (ν n) :=
    (aestronglyMeasurable_integral_comp hΦ hf n _).mul
      (aestronglyMeasurable_integral_comp hΦ hg n _)
  have e1 := hZ.integral_comp hG
  simp only [Function.comp_def, G] at e1
  have hcont : Continuous (pairMul f g) := by unfold pairMul; fun_prop
  rw [e1, integral_map (measurable_pairMap hΦ n).aemeasurable hcont.aestronglyMeasurable,
    pairSample, integral_prod (fun q => pairMul f g (pairMap Φ n q)) (Integrable.of_bound
      (hcont.measurable.comp (measurable_pairMap hΦ n)).aestronglyMeasurable (Cf * Cg)
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, pairMul, abs_mul]
        exact mul_le_mul (hfb _) (hgb _) (abs_nonneg _) ((abs_nonneg _).trans (hfb 0))))]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [pairMul, pairMap, ofLp_toLp]
  exact (integral_prod_mul (fun x => f (Φ n s x)) fun y => g (Φ n s y)).symm

/-- **Hoeffding's trick for random laws of the form "law of `Φₙ(Zₙ, X)`"** (Lemma 1.13.4 as used
in Example 1.13.5, p. 80): for `Zₙ ∼ νₙ` and `X, X̃ ∼ μₙ` independent of `Zₙ` and of each other,
the conditional laws `κₙ = law of Φₙ(Zₙ, X)` given `Zₙ` converge to `L` in outer probability if
and only if the pairs `(Φₙ(Zₙ, X), Φₙ(Zₙ, X̃))` converge weakly to `L × L` in `V × V`. The
direction "⇒" goes through characteristic functions, whose real and imaginary parts are sums of
products `f(v₁) g(v₂)` of bounded Lipschitz functions. -/
theorem condWeakConvOuterProb_map_iff (hΦ : ∀ n, Measurable fun q : S n × X n => Φ n q.1 q.2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ∀ n, Ω → S n}
    (hZ : ∀ n, HasLaw (Z n) (ν n) P) {L : Measure V} [IsProbabilityMeasure L] :
    CondWeakConvOuterProb P (fun n ω => (μ n).map (Φ n (Z n ω))) atTop L ↔
      WeakConv (pairSample ν μ) (pairMap Φ) atTop ((L.prod L).map (toLp 2)) := by
  have hΦs : ∀ n s, Measurable (Φ n s) := fun n s =>
    (hΦ n).comp (measurable_const.prodMk measurable_id)
  have hm : ∀ n (f : V → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂(μ n).map (Φ n (Z n ω))) P := by
    rintro n f - ⟨K, hK⟩
    have e : ∀ ω, ∫ x, f x ∂(μ n).map (Φ n (Z n ω)) = ∫ x, f (Φ n (Z n ω) x) ∂μ n := fun ω =>
      integral_map (hΦs n _).aemeasurable hK.continuous.aestronglyMeasurable
    simp_rw [e]
    have := aestronglyMeasurable_integral_comp (μ := μ) hΦ hK.continuous n (ν n)
    rw [← (hZ n).map_eq] at this
    exact this.comp_aemeasurable (hZ n).aemeasurable
  constructor
  · intro h
    rw [weakConv_iff_tendsto_charFun (measurable_pairMap hΦ)]
    intro t
    have key : ∀ f g : V → ℝ, (∀ x, |f x| ≤ 1) → (∃ K, LipschitzWith K f) →
        (∀ x, |g x| ≤ 1) → (∃ K, LipschitzWith K g) →
        Tendsto (fun n => ∫ v, pairMul f g v ∂((pairSample ν μ n).map (pairMap Φ n))) atTop
          (𝓝 (∫ v, pairMul f g v ∂((L.prod L).map (toLp 2)))) := by
      rintro f g hf1 ⟨Kf, hKf⟩ hg1 ⟨Kg, hKg⟩
      rw [integral_pairMul_map_prod hKf.continuous hKg.continuous]
      refine (h.tendsto_integral_mul_integral h ⟨1, hf1⟩ ⟨Kf, hKf⟩ ⟨1, hg1⟩ ⟨Kg, hKg⟩
        fun n => (hm n f ⟨1, hf1⟩ ⟨Kf, hKf⟩).mul (hm n g ⟨1, hg1⟩ ⟨Kg, hKg⟩)).congr fun n => ?_
      exact integral_mul_integral_map_eq (hZ n) hΦ hKf.continuous hKg.continuous hf1 hg1
    have hc := fun s => (⟨_, lipschitzWith_cos_inner s⟩ : ∃ K, LipschitzWith K
      fun a : V => Real.cos ⟪a, s⟫)
    have hs := fun s => (⟨_, lipschitzWith_sin_inner s⟩ : ∃ K, LipschitzWith K
      fun a : V => Real.sin ⟪a, s⟫)
    have hc1 : ∀ (s a : V), |Real.cos ⟪a, s⟫| ≤ 1 := fun s a => Real.abs_cos_le_one _
    have hs1 : ∀ (s a : V), |Real.sin ⟪a, s⟫| ≤ 1 := fun s a => Real.abs_sin_le_one _
    rw [charFun_eq_pairMul _ t]
    refine Tendsto.congr (fun n => (charFun_eq_pairMul _ t).symm) ?_
    exact (((key _ _ (hc1 _) (hc _) (hc1 _) (hc _)).sub
      (key _ _ (hs1 _) (hs _) (hs1 _) (hs _))).ofReal).add
      ((((key _ _ (hs1 _) (hs _) (hc1 _) (hc _)).add
        (key _ _ (hc1 _) (hc _) (hs1 _) (hs _))).ofReal).mul_const _)
  · intro hW
    have hL : IsTightMeasureSet {L} := isTightMeasureSet_singleton
    refine (condWeakConvOuterProb_of_tendsto_integral_mul_self (L₂ := L) hL hm
      fun f g hfb hfl hgb hgl => ?_).2
    obtain ⟨Cf, hCf⟩ := hfb
    obtain ⟨Cg, hCg⟩ := hgb
    obtain ⟨Kf, hKf⟩ := hfl
    obtain ⟨Kg, hKg⟩ := hgl
    have hcont : Continuous (pairMul f g) := by
      have := hKf.continuous; have := hKg.continuous; unfold pairMul; fun_prop
    set F : WithLp 2 (V × V) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (pairMul f g) hcont (Cf * Cg) fun v => by
        rw [Real.norm_eq_abs, pairMul, abs_mul]
        exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) ((abs_nonneg _).trans (hCf 0))
    have := hW F
    rw [← integral_pairMul_map_prod hKf.continuous hKg.continuous]
    refine this.congr fun n => ?_
    rw [outerExp_eq_integral (isBoundedMap_comp F _)
        (F.continuous.measurable.comp (measurable_pairMap hΦ n)),
      integral_mul_integral_map_eq (hZ n) hΦ hKf.continuous hKg.continuous hCf hCg,
      integral_map (measurable_pairMap hΦ n).aemeasurable hcont.aestronglyMeasurable]
    rfl

end Hoeffding

/-! ### The projection coordinates for general `p` -/

section Example

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  {p : ℕ}

/-- The law of the coordinates `(ZᵗZ)^{−1/2} Zᵗ Xₙ` for `Xₙ ∼ μₙ` and fixed `Z = z`: the
conditional law of the projection coordinates `Yₙ` given `Zₙ = z`. -/
noncomputable def projCoordLaw (μ : ∀ n, Measure (E n)) (n : ℕ) (z : Fin p → E n) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  (μ n).map (projCoordVec z)

/-- The vector `dₙ^{−1/2} Zᵗ x`, `dₙ = dim Eₙ`. -/
noncomputable def scaledInnerVec (n : ℕ) (z : Fin p → E n) (x : E n) :
    EuclideanSpace ℝ (Fin p) :=
  (√(Module.finrank ℝ (E n) : ℝ))⁻¹ • innerVec z x

theorem measurable_scaledInnerVec (n : ℕ) :
    Measurable fun q : (Fin p → E n) × E n => scaledInnerVec n q.1 q.2 := by
  have e : (fun q : (Fin p → E n) × E n => scaledInnerVec n q.1 q.2) = fun q =>
      (√(Module.finrank ℝ (E n) : ℝ))⁻¹ • toLp 2 fun i => ⟪q.1 i, q.2⟫ := rfl
  have h0 : Measurable fun q : (Fin p → E n) × E n => fun i : Fin p => ⟪q.1 i, q.2⟫ :=
    measurable_pi_iff.2 fun i => by fun_prop
  rw [e]
  exact (continuous_const_smul ((√(Module.finrank ℝ (E n) : ℝ))⁻¹)).measurable.comp
    ((MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurable.comp h0)

theorem measurable_projCoordVec_left (n : ℕ) (z : Fin p → E n) :
    Measurable (projCoordVec (F := E n) z) :=
  (measurable_projCoordVec (p := p) (F := E n) :
    Measurable (Function.uncurry projCoordVec)).of_uncurry_left

instance {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ)
    (z : Fin p → E n) : IsProbabilityMeasure (projCoordLaw μ n z) := by
  unfold projCoordLaw; infer_instance

variable {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- **The characteristic function of the conditionally Gaussian `2p`-vector** (Example 1.13.5,
p. 80, with Fubini's theorem): the characteristic function of the law of
`dₙ^{−1/2}(Zₙᵗ Xₙ, Zₙᵗ X̃ₙ)` at `(s, t)` is
`Ψₙ(‖s‖², ⟨s, t⟩, ‖t‖²) = E exp(−(‖s‖² ‖xₙ‖² + 2 ⟨s, t⟩ ⟨xₙ, x̃ₙ⟩ + ‖t‖² ‖x̃ₙ‖²) / 2)` for
`xₙ = Xₙ / √dₙ`. -/
theorem charFun_scaledInnerVec_pair (n : ℕ) (t : WithLp 2 (EuclideanSpace ℝ (Fin p) ×
    EuclideanSpace ℝ (Fin p))) :
    charFun ((pairSample (fun n => Measure.pi fun _ : Fin p => stdGaussian (E n)) μ n).map
      (pairMap (fun n => scaledInnerVec (E := E) n) n)) t =
      (gaussMixGram (scaledLaw μ) n (‖(ofLp t).1‖ ^ 2) ⟪(ofLp t).1, (ofLp t).2⟫
        (‖(ofLp t).2‖ ^ 2) : ℂ) := by
  set a : ℝ := (√(Module.finrank ℝ (E n) : ℝ))⁻¹
  set s : Fin p → ℝ := ofLp (ofLp t).1
  set u : Fin p → ℝ := ofLp (ofLp t).2
  have hinner : ∀ q : (Fin p → E n) × (E n × E n),
      ⟪pairMap (fun n => scaledInnerVec (E := E) n) n q, t⟫ =
        ∑ i, (s i * ⟪q.1 i, a • q.2.1⟫ + u i * ⟪q.1 i, a • q.2.2⟫) := by
    intro q
    simp only [pairMap, scaledInnerVec, innerVec, WithLp.prod_inner_apply,
      PiLp.inner_apply, inner_smul_right, ← Finset.sum_add_distrib, s, u, a]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hs : ∑ i, s i ^ 2 = ‖(ofLp t).1‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
  have hu : ∑ i, u i ^ 2 = ‖(ofLp t).2‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
  have hsu : ∑ i, s i * u i = ⟪(ofLp t).1, (ofLp t).2⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, s, u]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [charFun_apply, integral_map (measurable_pairMap (fun n => measurable_scaledInnerVec n)
    n).aemeasurable (by fun_prop)]
  simp_rw [hinner]
  rw [pairSample, integral_prod_symm _ (Integrable.of_bound (by fun_prop) 1 (ae_of_all _
    fun q => by rw [Complex.norm_exp_ofReal_mul_I])), gaussMixGram, scaledLaw,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only
  rw [integral_exp_inner_pi_stdGaussian, hs, hu, hsu, Complex.ofReal_exp]
  congr 2

omit [∀ n, BorelSpace (E n)] in
/-- **Slutsky's step for the coordinates** (outside the event `{c < K(Zₙ)}`): with
`c = min(1/2, ε/2)` and `K` the entrywise distance of `dₙ⁻¹ ZᵗZ` from `I_p`, the pairs
`Yₙ = (ZᵗZ)^{−1/2}(Zᵗ X, Zᵗ X̃)` and `Uₙ = dₙ^{−1/2}(Zᵗ X, Zᵗ X̃)` satisfy
`d(Yₙ, Uₙ) ≤ ε ‖Uₙ‖` and `d(Uₙ, Yₙ) ≤ ε ‖Yₙ‖`. -/
theorem measure_dist_projCoord_pair_gt_le (n : ℕ) (hdn : 0 < Module.finrank ℝ (E n)) {ε : ℝ}
    (hε : 0 < ε) :
    pairSample (fun n => Measure.pi fun _ : Fin p => stdGaussian (E n)) μ n
        {q | ε * ‖pairMap (fun n => scaledInnerVec (E := E) n) n q‖ <
          dist (pairMap (fun n => projCoordVec (F := E n)) n q)
            (pairMap (fun n => scaledInnerVec (E := E) n) n q)} ≤
        (Measure.pi fun _ : Fin p => stdGaussian (E n))
          {z | min (1 / 2) (ε / 2) < entryDistOne ((Module.finrank ℝ (E n) : ℝ)⁻¹ • gram ℝ z)} ∧
      pairSample (fun n => Measure.pi fun _ : Fin p => stdGaussian (E n)) μ n
        {q | ε * ‖pairMap (fun n => projCoordVec (F := E n)) n q‖ <
          dist (pairMap (fun n => scaledInnerVec (E := E) n) n q)
            (pairMap (fun n => projCoordVec (F := E n)) n q)} ≤
        (Measure.pi fun _ : Fin p => stdGaussian (E n))
          {z | min (1 / 2) (ε / 2) < entryDistOne ((Module.finrank ℝ (E n) : ℝ)⁻¹ • gram ℝ z)} := by
  set d : ℝ := (Module.finrank ℝ (E n) : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 hdn
  set c : ℝ := min (1 / 2) (ε / 2)
  have hbound : ∀ z : Fin p → E n, entryDistOne (d⁻¹ • gram ℝ z) ≤ c → ∀ x : E n,
      ‖projCoordVec z x - scaledInnerVec n z x‖ ≤ ε * ‖scaledInnerVec n z x‖ ∧
        ‖scaledInnerVec n z x - projCoordVec z x‖ ≤ ε * ‖projCoordVec z x‖ := by
    intro z hK x
    set K := entryDistOne (d⁻¹ • gram ℝ z)
    have hK0 : 0 ≤ K := entryDistOne_nonneg _
    have hK1 : K ≤ 1 / 2 := hK.trans (min_le_left _ _)
    have hK2 : K ≤ ε / 2 := hK.trans (min_le_right _ _)
    obtain ⟨h1, h2⟩ := norm_projCoordVec_sub_le hd z (by linarith) x
    change ‖projCoordVec z x - (√d)⁻¹ • innerVec z x‖ ≤ ε * ‖(√d)⁻¹ • innerVec z x‖ ∧
      ‖(√d)⁻¹ • innerVec z x - projCoordVec z x‖ ≤ ε * ‖projCoordVec z x‖
    have hA := norm_nonneg (projCoordVec z x - (√d)⁻¹ • innerVec z x)
    have hB := norm_nonneg ((√d)⁻¹ • innerVec z x)
    have hY := norm_nonneg (projCoordVec z x)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hK1 hA, mul_le_mul_of_nonneg_right hK2 hB]
    · nlinarith [mul_le_mul_of_nonneg_right hK2 hY]
  have hpf := pairSample_fst (ν := fun n => Measure.pi fun _ : Fin p => stdGaussian (E n))
    (μ := μ) n {z | c < entryDistOne (d⁻¹ • gram ℝ z)}
  constructor
  · refine (measure_mono fun q hq => ?_).trans hpf.le
    simp only [mem_ofPred_eq] at hq ⊢
    by_contra hK
    have h1 := hbound q.1 (not_lt.1 hK) q.2.1
    have h2 := hbound q.1 (not_lt.1 hK) q.2.2
    exact (not_lt.2 (dist_toLp_prod_le h1.1 h2.1)) hq
  · refine (measure_mono fun q hq => ?_).trans hpf.le
    simp only [mem_ofPred_eq] at hq ⊢
    by_contra hK
    have h1 := hbound q.1 (not_lt.1 hK) q.2.1
    have h2 := hbound q.1 (not_lt.1 hK) q.2.2
    exact (not_lt.2 (dist_toLp_prod_le h1.2 h2.2)) hq

/-- **Slutsky's lemma for the coordinates** (Example 1.13.5, p. 80: "by Slutsky's lemma the
sequence `(Yₙ, Ỹₙ)` converges in distribution if and only if the sequence
`n^{−1/2}(Zₙᵗ Xₙ, Zₙᵗ X̃ₙ)` converges in distribution, with identical weak limits"). -/
theorem weakConv_projCoord_pair_iff (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop)
    {J : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)))}
    [IsProbabilityMeasure J] :
    WeakConv (pairSample (fun n => Measure.pi fun _ : Fin p => stdGaussian (E n)) μ)
        (pairMap fun n => projCoordVec (F := E n)) atTop J ↔
      WeakConv (pairSample (fun n => Measure.pi fun _ : Fin p => stdGaussian (E n)) μ)
        (pairMap fun n => scaledInnerVec (E := E) n) atTop J := by
  have hlim : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin p => stdGaussian (E n))
      {z | min (1 / 2) (ε / 2) < entryDistOne ((Module.finrank ℝ (E n) : ℝ)⁻¹ • gram ℝ z)})
      atTop (𝓝 0) := fun ε hε =>
    tendsto_measure_entryDistOne_gram hd (lt_min (by norm_num) (by positivity))
  have hev : ∀ᶠ n in atTop, 0 < Module.finrank ℝ (E n) := hd.eventually_gt_atTop 0
  constructor
  · intro h
    refine h.of_tendsto_measure_dist_gt_mul_norm fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hev] with n hn
    exact (measure_dist_projCoord_pair_gt_le n hn hε).2
  · intro h
    refine h.of_tendsto_measure_dist_gt_mul_norm fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hev] with n hn
    exact (measure_dist_projCoord_pair_gt_le n hn hε).1

/-- **Hoeffding's trick and Slutsky's lemma for the coordinates** (Example 1.13.5, p. 80): the
conditional laws of `Yₙ = (Zₙᵗ Zₙ)^{−1/2} Zₙᵗ Xₙ` given `Zₙ` converge to `L` in outer
probability if and only if `dₙ^{−1/2}(Zₙᵗ Xₙ, Zₙᵗ X̃ₙ) ⇝ L × L`. -/
theorem condWeakConv_projCoordLaw_iff_weakConv
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ∀ n, Ω → Fin p → E n}
    (hZ : ∀ n, HasLaw (Z n) (Measure.pi fun _ : Fin p => stdGaussian (E n)) P)
    {L : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure L] :
    CondWeakConvOuterProb P (fun n ω => projCoordLaw μ n (Z n ω)) atTop L ↔
      WeakConv (pairSample (fun n => Measure.pi fun _ : Fin p => stdGaussian (E n)) μ)
        (pairMap fun n => scaledInnerVec (E := E) n) atTop ((L.prod L).map (toLp 2)) :=
  (condWeakConvOuterProb_map_iff (Φ := fun n => projCoordVec (F := E n))
    (fun _ => measurable_projCoordVec) hZ).trans (weakConv_projCoord_pair_iff hd)

/-- If the coordinates converge conditionally to `L`, the functionals
`Ψₙ(‖s‖², ⟨s, t⟩, ‖t‖²)` of the laws of `Xₙ / √dₙ` converge to `φ_L(s) φ_L(t)`. -/
theorem tendsto_gaussMixGram_of_condWeakConv
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ∀ n, Ω → Fin p → E n}
    (hZ : ∀ n, HasLaw (Z n) (Measure.pi fun _ : Fin p => stdGaussian (E n)) P)
    {L : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure L]
    (h : CondWeakConvOuterProb P (fun n ω => projCoordLaw μ n (Z n ω)) atTop L)
    (s t : EuclideanSpace ℝ (Fin p)) :
    Tendsto (fun n => (gaussMixGram (scaledLaw μ) n (‖s‖ ^ 2) ⟪s, t⟫ (‖t‖ ^ 2) : ℂ)) atTop
      (𝓝 (charFun L s * charFun L t)) := by
  have hK := (condWeakConv_projCoordLaw_iff_weakConv hd hZ).1 h
  have := (weakConv_iff_tendsto_charFun
    (measurable_pairMap (fun n => measurable_scaledInnerVec (E := E) (p := p) n))).1 hK
    (toLp 2 (s, t))
  simp only [charFun_scaledInnerVec_pair, charFun_prod] at this
  exact this

/-- **Example 1.13.5, the "if" direction with the limit** (p. 80): if the laws of
`‖Xₙ‖² / dₙ` converge weakly to `ρ` and `⟨Xₙ, X̃ₙ⟩ / dₙ → 0` in probability, then the
conditional laws of the coordinates `(Zₙᵗ Zₙ)^{−1/2} Zₙᵗ Xₙ` given `Zₙ` converge in outer
probability to the law of `R W`, `R² ∼ ρ` and `W` standard normal in `ℝᵖ`, independent. -/
theorem condWeakConv_projCoordLaw_rootMixVec
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ∀ n, Ω → Fin p → E n}
    (hZ : ∀ n, HasLaw (Z n) (Measure.pi fun _ : Fin p => stdGaussian (E n)) P)
    {ρ : ProbabilityMeasure ℝ} (hρ : Tendsto (normSqLaw (scaledLaw μ)) atTop (𝓝 ρ))
    (hC : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((scaledLaw μ n).prod (scaledLaw μ n))
      {q | ε < |⟪q.1, q.2⟫|}) atTop (𝓝 0)) :
    CondWeakConvOuterProb P (fun n ω => projCoordLaw μ n (Z n ω)) atTop
      (rootMixVec (EuclideanSpace ℝ (Fin p)) ρ) := by
  have hρ0 := measure_Iio_zero_of_tendsto_normSqLaw hρ
  rw [condWeakConv_projCoordLaw_iff_weakConv hd hZ, weakConv_iff_tendsto_charFun
    (measurable_pairMap (fun n => measurable_scaledInnerVec (E := E) (p := p) n))]
  intro t
  simp only [charFun_scaledInnerVec_pair, charFun_prod, charFun_rootMixVec hρ0,
    ← Complex.ofReal_mul]
  exact (tendsto_gaussMixGram_of_tendsto_normSq hρ hC (sq_nonneg _) (sq_nonneg _)
    (inner_sq_le_norm_sq_mul_norm_sq _ _)).ofReal

/-- **Example 1.13.5** (random projection, p. 80), for general `p ≥ 1`. Let `Eₙ` be
finite-dimensional real inner product spaces with `dₙ = dim Eₙ → ∞`, `μₙ` the law of
`Xₙ ∈ Eₙ`, and `Zₙ = (z₁, …, z_p) : Ω → Eₙᵖ` with independent standard Gaussian columns. The
conditional laws given `Zₙ` of the coordinates `Yₙ = (Zₙᵗ Zₙ)^{−1/2} Zₙᵗ Xₙ ∈ ℝᵖ` of the
projection of `Xₙ` onto the column space of `Zₙ` converge to some `L` in outer probability if and
only if the laws of `‖Xₙ‖² / dₙ` converge weakly and `⟨Xₙ, X̃ₙ⟩ / dₙ → 0` in probability for an
independent copy `X̃ₙ` (both expressed through the laws `scaledLaw μ n` of `Xₙ / √dₙ`). The
limit is identified in `eq_rootMixVec_of_condWeakConv` and attained in
`condWeakConv_projCoordLaw_rootMixVec`. -/
theorem condWeakConv_projCoordLaw_iff (hp : p ≠ 0)
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ∀ n, Ω → Fin p → E n}
    (hZ : ∀ n, HasLaw (Z n) (Measure.pi fun _ : Fin p => stdGaussian (E n)) P) :
    (∃ L : Measure (EuclideanSpace ℝ (Fin p)), IsProbabilityMeasure L ∧
      CondWeakConvOuterProb P (fun n ω => projCoordLaw μ n (Z n ω)) atTop L) ↔
    (∃ ρ : ProbabilityMeasure ℝ, Tendsto (normSqLaw (scaledLaw μ)) atTop (𝓝 ρ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((scaledLaw μ n).prod (scaledLaw μ n))
        {q | ε < |⟪q.1, q.2⟫|}) atTop (𝓝 0) := by
  constructor
  · rintro ⟨L, hLp, h⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin p)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [Nat.pos_of_ne_zero hp])
    have hΨ := tendsto_gaussMixGram_of_condWeakConv hd hZ h
    have h0 : charFun L 0 = 1 := by simp [charFun_zero]
    have hreal : ∀ s, charFun L s = ((charFun L s).re : ℂ) := by
      intro s
      have h1 := hΨ s 0
      rw [h0, mul_one] at h1
      have him : (charFun L s).im = 0 :=
        tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h1)
          (tendsto_const_nhds.congr fun _ => by simp)
      exact Complex.ext (by simp) (by simp [him])
    refine (tendsto_gaussMixGram_mul_iff (V := EuclideanSpace ℝ (Fin p))).1
      ⟨fun s => (charFun L s).re, ?_, fun s t => ?_⟩
    · have := (Complex.continuous_re.comp (continuous_charFun (μ := L))).tendsto 0
      simpa [Function.comp_def, h0] using this
    · have := (Complex.continuous_re.tendsto _).comp (hΨ s t)
      rw [hreal s, hreal t, ← Complex.ofReal_mul, Complex.ofReal_re] at this
      simpa [Function.comp_def] using this
  · rintro ⟨⟨ρ, hρ⟩, hC⟩
    exact ⟨_, inferInstance, condWeakConv_projCoordLaw_rootMixVec hd hZ hρ hC⟩

/-- **Example 1.13.5**, the limit (p. 80, general `p`): if the coordinates converge
conditionally to `L` and the laws of `‖Xₙ‖² / dₙ` converge weakly to `ρ`, then `L` is the law
of `R W` for `R² ∼ ρ` and `W` standard normal in `ℝᵖ`, independent. -/
theorem eq_rootMixVec_of_condWeakConv
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ∀ n, Ω → Fin p → E n}
    (hZ : ∀ n, HasLaw (Z n) (Measure.pi fun _ : Fin p => stdGaussian (E n)) P)
    {L : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure L]
    (h : CondWeakConvOuterProb P (fun n ω => projCoordLaw μ n (Z n ω)) atTop L)
    {ρ : ProbabilityMeasure ℝ} (hρ : Tendsto (normSqLaw (scaledLaw μ)) atTop (𝓝 ρ)) :
    L = rootMixVec (EuclideanSpace ℝ (Fin p)) ρ := by
  have hρ0 := measure_Iio_zero_of_tendsto_normSqLaw hρ
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have h1 := tendsto_gaussMixGram_of_condWeakConv hd hZ h s 0
  simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, charFun_zero, probReal_univ, Complex.ofReal_one, mul_one,
    gaussMixGram_zero_zero] at h1
  have hlim := tendsto_integral_exp_of_tendsto_normSqLaw hρ (sq_nonneg ‖s‖)
  rw [charFun_rootMixVec hρ0]
  exact tendsto_nhds_unique h1 hlim.ofReal

end Example

/-! ### Non-vacuity -/

/-- The law of `√(n + 1) e_I` in `ℝⁿ⁺¹` for `I` uniform on the coordinates. -/
noncomputable def scaledBasisLaw (n : ℕ) : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))).map
    fun i => √((n : ℝ) + 1) • EuclideanSpace.single i (1 : ℝ)

private theorem isProbabilityMeasure_uniformOfFinset_univ (n : ℕ) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))) := by
  refine ⟨?_⟩
  simp only [Measure.uniformOfFinset, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

instance (n : ℕ) : IsProbabilityMeasure (scaledBasisLaw n) := by
  have := isProbabilityMeasure_uniformOfFinset_univ n
  unfold scaledBasisLaw; infer_instance

/-- For `Xₙ = √(n + 1) e_{Iₙ}` with `Iₙ` uniform: `‖Xₙ‖² / dₙ = 1` and `⟨Xₙ, X̃ₙ⟩ / dₙ` vanishes
unless `Iₙ = Ĩₙ`, an event of probability `1 / (n + 1)`. -/
theorem scaledBasisLaw_conditions :
    Tendsto (normSqLaw (scaledLaw scaledBasisLaw)) atTop
        (𝓝 (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((scaledLaw scaledBasisLaw n).prod
        (scaledLaw scaledBasisLaw n)) {q | ε < |⟪q.1, q.2⟫|}) atTop (𝓝 0) := by
  set U : ∀ n, Measure (Fin (n + 1)) := fun n => Measure.uniformOfFinset Finset.univ with hUdef
  have hU1 : ∀ n (i : Fin (n + 1)), U n {i} = ((n : ℝ≥0∞) + 1)⁻¹ := fun n i => by
    simp [hUdef, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i)]
  have hU : ∀ n, IsProbabilityMeasure (U n) := isProbabilityMeasure_uniformOfFinset_univ
  set e : ∀ n, Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun n i => EuclideanSpace.single i (1 : ℝ)
  have hsc : ∀ n, scaledLaw scaledBasisLaw n = (U n).map (e n) := fun n => by
    rw [scaledLaw, scaledBasisLaw, Measure.map_map (by fun_prop) (measurable_of_finite _)]
    congr 1
    funext i
    have hpos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    simp only [Function.comp_apply, finrank_euclideanSpace_fin, e, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hpos.ne', one_smul]
  have hns : ∀ n, normSqLaw (scaledLaw scaledBasisLaw) n =
      ⟨Measure.dirac 1, inferInstance⟩ := fun n => by
    refine Subtype.ext ?_
    change (scaledLaw scaledBasisLaw n).map (fun x => ‖x‖ ^ 2) = _
    rw [hsc, Measure.map_map (by fun_prop) (measurable_of_finite _)]
    have : (fun x : EuclideanSpace ℝ (Fin (n + 1)) => ‖x‖ ^ 2) ∘ e n = fun _ => (1 : ℝ) :=
      funext fun i => by simp [e, PiLp.norm_single]
    rw [this, Measure.map_const, measure_univ, one_smul]
  refine ⟨tendsto_const_nhds.congr fun n => (hns n).symm, fun ε hε => ?_⟩
  have hbound : ∀ n, ((scaledLaw scaledBasisLaw n).prod (scaledLaw scaledBasisLaw n))
      {q | ε < |⟪q.1, q.2⟫|} ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) | ε < |⟪q.1, q.2⟫|} :=
      measurableSet_lt measurable_const ((continuous_fst.inner continuous_snd).abs.measurable)
    rw [hsc, Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
      Measure.map_apply (measurable_of_finite _) hS]
    calc ((U n).prod (U n)) (Prod.map (e n) (e n) ⁻¹' {q | ε < |⟪q.1, q.2⟫|})
        ≤ ((U n).prod (U n)) (⋃ i, ({i} : Set (Fin (n + 1))) ×ˢ {i}) := by
          refine measure_mono fun q hq => ?_
          simp only [mem_preimage, Prod.map_fst, Prod.map_snd, mem_ofPred_eq, e,
            EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul] at hq
          simp only [mem_iUnion, mem_prod, mem_singleton_iff]
          by_cases hij : q.2 = q.1
          · exact ⟨q.1, rfl, hij⟩
          · simp [Ne.symm hij] at hq
            linarith
      _ ≤ ∑ i, ((U n).prod (U n)) (({i} : Set (Fin (n + 1))) ×ˢ {i}) :=
          measure_iUnion_fintype_le _ _
      _ = ((n : ℝ≥0∞) + 1)⁻¹ := by
          simp only [Measure.prod_prod, hU1, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    hbound

/-- Non-vacuity of `tendsto_gaussMixGram_mul_iff` with `V = ℝ²` and the laws of
`xₙ = e_{Iₙ}` in `ℝⁿ⁺¹`, `Iₙ` uniform: both sides hold. -/
example : ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, Tendsto φ (𝓝 0) (𝓝 1) ∧
    ∀ s t : EuclideanSpace ℝ (Fin 2), Tendsto (fun n => gaussMixGram (scaledLaw scaledBasisLaw)
      n (‖s‖ ^ 2) ⟪s, t⟫ (‖t‖ ^ 2)) atTop (𝓝 (φ s * φ t)) :=
  (tendsto_gaussMixGram_mul_iff (V := EuclideanSpace ℝ (Fin 2))).2
    ⟨⟨_, scaledBasisLaw_conditions.1⟩, scaledBasisLaw_conditions.2⟩

/-- **Non-vacuity of Example 1.13.5 for `p = 2`** with a nondegenerate limit: `Eₙ = ℝⁿ⁺¹`,
`Zₙ` the `n`-th coordinate of the product over `n` of the laws of two independent standard
Gaussian columns, and `Xₙ = √(n + 1) e_{Iₙ}` with `Iₙ` uniform on the coordinates. The
coordinates `(Zₙᵗ Zₙ)^{−1/2} Zₙᵗ Xₙ` converge conditionally to the standard normal law on `ℝ²`
(`rootMixVec ℝ² δ₁`); both sides of the equivalence `condWeakConv_projCoordLaw_iff` hold. -/
example : (∃ L : Measure (EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure L ∧
      CondWeakConvOuterProb (Measure.infinitePi fun n => Measure.pi fun _ : Fin 2 =>
        stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))
      (fun n ω => projCoordLaw scaledBasisLaw n (ω n)) atTop L) ∧
    CondWeakConvOuterProb
      (Measure.infinitePi fun n => Measure.pi fun _ : Fin 2 =>
        stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))
      (fun n ω => projCoordLaw scaledBasisLaw n (ω n)) atTop
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have hd : Tendsto (fun n => Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) atTop atTop := by
    simp only [finrank_euclideanSpace_fin]
    exact tendsto_add_atTop_nat 1
  have hZ : ∀ n, HasLaw (fun ω : (∀ n, Fin 2 → EuclideanSpace ℝ (Fin (n + 1))) => ω n)
      (Measure.pi fun _ : Fin 2 => stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))
      (Measure.infinitePi fun n => Measure.pi fun _ : Fin 2 =>
        stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := fun n =>
    (measurePreserving_eval_infinitePi (fun n => Measure.pi fun _ : Fin 2 =>
      stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) n).hasLaw
  have h := condWeakConv_projCoordLaw_rootMixVec (μ := scaledBasisLaw) hd hZ
    scaledBasisLaw_conditions.1 scaledBasisLaw_conditions.2
  refine ⟨(condWeakConv_projCoordLaw_iff (μ := scaledBasisLaw) two_ne_zero hd hZ).2
    ⟨⟨_, scaledBasisLaw_conditions.1⟩, scaledBasisLaw_conditions.2⟩, ?_⟩
  simpa [rootMixVec_dirac_one] using h

end EmpiricalProcess
