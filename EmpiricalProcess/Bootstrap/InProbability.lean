/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.Assembly
import EmpiricalProcess.Bootstrap.FiniteDim
import EmpiricalProcess.Bootstrap.Inequality
import EmpiricalProcess.Symmetrization.Measurability
import EmpiricalProcess.Weak.Marginals

/-!
# The empirical bootstrap in probability

van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494: the first clause of (iii),
`sup_{h∈BL₁} |E_M h(Ĝₙ) − E h(G)| → 0` in outer probability, under hypotheses stronger than the
Donsker property (see below). The second clause of (iii), asymptotic measurability of `Ĝₙ` as a
map of the data and the weights jointly, is not formalized; this file models only the conditional
law of `Ĝₙ` given the data. The closer statement in the book is Theorem 3.7.3, p. 497, whose
proof (pp. 497–498) with `kₙ = n` is the route followed here. Given data `x : Fin n → 𝒳`,
Efron's bootstrap draws an index vector `I : Fin n → Fin n` uniformly (§3.7.1, pp. 492–493),
and the bootstrap empirical process is `Ĝₙ f = n^{-1/2} ∑ⱼ (f(x_{I j}) − ℙₙ f)`, an element of
`ℓ^∞(𝓕)`. Its conditional law given the data is the uniform law `bootLawLInf hG x` over the
`nⁿ` index vectors. For i.i.d. `X₀, X₁, …` with law `P`, the main theorem
`tendsto_measure_dBL_bootLawLInf` states that `P*(d_BL(bootLawLInf hG (X₀, …, X_{n−1}), ν) > ε) → 0`
for every `ε > 0`, where `d_BL` is the bounded Lipschitz distance (§1.12, p. 72; §1.13, p. 76) and
`ν` is the Donsker limit, under:

* pointwise measurability of `𝓕` (Example 2.3.4, p. 174), an envelope `G ∈ L₂(P)` (stronger
  than the book's finite envelope) and finite `L₂(P)`-nets in `𝓕` at every radius;
* `ν` a Borel probability measure on `ℓ^∞(𝓕)` with centred Gaussian marginals of covariance
  `cov(f(X₀), g(X₀))` and almost all paths uniformly `L₂(P)`-continuous (these conditions
  determine `ν` uniquely as the law of the tight `P`-Brownian bridge; continuity is for the
  uncentred `L₂(P)` distance, equivalent to `ρ_P` under the envelope);
* Rademacher asymptotic equicontinuity in mean: for every `ε > 0` there are `δ > 0` and `K₀`
  with `E E_e sup_{f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ} |k^{-1/2} ∑_{i<k} eᵢ (f − g)(Xᵢ)| ≤ ε` for
  `k ≥ K₀` (`radSupMean`, `pairDiff`; the integrand is measurable under pointwise
  measurability, so `∫⁻` is the ordinary expectation).

Here `P*` is the outer measure of a set that need not be measurable. In the book, (i) is the
Donsker property of `𝓕` and the envelope need only be finite. Here pointwise measurability and
`P G² < ∞` are assumed in addition; the latter is strictly stronger than what the Donsker
property implies (Corollary 2.3.13, p. 179) and is the moment condition of the almost sure
Theorem 3.7.2. The Rademacher condition `hrad` replaces the step from the Donsker property to
asymptotic equicontinuity of the symmetrized process in mean (Lemma 2.3.6, p. 175, and
Lemma 2.3.11, p. 178, or Theorem 2.9.2, p. 269); that step is not taken in this file. It is
formalized for pointwise measurable VC-subgraph classes in `Bootstrap/VC.lean`, for bracketing
classes in `Bootstrap/Bracketing.lean`, and for the library's form of the Donsker property
(`haec`, with the `L₂(P)` envelope) in `Bootstrap/Donsker.lean`
(`exists_lintegral_radSupMean_pairDiff_le_of_donsker`). The Abel-summation method of
the multiplier inequality Lemma 2.9.1 (pp. 267–268) enters through `bootSupMean_le_weighted`.

## Proof

1. The projection inequality `dBL_le_osc_add_marginal` on a finite net bounds `d_BL` by an
   oscillation term, a marginal term and an approximation error of `ν`; the last is small for
   fine nets because the paths of `ν` are uniformly continuous.
2. The oscillation term is at most `E_M ‖Ĝₙ‖_{𝓕_δ}`, `𝓕_δ = pairDiff 𝓕 P δ`, by linearity
   (`lintegral_osc_bootLawLInf_le`). Integrating the finite-sample inequality
   `bootSupMean_le_weighted` over the data, the envelope term is `O(n^{-1/4})`, and by
   exchangeability of the sample the subsample Rademacher averages integrate to those of the
   first `K` observations (`lintegral_permRadAvg_eq`). Measurability comes from the countable
   subclass of a pointwise measurable class (`supAbs_pairDiff_eq`), and Markov's inequality gives
   `exists_eventually_measure_bootSupMean_le`.
3. The marginal laws of the bootstrap process are bootstrap laws of means of i.i.d. vectors
   (`map_coordVec_bootLawLInf`), which converge almost surely by `ae_tendsto_bootMeanLaw`; the
   bounded Lipschitz distance is a measurable function of the data
   (`lipschitzWith_dBL_unifLaw`), so almost sure convergence gives convergence in probability
   (`tendsto_measure_dBL_map_coordVec`).

## Main declarations

* `bootProcLInf`, `bootLawLInf`: the bootstrap process and its conditional law.
* `pairDiff`, `radSupMean`, `l2Dist`.
* `tendsto_measure_dBL_bootLawLInf`: the bootstrap in probability.
* `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf`: combined with the Donsker theorem
  `exists_weakConv_empProcLInf`, the empirical process and the bootstrap converge to the same
  limit.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

variable {𝒳 : Type*}

/-! ### The bootstrap process and its conditional law -/

section Defs

variable {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

theorem abs_bootSum_le (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳)
    (I : Fin n → Fin n) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) :
    |(√(n : ℝ))⁻¹ * ∑ j, (f (x (I j)) - (n : ℝ)⁻¹ * ∑ i, f (x i))| ≤
      (√(n : ℝ))⁻¹ * ∑ j, (G (x (I j)) + (n : ℝ)⁻¹ * ∑ i, G (x i)) := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => (abs_sub _ _).trans (add_le_add (hG f hf _) ?_)))
    (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hG f hf _)) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- **The bootstrap empirical process** `Ĝₙ f = n^{-1/2} ∑ⱼ (f(x_{I j}) − ℙₙ f)` in `ℓ^∞(𝓕)`, for
data `x : Fin n → 𝒳` and the index vector `I : Fin n → Fin n` of a resample (§3.7.1,
pp. 492–493). -/
noncomputable def bootProcLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳)
    (I : Fin n → Fin n) : LInf 𝓕 :=
  ⟨fun f => (√(n : ℝ))⁻¹ * ∑ j, ((f : 𝒳 → ℝ) (x (I j)) - (n : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (x i)),
    memℓp_infty_iff.2 ⟨(√(n : ℝ))⁻¹ * ∑ j, (G (x (I j)) + (n : ℝ)⁻¹ * ∑ i, G (x i)), by
      rintro _ ⟨f, rfl⟩
      show ‖_‖ ≤ _
      rw [Real.norm_eq_abs]
      exact abs_bootSum_le hG x I f.2⟩⟩

theorem bootProcLInf_apply (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳)
    (I : Fin n → Fin n) (f : 𝓕) :
    bootProcLInf hG x I f =
      (√(n : ℝ))⁻¹ * ∑ j, ((f : 𝒳 → ℝ) (x (I j)) - (n : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (x i)) :=
  rfl

theorem bootProcLInf_sub (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳)
    (I : Fin n → Fin n) (s t : 𝓕) :
    bootProcLInf hG x I s - bootProcLInf hG x I t =
      (√(n : ℝ))⁻¹ * ∑ j, (((s : 𝒳 → ℝ) - t) (x (I j)) -
        (n : ℝ)⁻¹ * ∑ i, ((s : 𝒳 → ℝ) - t) (x i)) := by
  simp only [bootProcLInf_apply, Pi.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib]
  ring

/-- **The conditional law of the bootstrap process given the data** `x`: the law of
`bootProcLInf hG x I` for `I` uniform on `Fin n → Fin n` (§3.7.1, pp. 492–493). -/
noncomputable def bootLawLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) :
    Measure (LInf 𝓕) :=
  unifLaw (bootProcLInf hG x)

instance (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) :
    IsProbabilityMeasure (bootLawLInf hG x) :=
  haveI : Nonempty (Fin n → Fin n) := ⟨id⟩
  isProbabilityMeasure_unifLaw _

end Defs

/-! ### Uniform laws -/

section Unif

variable {W B C : Type*} [Fintype W] [MeasurableSpace B] [MeasurableSpace C]

theorem lintegral_unifLaw [MeasurableSingletonClass B] (f : W → B) (g : B → ℝ≥0∞) :
    ∫⁻ x, g x ∂unifLaw f = (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, g (f w) := by
  rw [unifLaw, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, smul_eq_mul]

theorem map_unifLaw (f : W → B) {g : B → C} (hg : Measurable g) :
    (unifLaw f).map g = unifLaw (g ∘ f) := by
  ext s hs
  rw [Measure.map_apply hg hs]
  simp only [unifLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ (hg hs), Measure.dirac_apply' _ hs, Function.comp_apply]
  rfl

end Unif

/-! ### Pairs at small `L₂(P)` distance and the Rademacher average -/

section PairDiff

/-- The Rademacher average `E_e sup_{h ∈ 𝓗} |k^{-1/2} ∑_{i<k} eᵢ h(yᵢ)|` of `k` points, an
average over the `2ᵏ` sign vectors (in `ℝ≥0∞`, with no measurability assumed). -/
noncomputable def radSupMean (𝓗 : Set (𝒳 → ℝ)) {k : ℕ} (y : Fin k → 𝒳) : ℝ≥0∞ :=
  unifAvg fun e : Fin k → Bool =>
    ⨆ h ∈ 𝓗, ENNReal.ofReal |(√(k : ℝ))⁻¹ * ∑ i, boolSign (e i) * h (y i)|

theorem radSupMean_eq (𝓗 : Set (𝒳 → ℝ)) {k : ℕ} (y : Fin k → 𝒳) :
    radSupMean 𝓗 y = unifAvg fun e : Fin k → Bool =>
      supAbs 𝓗 fun h => (√(k : ℝ))⁻¹ * ∑ i, boolSign (e i) * h (y i) := rfl

variable [MeasurableSpace 𝒳]

/-- The differences `f − g` of members of `𝓕` at `L₂(P)` distance below `δ`. -/
def pairDiff (𝓕 : Set (𝒳 → ℝ)) (P : Measure 𝒳) (δ : ℝ) : Set (𝒳 → ℝ) :=
  {h | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧ h = f - g}

/-- The `L₂(P)` distance `‖s − t‖_{P,2}` between members of `𝓕`, as a real number. -/
noncomputable def l2Dist (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) (s t : 𝓕) : ℝ :=
  (eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P).toReal

theorem ofReal_oscSup_le {T : Type*} {ρ : T → T → ℝ} {δ : ℝ} {z : LInf T} {M : ℝ≥0∞}
    (h : ∀ s t, ρ s t < δ → ENNReal.ofReal |z s - z t| ≤ M) :
    ENNReal.ofReal (oscSup ρ δ z) ≤ M := by
  rcases eq_or_ne M ⊤ with rfl | hM
  · exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hM]
  exact Real.iSup_le (fun p => (ENNReal.ofReal_le_iff_le_toReal hM).1 (h _ _ p.2))
    ENNReal.toReal_nonneg

variable {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {P : Measure 𝒳}

/-- **The oscillation term is bounded by the bootstrap mean of the pair differences**: given the
data, the outer integral of `min(2, sup_{ρ(s, t) < δ} |Ĝₙ s − Ĝₙ t|)` is at most
`E_M ‖Ĝₙ‖_{𝓕_δ}`, with `𝓕_δ = {f − g : ‖f − g‖_{P,2} < δ}`, by linearity of `Ĝₙ`. -/
theorem lintegral_osc_bootLawLInf_le (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (δ : ℝ) {n : ℕ} (x : Fin n → 𝒳) :
    ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z)) ∂(bootLawLInf hG x) ≤
      bootSupMean (pairDiff 𝓕 P δ) x := by
  rw [bootLawLInf, lintegral_unifLaw, bootSupMean]
  refine mul_le_mul_right (Finset.sum_le_sum fun I _ => ?_) _
  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ofReal_oscSup_le fun s t hst => ?_)
  have hmem : ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) ∈ pairDiff 𝓕 P δ := by
    refine ⟨s, s.2, t, t.2, ?_, rfl⟩
    rw [← ENNReal.ofReal_toReal ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hst)).2 hst
  have heq := bootProcLInf_sub hG x I s t
  rw [heq]
  exact le_iSup₂ (f := fun (h : 𝒳 → ℝ) (_ : h ∈ pairDiff 𝓕 P δ) => ENNReal.ofReal
    |(√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i))|) _ hmem

/-- **Dominated convergence in `L₂(P)`**: pointwise convergence with a square-integrable bound
on the differences gives convergence in `L₂(P)`. -/
theorem tendsto_eLpNorm_sub_of_dominated {H : 𝒳 → ℝ} (hH : MemLp H 2 P) {a : ℕ → 𝒳 → ℝ}
    {f : 𝒳 → ℝ} (ham : ∀ m, Measurable (a m)) (hfm : Measurable f)
    (hb : ∀ m x, |a m x - f x| ≤ H x) (hlim : ∀ x, Tendsto (fun m => a m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => eLpNorm (a m - f) 2 P) atTop (𝓝 0) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have he : ∀ m, eLpNorm (a m - f) 2 P = (∫⁻ x, ‖(a m - f) x‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) :=
    fun m => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((ham m).sub hfm).aestronglyMeasurable, h2]
  simp_rw [he]
  have hlint : Tendsto (fun m => ∫⁻ x, ‖(a m - f) x‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := P)
      (F := fun m x => ‖(a m - f) x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun x => ‖H x‖ₑ ^ (2 : ℝ))
      (fun m => (((ham m).sub hfm).eNorm.pow_const _).aemeasurable)
      (fun m => Eventually.of_forall fun x => by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hb m x).trans (le_abs_self _)))
      (by
        have := lintegral_rpow_eNorm_lt_top_of_eLpNorm'_lt_top (q := 2) (by norm_num)
          (f := H) (μ := P) (by
            have h := hH.eLpNorm_lt_top
            rwa [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hH.aestronglyMeasurable,
              h2] at h)
        exact this.ne)
      (Eventually.of_forall fun x => by
        have h1 : Tendsto (fun m => a m x - f x) atTop (𝓝 0) := by
          simpa using (hlim x).sub_const (f x)
        have h3 := ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp
          ((continuous_eNorm.tendsto _).comp h1)
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h3)
    simpa using this
  have h3 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _).comp hlint
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h3

/-- `pairDiff` of a countable class is countable. -/
theorem countable_pairDiff {𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖.Countable) (δ : ℝ) :
    (pairDiff 𝓖 P δ).Countable :=
  (h𝓖.image2 h𝓖 (· - ·)).mono fun _ hh => by
    obtain ⟨f, hf, g, hg, _, he⟩ := hh
    exact ⟨f, hf, g, hg, he.symm⟩

/-- **Reduction to a countable subclass** (Example 2.3.4, p. 174): if every member of `𝓕` is a
pointwise limit of members of `𝓖 ⊆ 𝓕` and `𝓕` has a square-integrable envelope, the supremum of
`|∑ᵢ cᵢ h(yᵢ)|` over the pair differences `𝓕_δ` equals that over `𝓖_δ`. The approximating
pairs stay at distance below `δ` by dominated convergence in `L₂(P)`. -/
theorem supAbs_pairDiff_eq {𝓖 : Set (𝒳 → ℝ)} (hG2 : MemLp G 2 P) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (h𝓖 : 𝓖 ⊆ 𝓕)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (δ : ℝ) {m : ℕ} (c : Fin m → ℝ) (y : Fin m → 𝒳) {F : (𝒳 → ℝ) → ℝ}
    (hF : ∀ h, F h = ∑ i, c i * h (y i)) :
    supAbs (pairDiff 𝓕 P δ) F = supAbs (pairDiff 𝓖 P δ) F := by
  refine le_antisymm ?_ (iSup₂_mono' fun h ⟨f, hf, g, hg, hfg, he⟩ =>
    ⟨h, ⟨f, h𝓖 hf, g, h𝓖 hg, hfg, he⟩, le_rfl⟩)
  refine iSup₂_le fun h ⟨f, hf, g, hg, hfg, he⟩ => ?_
  subst he
  obtain ⟨a, ha𝓖, haf⟩ := happrox f hf
  obtain ⟨b, hb𝓖, hbg⟩ := happrox g hg
  have hdom : ∀ {u : 𝒳 → ℝ}, u ∈ 𝓕 → ∀ {v : ℕ → 𝒳 → ℝ}, (∀ m, v m ∈ 𝓖) →
      (∀ x, Tendsto (fun m => v m x) atTop (𝓝 (u x))) →
      Tendsto (fun m => eLpNorm (v m - u) 2 P) atTop (𝓝 0) := by
    intro u hu v hv hlim
    refine tendsto_eLpNorm_sub_of_dominated (hG2.const_mul 2)
      (fun m => hFm _ (h𝓖 (hv m))) (hFm u hu) (fun m x => ?_) hlim
    have h1 := hG _ (h𝓖 (hv m)) x
    have h2 := hG u hu x
    calc |v m x - u x| ≤ |v m x| + |u x| := abs_sub _ _
      _ ≤ 2 * G x := by linarith
  have hA := hdom hf ha𝓖 haf
  have hB := hdom hg hb𝓖 hbg
  have hev : ∀ᶠ k in atTop, eLpNorm (a k - b k) 2 P < ENNReal.ofReal δ := by
    have hsum : Tendsto (fun k => eLpNorm (f - g) 2 P + eLpNorm (a k - f) 2 P +
        eLpNorm (b k - g) 2 P) atTop (𝓝 (eLpNorm (f - g) 2 P + 0 + 0)) :=
      (tendsto_const_nhds.add hA).add hB
    simp only [add_zero] at hsum
    filter_upwards [hsum.eventually (gt_mem_nhds hfg)] with k hk
    refine lt_of_le_of_lt ?_ hk
    have : a k - b k = (f - g) + (a k - f) - (b k - g) := by abel
    rw [this]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add_left (eLpNorm_add_le one_le_two) _)
  have hval : Tendsto (fun k => ENNReal.ofReal |F (a k - b k)|) atTop
      (𝓝 (ENNReal.ofReal |F (f - g)|)) := by
    simp only [hF, Pi.sub_apply]
    refine ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp ?_
    exact tendsto_finsetSum _ fun i _ => ((haf (y i)).sub (hbg (y i))).const_mul (c i)
  refine le_of_tendsto hval (hev.mono fun k hk => ?_)
  exact le_iSup₂_of_le (f := fun h _ => ENNReal.ofReal |F h|) (a k - b k)
    ⟨a k, ha𝓖 k, b k, hb𝓖 k, hk, rfl⟩ le_rfl

/-- Suprema of `|∑ᵢ cᵢ h(x (π i))|` over a countable class of measurable functions are
measurable in the data `x`. -/
theorem measurable_supAbs_of_countable {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) {n m : ℕ} (c : Fin m → ℝ) (π : Fin m → Fin n)
    {F : (Fin n → 𝒳) → (𝒳 → ℝ) → ℝ} (hF : ∀ x h, F x h = ∑ i, c i * h (x (π i))) :
    Measurable fun x : Fin n → 𝒳 => supAbs 𝓗 (F x) := by
  refine Measurable.biSup _ hc fun h hh => ?_
  simp only [hF]
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    (Finset.measurable_sum _ fun i _ => ((hm h hh).comp (measurable_pi_apply _)).const_mul _))

end PairDiff

/-! ### Exchangeability of the sample -/

section Exchange

theorem unifAvg_comp_equiv {W V : Type*} [Fintype W] [Fintype V] (e : W ≃ V) (f : V → ℝ≥0∞) :
    unifAvg (fun w => f (e w)) = unifAvg f := by
  simp only [unifAvg, Fintype.card_congr e, Equiv.sum_comp e f]

/-- Averaging over `2^{K+m}` sign vectors a function of the first `K` signs is averaging over
`2^K` sign vectors. -/
theorem unifAvg_comp_castAdd (K m : ℕ) (g : (Fin K → Bool) → ℝ≥0∞) :
    unifAvg (fun e : Fin (K + m) → Bool => g fun i => e (Fin.castAdd m i)) = unifAvg g := by
  let E : (Fin K → Bool) × (Fin m → Bool) ≃ (Fin (K + m) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin K) (Fin m) Bool).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))
  rw [← unifAvg_comp_equiv E, unifAvg_prod]
  have hE : ∀ (a : Fin K → Bool) (b : Fin m → Bool), (fun i => E (a, b) (Fin.castAdd m i)) = a :=
    fun a b => funext fun i => by simp [E, Equiv.arrowCongr_apply]
  simp only [hE, unifAvg_const]

theorem sum_filter_lt_eq_sum_castAdd {M : Type*} [AddCommMonoid M] (K m : ℕ)
    (f : Fin (K + m) → M) :
    ∑ i : Fin (K + m) with i.val < K, f i = ∑ i : Fin K, f (Fin.castAdd m i) := by
  rw [Finset.sum_filter, Fin.sum_univ_add]
  simp

theorem mul_sum_filter_eq {n K : ℕ} (a : ℝ) (b u : Fin n → ℝ) :
    a * ∑ i : Fin n with i.val < K, b i * u i =
      ∑ i, (if i.val < K then a * b i else 0) * u i := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem lintegral_unifAvg {α : Type*} [MeasurableSpace α] {ν : Measure α} {W : Type*}
    [Fintype W] {f : W → α → ℝ≥0∞} (hf : ∀ w, Measurable (f w)) :
    ∫⁻ a, unifAvg (fun w => f w a) ∂ν = unifAvg fun w => ∫⁻ a, f w a ∂ν := by
  simp only [unifAvg]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun w _ => hf w),
    lintegral_finsetSum _ fun w _ => hf w]

theorem measurable_unifAvg {α : Type*} [MeasurableSpace α] {W : Type*} [Fintype W]
    {f : W → α → ℝ≥0∞} (hf : ∀ w, Measurable (f w)) :
    Measurable fun a => unifAvg (fun w => f w a) :=
  (Finset.measurable_sum _ fun w _ => hf w).const_mul _

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The joint law of `n` distinct observations of an i.i.d. sequence is the product law. -/
theorem map_fun_eq_pi (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {n : ℕ} {g : Fin n → ℕ}
    (hg : Function.Injective g) :
    μ.map (fun ω (i : Fin n) => X (g i) ω) = Measure.pi fun _ => μ.map (X 0) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX (g i)).aemeasurable)).1 (hind.precomp hg)]
  congr 1
  funext i
  exact (hid (g i)).map_eq

/-- Expectations of measurable functions of `n` distinct observations do not depend on which
observations are taken. -/
theorem lintegral_comp_injective (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {n : ℕ} {Φ : (Fin n → 𝒳) → ℝ≥0∞}
    (hΦ : Measurable Φ) {g g' : Fin n → ℕ} (hg : Function.Injective g)
    (hg' : Function.Injective g') :
    ∫⁻ ω, Φ (fun i => X (g i) ω) ∂μ = ∫⁻ ω, Φ (fun i => X (g' i) ω) ∂μ := by
  have hm : ∀ g : Fin n → ℕ, Measurable fun ω (i : Fin n) => X (g i) ω := fun g =>
    measurable_pi_iff.2 fun i => hX (g i)
  rw [← lintegral_map hΦ (hm g), ← lintegral_map hΦ (hm g'), map_fun_eq_pi hX hind hid hg,
    map_fun_eq_pi hX hind hid hg']

/-- **Exchangeability**: the expected Rademacher average of a subsample of size `K` drawn without
replacement from the first `K + m` observations equals the expected Rademacher average of the
first `K` observations, for a countable class of measurable functions. -/
theorem lintegral_permRadAvg_eq (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (K m : ℕ) :
    ∫⁻ ω, permRadAvg 𝓗 (fun i : Fin (K + m) => X i ω) K ∂μ =
      ∫⁻ ω, radSupMean 𝓗 (fun i : Fin K => X i ω) ∂μ := by
  obtain ⟨T, hTdef⟩ : ∃ T : (Fin (K + m) → Bool) → (Fin (K + m) → 𝒳) → ℝ≥0∞,
      T = fun e x => supAbs 𝓗 fun h =>
        (√(K : ℝ))⁻¹ * ∑ i : Fin (K + m) with i.val < K, boolSign (e i) * h (x i) := ⟨_, rfl⟩
  have hT : ∀ e, Measurable (T e) := fun e => by
    rw [hTdef]
    exact measurable_supAbs_of_countable hc hm
      (fun i => if i.val < K then (√(K : ℝ))⁻¹ * boolSign (e i) else 0) id
      fun x h => mul_sum_filter_eq _ _ _
  have hXm : ∀ g : Fin (K + m) → ℕ, Measurable fun ω (i : Fin (K + m)) => X (g i) ω := fun g =>
    measurable_pi_iff.2 fun i => hX (g i)
  have h1 : ∀ ω, permRadAvg 𝓗 (fun i : Fin (K + m) => X i ω) K =
      unifAvg fun σ : Equiv.Perm (Fin (K + m)) => unifAvg fun e : Fin (K + m) → Bool =>
        T e fun i => X (σ i) ω := fun ω => by rw [permRadAvg_eq, hTdef]
  have h2 : ∀ x : Fin (K + m) → 𝒳, (unifAvg fun e => T e x) =
      radSupMean 𝓗 fun i : Fin K => x (Fin.castAdd m i) := by
    intro x
    rw [radSupMean_eq, ← unifAvg_comp_castAdd K m]
    congr 1
    funext e
    simp only [hTdef, sum_filter_lt_eq_sum_castAdd K m]
  have hm1 : ∀ (σ : Equiv.Perm (Fin (K + m))) e, Measurable fun ω => T e fun i => X (σ i) ω :=
    fun σ e => (hT e).comp (hXm fun i => (σ i : ℕ))
  have h3 : ∀ (σ : Equiv.Perm (Fin (K + m))) (e : Fin (K + m) → Bool),
      ∫⁻ ω, T e (fun i => X (σ i) ω) ∂μ = ∫⁻ ω, T e (fun i => X i ω) ∂μ := fun σ e =>
    lintegral_comp_injective hX hind hid (hT e) (g := fun i => (σ i : ℕ))
      (g' := fun i => (i : ℕ)) (Fin.val_injective.comp σ.injective) Fin.val_injective
  have h4 : ∀ σ : Equiv.Perm (Fin (K + m)),
      ∫⁻ ω, unifAvg (fun e => T e fun i => X (σ i) ω) ∂μ =
        unifAvg fun e => ∫⁻ ω, T e (fun i => X i ω) ∂μ := fun σ => by
    rw [lintegral_unifAvg (f := fun e ω => T e fun i => X (σ i) ω) (hm1 σ)]
    simp_rw [h3 σ]
  simp_rw [h1]
  rw [lintegral_unifAvg (f := fun σ ω => unifAvg fun e => T e fun i => X (σ i) ω)
    fun σ => measurable_unifAvg (f := fun e ω => T e fun i => X (σ i) ω) (hm1 σ)]
  simp_rw [h4, unifAvg_const]
  rw [← lintegral_unifAvg (f := fun e ω => T e fun i => X i ω)
    fun e => (hT e).comp (hXm fun i => (i : ℕ))]
  simp_rw [h2]
  simp only [Fin.val_castAdd]

end Exchange

/-! ### The oscillation term in probability -/

section Oscillation

variable [MeasurableSpace 𝒳]

theorem measurable_permRadAvg {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (n K : ℕ) :
    Measurable fun x : Fin n → 𝒳 => permRadAvg 𝓗 x K := by
  have : (fun x : Fin n → 𝒳 => permRadAvg 𝓗 x K) = fun x =>
      unifAvg fun σ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
        supAbs 𝓗 fun h => (√(K : ℝ))⁻¹ * ∑ i : Fin n with i.val < K,
          boolSign (e i) * h (x (σ i)) := funext fun x => permRadAvg_eq 𝓗 x K
  rw [this]
  exact measurable_unifAvg fun σ => measurable_unifAvg fun e =>
    measurable_supAbs_of_countable hc hm
      (fun i => if i.val < K then (√(K : ℝ))⁻¹ * boolSign (e i) else 0) σ
      fun x h => mul_sum_filter_eq _ _ _

theorem Measurable.permRadAvg {α : Type*} [MeasurableSpace α] {𝓗 : Set (𝒳 → ℝ)}
    (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ} {Y : α → Fin n → 𝒳}
    (hY : Measurable Y) (K : ℕ) : Measurable fun a => permRadAvg 𝓗 (Y a) K :=
  (measurable_permRadAvg hc hm n K).comp hY

variable {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {P : Measure 𝒳}

theorem permRadAvg_pairDiff_eq (hG2 : MemLp G 2 P) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (h𝓖 : 𝓖 ⊆ 𝓕)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (δ : ℝ) {n : ℕ} (x : Fin n → 𝒳) (K : ℕ) :
    permRadAvg (pairDiff 𝓕 P δ) x K = permRadAvg (pairDiff 𝓖 P δ) x K := by
  simp only [permRadAvg_eq]
  congr 1
  funext σ
  congr 1
  funext e
  exact supAbs_pairDiff_eq hG2 hFm hG h𝓖 happrox δ
    (fun i => if i.val < K then (√(K : ℝ))⁻¹ * boolSign (e i) else 0) (fun i => x (σ i))
    fun h => mul_sum_filter_eq _ _ _

theorem radSupMean_pairDiff_eq (hG2 : MemLp G 2 P) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (h𝓖 : 𝓖 ⊆ 𝓕)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (δ : ℝ) {k : ℕ} (y : Fin k → 𝒳) :
    radSupMean (pairDiff 𝓕 P δ) y = radSupMean (pairDiff 𝓖 P δ) y := by
  simp only [radSupMean_eq]
  congr 1
  funext e
  refine supAbs_pairDiff_eq hG2 hFm hG h𝓖 happrox δ (fun i => (√(k : ℝ))⁻¹ * boolSign (e i)) y
    fun h => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem envAvg_pairDiff_le (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (δ : ℝ) {n : ℕ}
    (x : Fin n → 𝒳) :
    envAvg (pairDiff 𝓕 P δ) x ≤ (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (2 * G (x i)) := by
  rw [envAvg_eq]
  gcongr with i
  refine iSup₂_le fun h hh => ?_
  obtain ⟨f, hf, g, hg, _, rfl⟩ := hh
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hG f hf (x i)
  have h2 := hG g hg (x i)
  calc |(f - g) (x i)| ≤ |f (x i)| + |g (x i)| := abs_sub _ _
    _ ≤ 2 * G (x i) := by linarith

theorem tendsto_natCast_rpow_neg_quarter :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
  have h1 := ((ENNReal.continuous_rpow_const (y := -(1 / 4 : ℝ))).tendsto ⊤).comp
    ENNReal.tendsto_nat_nhds_top
  rwa [ENNReal.top_rpow_of_neg (by norm_num)] at h1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

theorem lintegral_permRadAvg_eq_of_le (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) {K n : ℕ} (hK : K ≤ n) :
    ∫⁻ ω, permRadAvg 𝓗 (fun i : Fin n => X i ω) K ∂μ =
      ∫⁻ ω, radSupMean 𝓗 (fun i : Fin K => X i ω) ∂μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  exact lintegral_permRadAvg_eq hX hind hid hc hm K m

omit [IsProbabilityMeasure μ] in
theorem lintegral_envelope_eq (hX : ∀ i, Measurable (X i))
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hG2 : MemLp G 2 (μ.map (X 0))) {n : ℕ}
    (hn : 0 < n) :
    ∫⁻ ω, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (2 * G (X i ω)) ∂μ =
      ∫⁻ z, ENNReal.ofReal (2 * G z) ∂(μ.map (X 0)) := by
  have hGm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) (μ.map (X 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hG2.aestronglyMeasurable.aemeasurable.const_mul 2)
  have hi : ∀ i : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (2 * G (X i ω))) μ ∧
      ∫⁻ ω, ENNReal.ofReal (2 * G (X i ω)) ∂μ = ∫⁻ z, ENNReal.ofReal (2 * G z) ∂(μ.map (X 0)) := by
    intro i
    have hm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) (μ.map (X i)) := by
      rw [(hid i).map_eq]; exact hGm
    refine ⟨hm.comp_aemeasurable (hX i).aemeasurable, ?_⟩
    rw [← (hid i).map_eq, lintegral_map' hm (hX i).aemeasurable]
  rw [lintegral_const_mul'' (f := fun ω => ∑ i : Fin n, ENNReal.ofReal (2 * G (X i ω))) _
    (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ => (hi i).1),
    lintegral_finsetSum' (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ => (hi i).1]
  simp only [fun i : Fin n => (hi i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- **Asymptotic equicontinuity of the bootstrap in probability.** Under the Rademacher
equicontinuity hypothesis `hrad`, for every `ε, η > 0` there is `δ > 0` such that eventually
`P*(E_M ‖Ĝₙ‖_{𝓕_δ} > ε) ≤ η`, where `𝓕_δ = {f − g : ‖f − g‖_{P,2} < δ}`. The proof integrates the
finite-sample inequality `bootSupMean_le_weighted` over the data: the envelope term is
`O(n^{-1/4})`, and by exchangeability the subsample Rademacher averages integrate to those of the
first `K` observations. -/
theorem exists_eventually_measure_bootSupMean_le (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hpm : IsPointwiseMeasurable 𝓕) (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, μ {ω | ENNReal.ofReal ε <
      bootSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin n => X i ω)} ≤ ENNReal.ofReal η := by
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  obtain ⟨P, hP⟩ : ∃ P, P = μ.map (X 0) := ⟨_, rfl⟩
  rw [← hP] at hG2 hrad ⊢
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  obtain ⟨δ, hδ, K₀, hK₀⟩ := hrad (ε * η / 16) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = K₀ + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∫⁻ z, ENNReal.ofReal (2 * G z) ∂P := ⟨_, rfl⟩
  have hCtop : C ≠ ⊤ := hC ▸ ((hG2.integrable one_le_two).const_mul 2).lintegral_lt_top.ne
  have hc𝓖 : (pairDiff 𝓖 P δ).Countable := countable_pairDiff h𝓖c δ
  have hm𝓖 : ∀ h ∈ pairDiff 𝓖 P δ, Measurable h := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  have hlim : Tendsto (fun n : ℕ => 4 * (n₀ - 1 : ℝ≥0∞) * (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) * C)
      atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul
      tendsto_natCast_rpow_neg_quarter (Or.inr (by finiteness : 4 * (n₀ - 1 : ℝ≥0∞) ≠ ⊤)))
      (Or.inr hCtop)
    simpa using h1
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * η / 2) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [eventually_ge_atTop n₀, hlim.eventually (Iic_mem_nhds hpos)] with n hn han
  have hn0 : 0 < n := by omega
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ≥0∞, c = 4 * (n₀ - 1 : ℝ≥0∞) * (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) :=
    ⟨_, rfl⟩
  rw [← hcdef] at han
  obtain ⟨env, henv⟩ : ∃ env : Ω → ℝ≥0∞,
      env = fun ω => (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (2 * G (X i ω)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Ω → ℝ≥0∞, R = fun ω => ∑ K ∈ Finset.Icc n₀ n,
      bootWeight n K * permRadAvg (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) K := ⟨_, rfl⟩
  have hXn : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hRm : ∀ K, Measurable fun ω => permRadAvg (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) K :=
    fun K => Measurable.permRadAvg hc𝓖 hm𝓖 (Y := fun ω (i : Fin n) => X i ω) hXn K
  have hRm' : Measurable R := hR ▸ Finset.measurable_sum _ fun K _ => (hRm K).const_mul _
  have henvm : AEMeasurable env μ := by
    rw [henv]
    have hGm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hG2.aestronglyMeasurable.aemeasurable.const_mul 2)
    refine (Finset.aemeasurable_fun_sum _ fun i _ => ?_).const_mul _
    have hm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) (μ.map (X i)) := by
      rw [(hid i).map_eq, ← hP]; exact hGm
    exact hm.comp_aemeasurable (hX i).aemeasurable
  -- the pointwise bound
  have hbound : ∀ ω, bootSupMean (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω) ≤ c * env ω + R ω := by
    intro ω
    rw [hcdef, henv, hR]
    refine (bootSupMean_le_weighted _ _ (by omega) hn).trans (add_le_add ?_ (le_of_eq ?_))
    · exact mul_le_mul_right (envAvg_pairDiff_le hG δ _) _
    · exact Finset.sum_congr rfl fun K _ => by
        rw [permRadAvg_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
  -- the integral of the bound
  have hint : ∫⁻ ω, (c * env ω + R ω) ∂μ ≤ ENNReal.ofReal ε * ENNReal.ofReal η := by
    rw [lintegral_add_right _ hRm', lintegral_const_mul'' _ henvm, henv]
    simp only
    rw [lintegral_envelope_eq hX hid (by rw [← hP]; exact hG2) hn0, ← hP, ← hC]
    have hRint : ∫⁻ ω, R ω ∂μ ≤ ENNReal.ofReal (ε * η / 2) := by
      rw [hR, lintegral_finsetSum _ fun K _ => (hRm K).const_mul _]
      calc ∑ K ∈ Finset.Icc n₀ n, ∫⁻ ω, bootWeight n K *
            permRadAvg (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) K ∂μ
          ≤ ∑ K ∈ Finset.Icc n₀ n, bootWeight n K * ENNReal.ofReal (ε * η / 16) := by
            refine Finset.sum_le_sum fun K hK => ?_
            rw [lintegral_const_mul _ (hRm K)]
            refine mul_le_mul_right ?_ _
            have hK' := Finset.mem_Icc.1 hK
            rw [lintegral_permRadAvg_eq_of_le hX hind hid hc𝓖 hm𝓖 hK'.2]
            calc ∫⁻ ω, radSupMean (pairDiff 𝓖 P δ) (fun i : Fin K => X i ω) ∂μ
                = ∫⁻ ω, radSupMean (pairDiff 𝓕 P δ) (fun i : Fin K => X i ω) ∂μ := by
                  simp_rw [radSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
              _ ≤ _ := hK₀ K (by omega)
        _ = (∑ K ∈ Finset.Icc n₀ n, bootWeight n K) * ENNReal.ofReal (ε * η / 16) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 8 * ENNReal.ofReal (ε * η / 16) :=
            mul_le_mul_left (sum_bootWeight_le (by omega) hn) _
        _ = ENNReal.ofReal (ε * η / 2) := by
            rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring
    calc c * C + ∫⁻ ω, R ω ∂μ ≤ ENNReal.ofReal (ε * η / 2) + ENNReal.ofReal (ε * η / 2) :=
          add_le_add han hRint
      _ = ENNReal.ofReal ε * ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hε.le]
          congr 1
          ring
  -- Markov's inequality
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) ((henvm.const_mul c).add hRm'.aemeasurable)
    (ENNReal.ofReal ε)
  have hsub : {ω | ENNReal.ofReal ε <
      bootSupMean (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω)} ⊆
      {ω | ENNReal.ofReal ε ≤ c * env ω + R ω} := fun ω hω =>
    (le_of_lt hω).trans (hbound ω)
  refine (measure_mono hsub).trans ?_
  have h0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 (hmarkov.trans hint)

end Oscillation

/-! ### The finite-dimensional marginals -/

section Marginal

theorem abs_dBL_sub_dBL_le {B : Type*} [PseudoMetricSpace B] [MeasurableSpace B]
    (L₁ L₂ N : Measure B) [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂]
    [IsProbabilityMeasure N] : |dBL L₁ N - dBL L₂ N| ≤ dBL L₁ L₂ := by
  have h1 := dBL_triangle L₁ L₂ N
  have h2 := dBL_triangle L₂ L₁ N
  rw [dBL_comm L₂ L₁] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Two uniform laws on the same finite index set are within the average distance of their
atoms in `d_BL`. -/
theorem dBL_unifLaw_le {W B : Type*} [Fintype W] [Nonempty W] [PseudoMetricSpace B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (v w : W → B) :
    dBL (unifLaw v) (unifLaw w) ≤ (Fintype.card W : ℝ)⁻¹ * ∑ I, dist (v I) (w I) := by
  have hc : (0 : ℝ) ≤ (Fintype.card W : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  refine Real.iSup_le (fun f => ?_) (mul_nonneg hc (Finset.sum_nonneg fun I _ => dist_nonneg))
  rw [integral_unifLaw, integral_unifLaw, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_nonneg hc, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun I _ => ?_)) hc
  have := f.2.2.dist_le_mul (v I) (w I)
  rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this

/-- The bounded Lipschitz distance from a uniform law to a fixed law is `1`-Lipschitz in the
atoms, for the sup distance on `W → B`. -/
theorem lipschitzWith_dBL_unifLaw {W B : Type*} [Fintype W] [Nonempty W] [PseudoMetricSpace B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (N : Measure B) [IsProbabilityMeasure N] :
    LipschitzWith 1 fun v : W → B => dBL (unifLaw v) N := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  have := isProbabilityMeasure_unifLaw v
  have := isProbabilityMeasure_unifLaw w
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  refine (abs_dBL_sub_dBL_le _ _ N).trans ((dBL_unifLaw_le v w).trans ?_)
  have hc : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  calc (Fintype.card W : ℝ)⁻¹ * ∑ I, dist (v I) (w I)
      ≤ (Fintype.card W : ℝ)⁻¹ * ∑ _I : W, dist v w :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => dist_le_pi_dist v w I)
          (inv_nonneg.2 hc.le)
    _ = dist v w := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hc.ne', one_mul]

variable {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The values of the bootstrap process at finitely many members are the bootstrap mean of the
corresponding random vectors. -/
theorem coordVec_bootProcLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ} (φ : Fin m → 𝓕)
    (u : ℕ → 𝒳) (n : ℕ) (I : Fin n → Fin n) :
    coordVec φ (bootProcLInf hG (fun i : Fin n => u i) I) =
      bootMean (fun i => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) (u i)) n I := by
  ext j
  simp [coordVec, bootMean, sampleMean, bootProcLInf_apply, Finset.sum_range]

theorem map_coordVec_bootLawLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ} (φ : Fin m → 𝓕)
    (u : ℕ → 𝒳) (n : ℕ) :
    (bootLawLInf hG (fun i : Fin n => u i)).map (coordVec φ) =
      bootMeanLaw (fun i => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) (u i)) n := by
  rw [bootLawLInf, map_unifLaw _ (continuous_coordVec φ).measurable, bootMeanLaw]
  congr 1
  funext I
  exact coordVec_bootProcLInf hG φ u n I

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Marginal convergence of the bootstrap in probability**: for finitely many members
`φ₁, …, φₘ` of `𝓕`, the bounded Lipschitz distance between the conditional law of
`(Ĝₙ φⱼ)ⱼ` and the limit marginal tends to zero in outer probability (indeed almost surely, by
the finite-dimensional bootstrap central limit theorem `ae_tendsto_bootMeanLaw`). -/
theorem tendsto_measure_dBL_map_coordVec (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ}
    (φ : Fin m → 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map
      (coordVec φ)) (ν.map (coordVec φ))}) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝒳 → EuclideanSpace ℝ (Fin m),
      ψ = fun z => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) z := ⟨_, rfl⟩
  have hψm : Measurable ψ := by
    rw [hψ]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => hFm _ (φ j).2)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → EuclideanSpace ℝ (Fin m), Y = fun i ω => ψ (X i ω) :=
    ⟨_, rfl⟩
  have hYm : ∀ i, Measurable (Y i) := fun i => hY ▸ hψm.comp (hX i)
  have hYind : iIndepFun Y μ := hY ▸ hind.comp (fun _ => ψ) fun _ => hψm
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => hY ▸ (hid i).comp hψm
  have hY2 : MemLp (Y 0) 2 μ := by
    refine MemLp.of_eval_piLp fun j => ?_
    have := (memLp_comp_of_envelope (hX 0) hG2 (hFm _ (φ j).2) (hG _ (φ j).2)).2
    simpa [hY, hψ, Function.comp_def] using this
  have hcov : covMatrix μ (Y 0) = empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ) := by
    ext j l
    simp [covMatrix, empiricalCovMatrix, hY, hψ, Function.comp_def]
  obtain ⟨N, hN⟩ : ∃ N,
      N = multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (covMatrix μ (Y 0)) := ⟨_, rfl⟩
  have hNp : IsProbabilityMeasure N := by rw [hN]; infer_instance
  have hset : ∀ n, {ω | ε < dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map
      (coordVec φ)) (ν.map (coordVec φ))} =
      {ω | ε < dBL (bootMeanLaw (fun i => Y i ω) n) N} := by
    intro n
    ext ω
    simp only [Set.mem_ofPred_eq, hνm, ← hcov, hN]
    rw [map_coordVec_bootLawLInf hG φ (fun i => X i ω) n, hY, hψ]
  simp_rw [hset]
  -- almost sure convergence
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootMeanLaw (fun i => Y i ω) n) N)
      atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_bootMeanLaw Y hYind hYid hY2] with ω hω
    have h := tendsto_dBL_of_tendsto hω
    rw [hN]
    exact h
  -- measurability
  have hmeas : ∀ n, Measurable fun ω => dBL (bootMeanLaw (fun i => Y i ω) n) N := by
    intro n
    have : Nonempty (Fin n → Fin n) := ⟨id⟩
    have hv : Measurable fun ω (I : Fin n → Fin n) => bootMean (fun i => Y i ω) n I := by
      refine measurable_pi_iff.2 fun I => ?_
      simp only [bootMean, sampleMean]
      exact (Finset.measurable_sum _ fun j _ => (hYm _).sub
        ((Finset.measurable_sum _ fun i _ => hYm i).const_smul ((n : ℝ)⁻¹))).const_smul
          ((√(n : ℝ))⁻¹)
    exact (lipschitzWith_dBL_unifLaw (W := Fin n → Fin n) N).continuous.measurable.comp hv
  have hTIM := tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable) hae
  have h := hTIM (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [edist_dist, Real.dist_eq, sub_zero]
  exact ENNReal.ofReal_le_ofReal (hω.le.trans (le_abs_self _))

end Marginal

/-! ### The bootstrap in probability -/

section Main

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- Finite `L₂(P)`-nets inside `𝓕` as maps `Fin m → 𝓕`, with a choice of a nearby net point. -/
theorem exists_fin_net {𝓕 : Set (𝒳 → ℝ)} {P : Measure 𝒳}
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {r : ℝ} (hr : 0 < r) :
    ∃ m, ∃ φ : Fin m → 𝓕, ∃ jf : 𝓕 → Fin m, ∀ t, l2Dist P 𝓕 t (φ (jf t)) < r := by
  classical
  obtain ⟨S, hS𝓕, hS⟩ := hnet r hr
  choose g hgS hg using fun t : 𝓕 => hS t t.2
  refine ⟨S.card, fun j => ⟨(S.equivFin.symm j : 𝒳 → ℝ), hS𝓕 (S.equivFin.symm j).2⟩,
    fun t => S.equivFin ⟨g t, hgS t⟩, fun t => ?_⟩
  simp only [Equiv.symm_apply_apply, l2Dist]
  exact ENNReal.toReal_lt_of_lt_ofReal (hg t)

/-- **The bootstrap of the empirical process in probability** (van der Vaart and Wellner
(2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494: the first clause of (iii),
`sup_{h∈BL₁} |E_M h(Ĝₙ) − E h(G)| → 0` in outer probability, under hypotheses stronger than the
Donsker property (see below); §3.7.1, pp. 492–493). The second clause of (iii), asymptotic
measurability of `Ĝₙ` as a map of the data and the weights jointly, is not formalized; only the
conditional law of `Ĝₙ` given the data is modelled. Let `X₀, X₁, …` be i.i.d. with law `P`, let
`𝓕` be pointwise measurable (Example 2.3.4, p. 174) with an envelope `G ∈ L₂(P)` (stronger than
the book's finite envelope) and finite `L₂(P)`-nets at every radius, and let `ν` be a Borel
probability measure on `ℓ^∞(𝓕)` with the centred Gaussian marginals of covariance
`cov(f(X₀), g(X₀))` (`hνm`) and almost all paths uniformly `L₂(P)`-continuous (`hνc`) (the
Donsker limit, as provided by `exists_weakConv_empProcLInf`, `map_coordVec_eq` and
`ae_uniformContinuous_empProcLInf_limit`; these conditions determine `ν` uniquely as the law of
the tight `P`-Brownian bridge; continuity is for the uncentred `L₂(P)` distance, equivalent to
`ρ_P` under the envelope). Assume the Rademacher asymptotic equicontinuity in mean `hrad`: for
every `ε > 0` there are `δ > 0` and `K₀` with
`E sup_{‖f − g‖_{P,2} < δ} |k^{-1/2} ∑_{i<k} eᵢ (f − g)(Xᵢ)| ≤ ε` for `k ≥ K₀` (the integrand is
measurable under pointwise measurability, so `∫⁻` is the ordinary expectation). Then the
conditional law of the Efron bootstrap process `Ĝₙ` given the data converges to `ν` in the
bounded Lipschitz distance (§1.12, p. 72; §1.13, p. 76) in outer probability:
`P*(d_BL(L(Ĝₙ | X₀, …, X_{n−1}), ν) > ε) → 0` for every `ε > 0`.

The proof follows the proof of Theorem 3.7.3 (pp. 497–498) with `kₙ = n` (finite-dimensional
convergence plus conditional asymptotic equicontinuity) rather than the Poissonization argument
of Theorem 3.7.1: by the projection inequality `dBL_le_osc_add_marginal` on a fine net,
`d_BL` is at most an oscillation term, a marginal term and an approximation error of `ν`. The
first is controlled by the finite-sample bootstrap inequality `bootSupMean_le_weighted` integrated
over the data (`exists_eventually_measure_bootSupMean_le`), the second by the finite-dimensional
bootstrap central limit theorem (`tendsto_measure_dBL_map_coordVec`), and the third by
uniform continuity of the paths of `ν` (`tendsto_integral_min_norm_sub_proj`). The measure of a
set that need not be measurable is its outer measure. -/
theorem tendsto_measure_dBL_bootLawLInf (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
      atTop (𝓝 0) := by
  intro ε hε
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  have hε₃ : 0 < ε / 3 := by positivity
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  -- the oscillation term
  obtain ⟨δ, hδ, hev1⟩ := exists_eventually_measure_bootSupMean_le hX hind hid hpm hG2 hG hrad
    hε₃ (half_pos hr)
  -- the approximation error of the limit along nets of radius below `δ`
  have hνc' : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t < δ →
      |z s - z t| ≤ ε := by
    filter_upwards [hνc] with z hz ε' hε'
    obtain ⟨δ', hδ', hzδ⟩ := hz ε' hε'
    refine ⟨δ', hδ', fun s t hst => hzδ s t ?_⟩
    rw [← ENNReal.ofReal_toReal ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ').2 hst
  have hr0' : ∀ N : ℕ, 0 < min δ (1 / ((N : ℝ) + 1)) := fun N => lt_min hδ (by positivity)
  choose k φ jf hjf using fun N : ℕ => exists_fin_net hnet (hr0' N)
  have hrad0 : Tendsto (fun N : ℕ => min δ (1 / ((N : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun N => (hr0' N).le) (fun N => min_le_right _ _)
  obtain ⟨N, hN⟩ := ((tendsto_integral_min_norm_sub_proj ν hνc' φ jf hrad0 hjf).eventually
    (gt_mem_nhds hε₃)).exists
  have hjfN : ∀ t, l2Dist (μ.map (X 0)) 𝓕 t (φ N (jf N t)) < δ := fun t =>
    (hjf N t).trans_le (min_le_left _ _)
  -- the marginal term
  have hev2 := (tendsto_measure_dBL_map_coordVec hX hind hid hpm.1 hG2 hG (φ N) (hνm _ _)
    hε₃).eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hr)))
  filter_upwards [hev1, hev2] with n h1 h2
  have hsub : {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν} ⊆
      {ω | ENNReal.ofReal (ε / 3) <
        bootSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin n => X i ω)} ∪
      {ω | ε / 3 < dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map (coordVec (φ N)))
        (ν.map (coordVec (φ N)))} := by
    intro ω hω
    have hω' : ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν := hω
    have hd := dBL_le_osc_add_marginal (bootLawLInf hG (fun i : Fin n => X i ω)) ν (φ N) (jf N)
      hjfN
    have hosc := lintegral_osc_bootLawLInf_le hG hf2 δ (fun i : Fin n => X i ω)
    by_cases hA : ε / 3 < (∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist (μ.map (X 0)) 𝓕) δ z))
        ∂(bootLawLInf hG (fun i : Fin n => X i ω))).toReal
    · left
      refine lt_of_lt_of_le ?_ hosc
      have hne : (∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist (μ.map (X 0)) 𝓕) δ z))
          ∂(bootLawLInf hG (fun i : Fin n => X i ω))) ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.toReal_top] at hA
        linarith
      exact (ENNReal.ofReal_lt_iff_lt_toReal hε₃.le hne).2 hA
    · right
      change ε / 3 < dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map (coordVec (φ N)))
        (ν.map (coordVec (φ N)))
      have hA' := not_lt.1 hA
      linarith
  calc μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν}
      ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]
    _ ≤ η := hrη.le

end Main

/-! ### Combination with the Donsker theorem -/

section Donsker

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Donsker theorem and bootstrap in probability**: under the hypotheses of
`exists_weakConv_empProcLInf` (finite `L₂(P)`-nets and asymptotic `L₂(P)`-equicontinuity of
`𝔾ₙ`), pointwise measurability (Example 2.3.4, p. 174) and the Rademacher equicontinuity
hypothesis `hrad` (`hrad` alone implies `haec` and the nets give `IsDonskerL2`, by symmetrization,
Lemma 2.3.1, p. 172: `isDonskerL2_of_radSupMean` in `Symmetrization.MultiplierCLTConverse`,
stated for the canonical model; so given `hpm`, `hG2` and `hnet`, the hypothesis `haec` here is
redundant, though the transfer of that lemma to a general i.i.d. sequence is not written out;
conversely `haec` implies `hrad` under the envelope, and
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker` in `Bootstrap/Donsker.lean`
drops `hrad`), the empirical process converges weakly in `ℓ^∞(𝓕)` to a Borel probability measure
`ν`, and the conditional law of the bootstrap process converges to the same `ν` in the bounded
Lipschitz distance in outer probability (van der Vaart and Wellner (2023), Theorem 3.7.1,
(i) ⇒ (iii), p. 494: the first clause of (iii), `sup_{h∈BL₁} |E_M h(Ĝₙ) − E h(G)| → 0` in outer
probability, under hypotheses stronger than the Donsker property; the second clause of (iii),
asymptotic measurability of `Ĝₙ` as a map of the data and the weights jointly, is not
formalized, and only the conditional law of `Ĝₙ` given the data is modelled). -/
theorem exists_weakConv_and_tendsto_measure_dBL_bootLawLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
        atTop (𝓝 0) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  obtain ⟨ν, hνp, -, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1
    (hG2.integrable one_le_two) hG hf2 hnet haec
  have : IsProbabilityMeasure ν := hνp
  refine ⟨ν, hνp, hw, tendsto_measure_dBL_bootLawLInf hX hind hid hpm hG2 hG hnet hrad
    (fun k φ => map_coordVec_eq (hmarg k φ))
    (ae_uniformContinuous_empProcLInf_limit (hG2.integrable one_le_two) hG hf2 haec hw)⟩

end Donsker

end EmpiricalProcess
