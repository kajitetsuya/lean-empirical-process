/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SequentialDonsker
import EmpiricalProcess.Statistics.RandomSampleSizeKieferMullerLaw
import EmpiricalProcess.Statistics.TwoSample

/-!
# Random sample size for arbitrary Donsker classes

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.1
"Random Sample Size", pp. 487–489: Theorem 3.6.1 (p. 487), Theorem 3.6.2 (p. 488), Corollary
3.6.3 and Theorem 3.6.4 (p. 489), for `P`-Donsker classes in the book's sense (`IsDonsker`,
p. 130): `sup_f |f(x) − Pf| < ∞` for every `x`, and `𝔾ₙ` converges weakly in `ℓ^∞(𝓕)` to a tight
Borel law on `(𝒳^∞, P^∞)`. The members are assumed measurable (see the deviations below). No
pointwise separability, envelope or `L₂(P)` form is assumed, unlike the versions in
`EmpiricalProcess.Statistics.RandomSampleSize`,
`EmpiricalProcess.Statistics.RandomSampleSizeStable` and
`EmpiricalProcess.Statistics.RandomSampleSizeKieferMullerLaw`.

The book takes the sample sizes `N_n` (and `ν`, `νₙ`) on "the same probability space as the
sequence of observations" (p. 487). Here that space is the coordinate-projection model
`(𝒳^∞ × 𝒵, P^∞ ⊗ Q)` for an arbitrary probability space `(𝒵, Q)`, with the observations the
coordinates of the first factor; so `N_n` and `ν` may depend on the data, on independent extra
randomness, or on both. The canonical model is the case of a one-point `𝒵`. A general
probability space `Ω` carrying i.i.d. observations is treated in
`EmpiricalProcess.Statistics.RandomSampleSizeGeneralSpace`; no perfectness of
`ω ↦ (Xᵢ(ω))ᵢ` is needed there.

## Main results

* `IsDonsker.exists_canonLaw_blockOsc_le`, `IsDonsker.exists_prod_blockOsc_le`: block
  oscillations of the partial sums `∑_{i<k} (f(Xᵢ) − Pf)`, uniformly in `f ∈ 𝓕`, in outer
  probability (the time direction of (2.12.2), p. 318).
* `IsDonsker.anscombeCondition` and `AnscombeCondition.comp_fst_prod`: Anscombe's condition
  (`AnscombeCondition`), the core of Theorems 3.6.1 and 3.6.4.
* `IsDonsker.tendstoOuterProb_empProcLInfOf_sub`: **Theorem 3.6.4**; the general form
  `distTendstoOuterProb_empProcLInfOf_of_anscombe` compares with any deterministic `a_n → ∞`.
* `IsDonsker.weakConv_cond_empProcLInfOf`: Rényi mixing, `𝔾ₙ ⇝ L` under `P(· | B)` for every
  event `B` of positive probability.
* `IsDonsker.weakConv_empProcLInfOf_randomIndex` and
  `IsDonsker.exists_weakConv_empProcLInfOf_randomIndex`: **Theorem 3.6.1** with a random
  limit `ν`.
* `IsDonsker.stableConv_empProcLInfOf`: **Corollary 3.6.3** (stable and mixing convergence);
  `IsDonsker.weakConv_empProcLInfOf_prodMk`: `(𝔾ₙ, νₙ) ⇝ L ⊗ (P ∘ ν⁻¹)` (Example 1.15.7, p. 118).
* `IsDonsker.weakConv_cond_seqEmpProcLInfOf`, `IsDonsker.stableConv_seqEmpProcLInfOf`,
  `IsDonsker.weakConv_seqEmpProcLInfOf_prodMk`: **Theorem 3.6.2** on `[0, 1] × 𝓕`.
* `seqEmpProcLInfMOf`, `IsDonsker.stableConv_seqEmpProcLInfMOf`,
  `IsDonsker.exists_isKieferMullerLaw_weakConv_seqEmpProcLInfMOf_prodMk`: **Theorem 3.6.2** on
  `[0, M] × 𝓕` for natural `M ≥ 1`, with the limit the Kiefer–Müller law
  (`IsKieferMullerLaw`).
* Supporting: `WeakConv.comp_fst_prod` (weak convergence passes to `μ ⊗ ρ` for maps of the first
  factor), `iIndepFun_fst_canonLaw_prod`, `map_fst_canonLaw_prod`,
  `tendsto_measure_lt_abs_of_eventually_le`.
* Non-vacuity, for the half-value steps `x ↦ (1 + sign(x − μ))/2` (`halfStepClass`), a Donsker
  class under every law on `ℝ` that is not pointwise separable when the law has no atoms
  (`not_isPointwiseSeparable_halfStepClass`), so that the earlier versions do not apply:
  `exists_weakConv_empProcLInfOf_randomIndex_halfStepClass` (Theorem 3.6.1 with
  `ν = 1 + Z²`, `Z ~ N(0, 1)` independent of the data, `N_n = ⌊nν⌋`),
  `tendstoOuterProb_empProcLInfOf_sub_halfStepClass` (Theorem 3.6.4 with the data-dependent
  `N_n = n + 1{X₀ > 0}`), `exists_weakConv_empProcLInfOf_prodMk_halfStepClass`,
  `exists_weakConv_seqEmpProcLInfOf_prodMk_halfStepClass` and
  `exists_isKieferMullerLaw_weakConv_seqEmpProcLInfMOf_halfStepClass` (`M = 2`).

## Deviations from the book

* **Hypotheses dropped.** `N_n` need not be measurable or positive (`𝔾₀ = 0`); `c_n` is any
  real sequence tending to infinity; in Theorem 3.6.2 the `νₙ` need not be measurable, `E` need
  not be complete, and convergence in probability is in outer probability.
* **Measurable members.** All results assume the members of `𝓕` measurable (hypothesis
  `hFm`), also in Theorem 3.6.2 and Corollary 3.6.3, where the book says only "Donsker class";
  this is harmless, since `Pf` must be defined, and it matches Theorems 3.6.1 and 3.6.4.
* **Nonempty class.** Theorems 3.6.1–3.6.3 and the mixing lemmas assume `[Nonempty 𝓕]`
  (Theorem 1.5.4 in the library needs a nonempty index set); for the empty class
  `ℓ^∞(𝓕) = {0}` and the statements are trivial, but this case is not stated.
* **Route.** As in `EmpiricalProcess.Statistics.RandomSampleSize`, Theorems 3.6.1 and 3.6.4
  are proved through Anscombe's condition and Rényi mixing, not through the continuity of the
  paths of the Kiefer–Müller limit at the random time `ν` (the book's route, for `c_n = n`, is
  in `EmpiricalProcess.Statistics.RandomSampleSizePathContinuity`). Nonmeasurable suprema are
  handled by Ottaviani's inequality for outer probabilities
  (`IsDonsker.eventually_canonLaw_centeredPartialSum_le`, Proposition A.1.1, p. 595). For the
  mixing statements the marginals at `f₁, …, f_k` are those of the finite class
  `{f₁, …, f_k}`, which has the envelope `∑ |f_j|`.
* **Limits.** In Theorem 3.6.1 the limit `L` is the limit in the definition of a Donsker class;
  it is identified as a Brownian bridge elsewhere in the library. The theorems take the weak
  convergence on `(𝒳^∞, P^∞)` as a hypothesis `hL`, which `IsDonsker` provides.

## Related files

* Theorem 3.6.2 on `[0, M] × 𝓕` for every real `M`, for the book's Donsker classes:
  `EmpiricalProcess.Statistics.RandomSampleSizeRealTime`.
* Continuity in time of the sample paths of the Kiefer–Müller limit and the book's
  continuous-mapping argument at the random time `ν` (for `c_n = n`):
  `EmpiricalProcess.Statistics.RandomSampleSizePathContinuity`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### Block oscillations and Anscombe's condition -/

section Anscombe

/-- **Uniform block oscillation of the partial sums over an arbitrary Donsker class** (the time
direction of the sequential empirical process, proof of Theorem 2.12.1, (2.12.2), p. 318), on
`(𝒳^∞, P^∞)`: for every `x, η > 0` there are `K ≥ 2` blocks such that, eventually in `m`,
`P*(∃ j < K, p, q ∈ [⌊mj/K⌋, min(m, ⌊m(j+1)/K⌋)], f ∈ 𝓕 : |S_p f − S_q f| > x √m) ≤ η`, where
`S_k f = ∑_{i<k} (f(Xᵢ) − Pf)`. Only the Donsker property (`IsDonsker`, p. 130) and
measurability of the members are assumed; no pointwise separability, envelope or `L₂(P)` form.
The `𝓕`-modulus is controlled by Ottaviani's inequality for outer probabilities
(`IsDonsker.eventually_canonLaw_centeredPartialSum_le`) and the finitely many centres of a
`ρ_P`-net by `exists_blocks_centeredPartialSum`. -/
theorem IsDonsker.exists_canonLaw_blockOsc_le {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ m : ℕ in atTop, canonLaw P {ω | ∃ j < K,
      ∃ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => canonSample i ω) p -
          centeredPartialSum P f (fun i => canonSample i ω) q|} ≤ ENNReal.ofReal η := by
  classical
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (hf2 f hf).integrable one_le_two
  obtain ⟨δ, hδ, hevA⟩ := hD.eventually_canonLaw_centeredPartialSum_le hFm
    (by positivity : 0 < x / 3) (by positivity : 0 < η / 2)
  obtain ⟨S, hS𝓕, hSnet⟩ := (hD.variance_net_and_equicontinuous hFm hf2).1 δ hδ
  set η' : ℝ := η / (2 * (S.card + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  have hB : ∀ g ∈ S, ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → 0 < K ∧ ∀ n, K ≤ n → canonLaw P {ω | ∃ j < K,
      ∃ p ∈ Set.Icc (n * j / K) (min n (n * (j + 1) / K)),
      ∃ q ∈ Set.Icc (n * j / K) (min n (n * (j + 1) / K)),
        x / 3 * √(n : ℝ) < |centeredPartialSum P g (fun i => canonSample i ω) p -
          centeredPartialSum P g (fun i => canonSample i ω) q|} ≤ ENNReal.ofReal η' :=
    fun g hg => by
      simpa only [Finset.mem_Icc, Set.mem_Icc] using
        exists_blocks_centeredPartialSum measurable_canonSample (iIndepFun_canonSample P)
          (map_canonSample P) (hFm g (hS𝓕 hg)) (hf2 g (hS𝓕 hg)) (by positivity : 0 < x / 3)
          hη'
  choose! K₀ hK₀ using hB
  set K : ℕ := S.sup K₀ + 2 with hKdef
  have hKg : ∀ g ∈ S, K₀ g ≤ K := fun g hg => (Finset.le_sup hg).trans (by omega)
  refine ⟨K, by omega, ?_⟩
  filter_upwards [hevA, eventually_ge_atTop K] with m hmA hmK
  have hincl : {ω : ℕ → 𝒳 | ∃ j < K,
      ∃ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => canonSample i ω) p -
          centeredPartialSum P f (fun i => canonSample i ω) q|} ⊆
      {ω | ∃ k ≤ m, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
        x / 3 * √(m : ℝ) < |centeredPartialSum P (f - g) ω k|} ∪
      ⋃ g ∈ S, {ω | ∃ j < K, ∃ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
        ∃ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
          x / 3 * √(m : ℝ) < |centeredPartialSum P g (fun i => canonSample i ω) p -
            centeredPartialSum P g (fun i => canonSample i ω) q|} := by
    rintro ω ⟨j, hj, p, hp, q, hq, f, hf, hgt⟩
    obtain ⟨g, hgS, hfg⟩ := hSnet f hf
    have hg𝓕 : g ∈ 𝓕 := hS𝓕 hgS
    have hdec : centeredPartialSum P f ω p - centeredPartialSum P f ω q =
        centeredPartialSum P (f - g) ω p +
          (centeredPartialSum P g ω p - centeredPartialSum P g ω q) +
          -centeredPartialSum P (f - g) ω q := by
      rw [centeredPartialSum_sub (hint f hf) (hint g hg𝓕),
        centeredPartialSum_sub (hint f hf) (hint g hg𝓕)]
      ring
    change x * √(m : ℝ) < |centeredPartialSum P f ω p - centeredPartialSum P f ω q| at hgt
    rw [hdec] at hgt
    have hpm : p ≤ m := hp.2.trans (min_le_left _ _)
    have hqm : q ≤ m := hq.2.trans (min_le_left _ _)
    rcases lt_abs_add_add hgt with h | h | h
    · rw [← div_mul_eq_mul_div] at h
      exact Or.inl ⟨p, hpm, f, hf, g, hg𝓕, hfg, h⟩
    · rw [← div_mul_eq_mul_div] at h
      exact Or.inr (Set.mem_iUnion₂.2 ⟨g, hgS, j, hj, p, hp, q, hq, h⟩)
    · rw [← div_mul_eq_mul_div, abs_neg] at h
      exact Or.inl ⟨q, hqm, f, hf, g, hg𝓕, hfg, h⟩
  calc canonLaw P _ ≤ canonLaw P _ := measure_mono hincl
    _ ≤ ENNReal.ofReal (η / 2) + ∑ _g ∈ S, ENNReal.ofReal η' := by
        refine (measure_union_le _ _).trans (add_le_add hmA ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
        exact ((hK₀ g hg) K (hKg g hg)).2 m hmK
    _ = ENNReal.ofReal (η / 2) + ENNReal.ofReal (S.card * η') := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        gcongr
        rw [hη'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- **Anscombe's condition for an arbitrary Donsker class** (the core of Theorems 3.6.1 and
3.6.4, pp. 487–489), on `(𝒳^∞, P^∞)`: for a `P`-Donsker class of measurable functions
(`IsDonsker`, p. 130), `k ↦ 𝔾_k` is uniformly continuous in outer probability on the relative
scale (`AnscombeCondition`). This removes the `L₂` form, the integrable envelope and the
pointwise separability of `anscombeCondition_of_donsker`. The proof is that of
`anscombeCondition_of_donsker`, with the block oscillations of
`IsDonsker.exists_canonLaw_blockOsc_le`. -/
theorem IsDonsker.anscombeCondition {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) : AnscombeCondition (canonLaw P) canonSample P 𝓕 := by
  intro x η hx hη
  obtain ⟨K, hK2, hev⟩ := hD.exists_canonLaw_blockOsc_le hFm (by positivity : 0 < x / 5) hη
  have hK0 : 0 < K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  refine ⟨1 / K, by positivity, ?_⟩
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 hev
  filter_upwards [eventually_ge_atTop (max K m0)] with a ha
  have haK : K ≤ a := (le_max_left _ _).trans ha
  refine (measure_mono ?_).trans (hm0 (2 * a) (by have := le_max_right K m0; omega))
  rintro ω ⟨k, hk, f, hf, hgt⟩
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  set s : ℕ → ℝ := fun n => centeredPartialSum P f (fun i => canonSample i ω) n with hsdef
  have hb : ∀ j < K, ∀ p ∈ Set.Icc ((2 * a) * j / K) (min (2 * a) ((2 * a) * (j + 1) / K)),
      ∀ q ∈ Set.Icc ((2 * a) * j / K) (min (2 * a) ((2 * a) * (j + 1) / K)),
        |s p - s q| ≤ x / 5 * √((2 * a : ℕ) : ℝ) :=
    fun j hj p hp q hq => hnot j hj p hp q hq f hf
  have hs0 : s 0 = 0 := by simp [hsdef, centeredPartialSum]
  have har : (K : ℝ) ≤ a := by exact_mod_cast haK
  have ha0 : (0 : ℝ) < a := by linarith
  have hkK : |(k : ℝ) - a| ≤ a / K := by rw [div_eq_inv_mul, ← one_div]; exact hk
  have haK2 : (a : ℝ) / K ≤ a / 2 := div_le_div_of_nonneg_left ha0.le (by norm_num) hKr
  have hk2 : (a : ℝ) / 2 ≤ k := by
    have := (abs_le.1 (hkK.trans haK2)).1
    linarith
  have hkm : k ≤ 2 * a := by
    have := (abs_le.1 (hkK.trans haK2)).2
    have : (k : ℝ) ≤ 2 * a := by linarith
    exact_mod_cast this
  have hD' : (a : ℝ) / K ≤ ((2 * a / K : ℕ) : ℝ) := by
    have h1 := Nat.div_add_mod (2 * a) K
    have h2 := Nat.mod_lt (2 * a) hK0
    have h3 : a ≤ K * (2 * a / K) := by
      generalize K * (2 * a / K) = M at h1
      omega
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < K)]
    have : (a : ℝ) ≤ K * ((2 * a / K : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have hka : |s k - s a| ≤ 2 * (x / 5 * √((2 * a : ℕ) : ℝ)) := by
    rcases le_total k a with h | h
    · refine abs_sub_le_two_mul_of_block hK0 hb h (by omega) ?_
      have : (a : ℝ) ≤ k + ((2 * a / K : ℕ) : ℝ) := by
        have := (abs_le.1 hkK).1
        linarith
      exact_mod_cast this
    · rw [abs_sub_comm]
      refine abs_sub_le_two_mul_of_block hK0 hb h hkm ?_
      have : (k : ℝ) ≤ a + ((2 * a / K : ℕ) : ℝ) := by
        have := (abs_le.1 hkK).2
        linarith
      exact_mod_cast this
  have hkb : |s k| ≤ K * (x / 5 * √((2 * a : ℕ) : ℝ)) := abs_le_mul_of_block hK0 hs0 hb hkm
  have hmain := abs_div_sqrt_sub_div_sqrt_le (e := 1 / K) ha0 hk2
    (by rw [one_div_mul_eq_div]; exact hkK) hka hkb
  have e1 := empProc_eq_centeredPartialSum P f (fun i => canonSample i ω) k
  have e2 := empProc_eq_centeredPartialSum P f (fun i => canonSample i ω) a
  beta_reduce at e1 e2
  rw [e1, e2, inv_mul_eq_div, inv_mul_eq_div] at hgt
  have hs2 : √((2 * a : ℕ) : ℝ) = √2 * √(a : ℝ) := by
    push_cast
    exact Real.sqrt_mul (by norm_num) _
  have hsa := Real.sqrt_pos.2 ha0
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2lt : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hbound : (2 * (x / 5 * √((2 * a : ℕ) : ℝ)) + √2 * (1 / K) *
      (K * (x / 5 * √((2 * a : ℕ) : ℝ)))) / √(a : ℝ) = (2 * √2 + 2) * (x / 5) := by
    rw [hs2]
    field_simp
    nlinarith [hsq2]
  rw [hbound] at hmain
  have : (2 * √2 + 2) * (x / 5) < x := by nlinarith
  linarith

omit [IsProbabilityMeasure P] in
/-- Anscombe's condition transfers from `(Ω, μ)` to the product `(Ω × 𝒵, μ ⊗ ρ)` with the
observations read off the first factor: the outer probability of a cylinder `A × 𝒵` is
`μ*(A)` (`Measure.prod_prod` holds for arbitrary sets). -/
theorem AnscombeCondition.comp_fst_prod {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μ : Measure Ω} [SFinite μ] {X : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (h : AnscombeCondition μ X P 𝓕) (ρ : Measure 𝒵) [IsProbabilityMeasure ρ] :
    AnscombeCondition (μ.prod ρ) (fun i p => X i p.1) P 𝓕 := by
  intro x η hx hη
  obtain ⟨ε, hε, hev⟩ := h x η hx hη
  refine ⟨ε, hε, hev.mono fun a ha => le_of_eq_of_le ?_ ha⟩
  rw [show {p : Ω × 𝒵 | ∃ k : ℕ, |(k : ℝ) - a| ≤ ε * a ∧ ∃ f ∈ 𝓕,
      x < |empProc P f (fun i : Fin k => X i p.1) - empProc P f (fun i : Fin a => X i p.1)|} =
      {ω | ∃ k : ℕ, |(k : ℝ) - a| ≤ ε * a ∧ ∃ f ∈ 𝓕,
        x < |empProc P f (fun i : Fin k => X i ω) - empProc P f (fun i : Fin a => X i ω)|} ×ˢ
        Set.univ by ext; simp, Measure.prod_prod, measure_univ, mul_one]

end Anscombe

/-! ### Theorem 3.6.4 for arbitrary Donsker classes -/

section RandomIndex

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

omit [IsProbabilityMeasure P] in
/-- **Theorem 3.6.4, general form, without envelope** (p. 489): the analogue of
`distTendstoOuterProb_empProcLInf_of_anscombe` for the empirical process `empProcLInfOf` of a
class with `sup_f |f(x) − Pf| < ∞` for every `x` (the standing assumption of p. 130), which
needs no integrable envelope. If Anscombe's condition holds, `a_n → ∞` is deterministic and the
`ℕ`-valued maps `N_n` satisfy `P*(|N_n − a_n| > ε a_n) → 0` for every `ε > 0`, then
`‖𝔾_{N_n} − 𝔾_{a_n}‖_𝓕 → 0` in outer probability. -/
theorem distTendstoOuterProb_empProcLInfOf_of_anscombe {𝓕 : Set (𝒳 → ℝ)}
    (hA : AnscombeCondition μ X P 𝓕) (hB : IsPointwiseCenteredBounded P 𝓕) {N : ℕ → Ω → ℕ}
    {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hN : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε * a n < |(N n ω : ℝ) - a n|}) atTop (𝓝 0)) :
    DistTendstoOuterProb (fun _ : ℕ => μ)
      (fun n ω => empProcLInfOf P hB (fun i : Fin (N n ω) => X i ω))
      (fun n ω => empProcLInfOf P hB (fun i : Fin (a n) => X i ω)) atTop := by
  intro y hy
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hrpos, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr : 0 < r := ENNReal.ofReal_pos.1 hrpos
  obtain ⟨e, he, hev⟩ := hA y (r / 2) hy (by positivity)
  have h2 := (ENNReal.tendsto_nhds_zero.1 (hN e he)) (ENNReal.ofReal (r / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [ha.eventually hev, h2] with n hn1 hn2
  have hincl : {ω | y < dist (empProcLInfOf P hB (fun i : Fin (N n ω) => X i ω))
      (empProcLInfOf P hB (fun i : Fin (a n) => X i ω))} ⊆
      {ω | e * a n < |(N n ω : ℝ) - a n|} ∪ {ω | ∃ k : ℕ, |(k : ℝ) - a n| ≤ e * a n ∧
        ∃ f ∈ 𝓕, y < |empProc P f (fun i : Fin k => X i ω) -
          empProc P f (fun i : Fin (a n) => X i ω)|} := by
    intro ω hω
    by_cases hNa : e * a n < |(N n ω : ℝ) - a n|
    · exact Or.inl hNa
    · refine Or.inr ⟨N n ω, not_lt.1 hNa, ?_⟩
      obtain ⟨f, hf⟩ := exists_lt_abs_sub_of_lt_dist hy hω
      exact ⟨f.1, f.2, hf⟩
  calc _ ≤ _ := measure_mono hincl
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) :=
        (measure_union_le _ _).trans (add_le_add hn2 hn1)
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ ≤ ε := hrε.le

/-- **Theorem 3.6.4** (Donsker random sample size, p. 489) **for an arbitrary Donsker class**:
let `𝓕` be a `P`-Donsker class of measurable functions (`IsDonsker`, p. 130) and let the
observations be the coordinates of the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ ρ)`, where `(𝒵, ρ)` is
any probability space carrying additional randomness. If the `ℕ`-valued maps `N_n` satisfy
`N_n / n → 1` in outer probability, then `𝔾_{N_n} − 𝔾_n → 0` in outer probability in
`ℓ^∞(𝓕)`.

Relative to the book: no measurability or positivity of `N_n` (`𝔾₀ = 0`); `N_n` may depend on
the observations and on the extra factor (the canonical case is `𝒵` a point). Relative to
`tendstoOuterProb_empProcLInf_sub`: no `L₂` form, envelope or pointwise separability. Proof:
`IsDonsker.anscombeCondition`, transferred to the product, and
`distTendstoOuterProb_empProcLInfOf_of_anscombe`. -/
theorem IsDonsker.tendstoOuterProb_empProcLInfOf_sub {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {𝒵 : Type*} [MeasurableSpace 𝒵] (ρ : Measure 𝒵)
    [IsProbabilityMeasure ρ] {N : ℕ → (ℕ → 𝒳) × 𝒵 → ℕ}
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((canonLaw P).prod ρ)
      {p | ε < |(N n p : ℝ) / n - 1|}) atTop (𝓝 0)) :
    TendstoOuterProb ((canonLaw P).prod ρ)
      (fun n p => empProcLInfOf P hD.1 (fun i : Fin (N n p) => p.1 i) -
        empProcLInfOf P hD.1 (fun i : Fin n => p.1 i)) atTop (fun _ => 0) := by
  have hA := (hD.anscombeCondition hFm).comp_fst_prod ρ
  have hN' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((canonLaw P).prod ρ)
      {p | ε * (id n : ℕ) < |(N n p : ℝ) - (id n : ℕ)|}) atTop (𝓝 0) := by
    intro ε hε
    refine (hN ε hε).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    congr 1
    ext p
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Set.mem_ofPred_eq, id]
    rw [show (N n p : ℝ) / n - 1 = ((N n p : ℝ) - n) / n by field_simp, abs_div,
      abs_of_pos hn', lt_div_iff₀ hn']
  have := distTendstoOuterProb_empProcLInfOf_of_anscombe hA hD.1 tendsto_id hN'
  intro ε hε
  refine (this ε hε).congr fun n => ?_
  congr 1
  ext p
  simp [dist_eq_norm, canonSample]

end RandomIndex

/-! ### Observations on a product space -/

section ProductSpace

/-- Weak convergence on `(α, μ)` transfers to `(α × β, μ ⊗ ρ)` for maps read off the first
factor: the outer probability of a cylinder `A × β` is `μ*(A)`, so the closed-set criterion
(Theorem 1.3.4 (iii), p. 17) passes over. -/
theorem WeakConv.comp_fst_prod {ι α β D : Type*} {l : Filter ι} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {ρ : Measure β}
    [IsProbabilityMeasure ρ] [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {Y : ι → α → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv (fun _ : ι => μ) Y l L) :
    WeakConv (fun _ : ι => μ.prod ρ) (fun i p => Y i p.1) l L :=
  weakConv_of_forall_isClosed fun F hF => by
    refine le_of_eq_of_le ?_ (h.limsup_measure_le_of_isClosed hF)
    congr 1
    funext i
    rw [show {p : α × β | Y i p.1 ∈ F} = {ω | Y i ω ∈ F} ×ˢ Set.univ by ext; simp,
      Measure.prod_prod, measure_univ, mul_one]

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- The coordinates of the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ ρ)` are independent. -/
theorem iIndepFun_fst_canonLaw_prod (ρ : Measure 𝒵) [IsProbabilityMeasure ρ] :
    iIndepFun (fun i (p : (ℕ → 𝒳) × 𝒵) => p.1 i) ((canonLaw P).prod ρ) := by
  have e : ∀ A : Set (ℕ → 𝒳), ((canonLaw P).prod ρ) (Prod.fst ⁻¹' A) = canonLaw P A := fun A => by
    rw [show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set 𝒵) by ext; simp, Measure.prod_prod,
      measure_univ, mul_one]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have h := (iIndepFun_canonSample P).measure_inter_preimage_eq_mul S hs
  rw [show (⋂ i ∈ S, (fun p : (ℕ → 𝒳) × 𝒵 => p.1 i) ⁻¹' sets i) =
      Prod.fst ⁻¹' (⋂ i ∈ S, canonSample i ⁻¹' sets i) by ext; simp [canonSample], e, h]
  exact Finset.prod_congr rfl fun i _ => (e _).symm

/-- The coordinates of the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ ρ)` have law `P`. -/
theorem map_fst_canonLaw_prod (ρ : Measure 𝒵) [IsProbabilityMeasure ρ] (i : ℕ) :
    ((canonLaw P).prod ρ).map (fun p : (ℕ → 𝒳) × 𝒵 => p.1 i) = P := by
  rw [show (fun p : (ℕ → 𝒳) × 𝒵 => p.1 i) = canonSample i ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_canonSample i) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, map_canonSample]

/-- `IsDonsker.exists_canonLaw_blockOsc_le` on the product `(𝒳^∞ × 𝒵, P^∞ ⊗ ρ)`. -/
theorem IsDonsker.exists_prod_blockOsc_le {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (ρ : Measure 𝒵) [IsProbabilityMeasure ρ] {x η : ℝ}
    (hx : 0 < x) (hη : 0 < η) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ((canonLaw P).prod ρ) {p | ∃ j < K,
      ∃ a ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ b ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => p.1 i) a -
          centeredPartialSum P f (fun i => p.1 i) b|} ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hev⟩ := hD.exists_canonLaw_blockOsc_le hFm hx hη
  refine ⟨K, hK, hev.mono fun m hm => le_of_eq_of_le ?_ hm⟩
  rw [show {p : (ℕ → 𝒳) × 𝒵 | ∃ j < K,
      ∃ a ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ b ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => p.1 i) a -
          centeredPartialSum P f (fun i => p.1 i) b|} =
      {ω : ℕ → 𝒳 | ∃ j < K,
      ∃ a ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ b ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => canonSample i ω) a -
          centeredPartialSum P f (fun i => canonSample i ω) b|} ×ˢ Set.univ by
      ext; simp [canonSample], Measure.prod_prod, measure_univ, mul_one]

/-- **Rényi mixing of the empirical process of an arbitrary Donsker class** (Corollary 3.6.3,
p. 489, in the form of convergence under every conditional law). Let `𝓕` be a nonempty
`P`-Donsker class of measurable functions (`IsDonsker`, p. 130), let the observations be the
coordinates of the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ ρ)`, and let `𝔾ₙ ⇝ L` on `(𝒳^∞, P^∞)`.
Then `𝔾ₙ ⇝ L` under `P(· | B)` for every measurable `B ⊆ 𝒳^∞ × 𝒵` with `P(B) > 0`.

This is `weakConv_cond_empProcLInf` without the `L₂` form, the envelope and pointwise
separability. Proof: asymptotic tightness passes to the product and to `P(· | B)`; the
marginals at `f₁, …, f_k ∈ 𝓕` are those of the empirical process of the finite class
`{f₁, …, f_k}` (envelope `∑ |f_j|`), which converge under `P(· | B)` by the mixing lemma
`tendsto_setIntegral_coordVec_empProcLInf`; Theorem 1.5.4 gives a tight limit `L_B`. Taking
`B` the whole space identifies `L` (uniqueness of weak limits), and `L_B = L` by Lemma 1.5.3. -/
theorem IsDonsker.weakConv_cond_empProcLInfOf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (ρ : Measure 𝒵) [IsProbabilityMeasure ρ]
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hD.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {B : Set ((ℕ → 𝒳) × 𝒵)} (hB : MeasurableSet B) (hB0 : ((canonLaw P).prod ρ) B ≠ 0) :
    WeakConv (fun _ : ℕ => ProbabilityTheory.cond ((canonLaw P).prod ρ) B)
      (fun n p => empProcLInfOf P hD.1 (fun i : Fin n => p.1 i)) atTop L := by
  classical
  set μ := (canonLaw P).prod ρ with hμdef
  set X : ℕ → (ℕ → 𝒳) × 𝒵 → 𝒳 := fun i p => p.1 i with hXdef
  have hX : ∀ i, Measurable (X i) := fun i => (measurable_pi_apply i).comp measurable_fst
  have hind : iIndepFun X μ := iIndepFun_fst_canonLaw_prod ρ
  have hP : μ.map (X 0) = P := map_fst_canonLaw_prod ρ 0
  have hid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by
      rw [hP]; exact map_fst_canonLaw_prod ρ i⟩
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  set Y : ℕ → (ℕ → 𝒳) × 𝒵 → LInf 𝓕 := fun n p => empProcLInfOf P hD.1 (fun i : Fin n => p.1 i)
    with hYdef
  set N : ∀ k, (Fin k → 𝓕) → Measure (EuclideanSpace ℝ (Fin k)) := fun k c =>
    multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (c j : 𝒳 → ℝ)) with hNdef
  -- the limit `L` is tight
  have hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L K := by
    have hD' := hD
    obtain ⟨hB', ν, hν, hνt, hw⟩ := hD'
    rw [← hw.unique hL]
    exact hνt
  have hT : AsymptoticallyTight (fun _ : ℕ => μ) Y atTop :=
    (hL.asymptoticallyTight_of_isTight hLt).comp_fst_prod (μ₂ := fun _ => ρ)
  -- the marginals under every conditional law
  have hmarg : ∀ B' : Set ((ℕ → 𝒳) × 𝒵), MeasurableSet B' → μ B' ≠ 0 →
      ∀ k (c : Fin k → 𝓕), WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ B')
        (fun n p => coordVec c (Y n p)) atTop (N k c) := by
    intro B' hB' hB'0 k c
    have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB'0
    have hBr : μ.real B' ≠ 0 := (ENNReal.toReal_pos hB'0 (measure_ne_top _ _)).ne'
    set 𝓕c : Set (𝒳 → ℝ) := Set.range fun j => (c j : 𝒳 → ℝ) with h𝓕c
    set φ : Fin k → 𝓕c := fun j => ⟨c j, j, rfl⟩ with hφdef
    set G : 𝒳 → ℝ := fun z => ∑ j, |(c j : 𝒳 → ℝ) z| with hGdef
    have hG : ∀ f ∈ 𝓕c, ∀ z, |f z| ≤ G z := by
      rintro _ ⟨j, rfl⟩ z
      exact Finset.single_le_sum (f := fun j => |(c j : 𝒳 → ℝ) z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hGi : Integrable G (μ.map (X 0)) := by
      rw [hP]
      exact integrable_finsetSum _ fun j _ => ((hf2 _ (c j).2).integrable one_le_two).abs
    have hFmc : ∀ f ∈ 𝓕c, Measurable f := by
      rintro _ ⟨j, rfl⟩
      exact hFm _ (c j).2
    have hf2c : ∀ f ∈ 𝓕c, MemLp f 2 (μ.map (X 0)) := by
      rintro _ ⟨j, rfl⟩
      rw [hP]
      exact hf2 _ (c j).2
    have hcv : (fun n p => coordVec c (Y n p)) = fun n p =>
        coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p)) := by
      funext n p
      simp only [coordVec, hYdef, empProcLInfOf_apply, empProcLInf_apply, hP]
      rfl
    rw [hcv]
    refine weakConv_of_lipschitz fun f hlip _ c' hc' => ?_
    obtain ⟨Kf, hKf⟩ := hlip
    have hlim := tendsto_setIntegral_coordVec_empProcLInf hX hind hid hFmc hGi hG hf2c φ f hKf
      hB'
    have hfm : ∀ n, Measurable fun p =>
        f (coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p))) := fun n =>
      f.continuous.measurable.comp (measurable_coordVec_empProcLInf hX hFmc hGi hG φ n)
    have hfb : ∀ n, IsBoundedMap fun p =>
        f (coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p))) := fun n =>
      ⟨‖f‖, fun ω => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩
    have e : ∀ n, innerExp (ProbabilityTheory.cond μ B') (fun p =>
        f (coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p)))) =
        (μ.real B')⁻¹ * ∫ p in B', f (coordVec φ
          (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p))) ∂μ := fun n => by
      rw [innerExp_eq_integral (hfb n) (hfm n), ProbabilityTheory.cond,
        integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
    have hlim' : Tendsto (fun n => innerExp (ProbabilityTheory.cond μ B') (fun p =>
        f (coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p))))) atTop
        (𝓝 (∫ v, f v ∂(N k c))) := by
      simp_rw [e]
      have := hlim.const_mul (μ.real B')⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ hBr, one_mul] at this
    exact hlim'.eventually (lt_mem_nhds hc')
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB0
  obtain ⟨LB, hLBp, hLBt, hW, hmB⟩ :=
    exists_weakConv_of_asymptoticallyTight N (hT.cond hB hB0) (hmarg B hB hB0)
  have hU0 : μ Set.univ ≠ 0 := by simp
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ Set.univ) :=
    ProbabilityTheory.cond_isProbabilityMeasure hU0
  obtain ⟨L1, hL1p, hL1t, hW1, hm1⟩ :=
    exists_weakConv_of_asymptoticallyTight N (hT.cond MeasurableSet.univ hU0)
      (hmarg Set.univ MeasurableSet.univ hU0)
  rw [ProbabilityTheory.cond_univ] at hW1
  have hL1 : L1 = L := hW1.unique (hL.comp_fst_prod (ρ := ρ))
  have hEq : LB = L1 := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hLBt hL1t fun k c => ?_
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable,
      integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable, hmB k c g, hm1 k c g]
  rw [← hL1, ← hEq]
  exact hW

end ProductSpace

/-! ### Theorem 3.6.1 for arbitrary Donsker classes -/

section RandomLimit

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- **Theorem 3.6.1** (Donsker random sample size, p. 487) **for an arbitrary Donsker class**,
with a random limit `ν`. Let `𝓕` be a nonempty `P`-Donsker class of measurable functions
(`IsDonsker`, p. 130), with `𝔾ₙ ⇝ L` in `ℓ^∞(𝓕)` on `(𝒳^∞, P^∞)`. Let the observations be the
coordinates of the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`, where `(𝒵, Q)` is any probability space
carrying additional randomness. Let `N_n` be `ℕ`-valued maps with `N_n / c_n → ν` in outer
probability, for a deterministic real sequence `c_n → ∞` and a random variable `ν` with
`P(ν > 0) = 1`. Then `𝔾_{N_n} ⇝ L`.

Relative to the book: `N_n` need not be measurable or positive (`𝔾₀ = 0`), and `c_n` need not
be integer valued. `N_n` and `ν` may depend on the observations and on the extra factor, so `ν`
may be independent of the data. `ν` must be measurable (the book's "random variable").
Relative to `weakConv_empProcLInf_randomIndex`: no `L₂` form, envelope or pointwise
separability.

The proof is that of `weakConv_empProcLInf_randomIndex`: discretize `ν`, compare `𝔾_{N_n}`
with `𝔾_{⌈c_n t_j⌉}` on each cell by the block oscillations
(`IsDonsker.exists_prod_blockOsc_le`), and use Rényi mixing on each cell
(`IsDonsker.weakConv_cond_empProcLInfOf`). The book's route through the Kiefer–Müller process at
the random time `ν` is not used. That proof also has a small gap in its last step (p. 488):
for indices `k` outside the range of `c_n` it sets `N'_k = kν`, which is not integer valued, and
an integer choice such as `N'_k = k` breaks `N'_k / k → ν`; a choice like `⌈kν⌉` repairs it. The
route here does not relabel indices. -/
theorem IsDonsker.weakConv_empProcLInfOf_randomIndex {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {N : ℕ → (ℕ → 𝒳) × 𝒵 → ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : (ℕ → 𝒳) × 𝒵 → ℝ} (hνm : Measurable ν) (hνpos : ∀ᵐ p ∂(canonLaw P).prod Q, 0 < ν p)
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((canonLaw P).prod Q)
      {p | ε < |(N n p : ℝ) / c n - ν p|}) atTop (𝓝 0)) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
      (fun n p => empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i)) atTop L := by
  classical
  set μ := (canonLaw P).prod Q with hμdef
  set Gp : ℕ → (ℕ → 𝒳) × 𝒵 → LInf 𝓕 := fun k ω => empProcLInfOf P hDon.1
    (fun i : Fin k => ω.1 i) with hGpdef
  have key : ∀ F : Set (LInf 𝓕), IsClosed F → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop, μ {ω | Gp (N n ω) ω ∈ F} ≤
        L (Metric.cthickening ρ F) + ENNReal.ofReal (4 * η) := by
    intro F hF ρ hρ η hη
    obtain ⟨δ₀, M, hδ₀, hδ₀2, hM1, hE1⟩ := exists_measure_lt_or_lt_le hνm hνpos hη
    set D : ℝ := 3 * M / δ₀ with hDdef
    have hDpos : 0 < D := by positivity
    have hDδ : D * δ₀ = 3 * M := by rw [hDdef]; field_simp
    set x : ℝ := ρ / (4 * √D) with hxdef
    have hsD := Real.sqrt_pos.2 hDpos
    have hx : 0 < x := by positivity
    have hxD : (2 + √2) * x * √D ≤ ρ := by
      have h2 : √2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have : x * √D = ρ / 4 := by rw [hxdef]; field_simp
      rw [mul_assoc, this]
      have := mul_le_mul_of_nonneg_right h2.le (by positivity : (0 : ℝ) ≤ ρ / 4)
      linarith
    obtain ⟨K, hK2, hev⟩ := hDon.exists_prod_blockOsc_le hFm Q hx hη
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev
    have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    set h : ℝ := δ₀ / (3 * K) with hhdef
    have hh : 0 < h := by positivity
    have h3hK : 3 * h * K = δ₀ := by rw [hhdef]; field_simp
    have hhδ : h ≤ δ₀ / 2 :=
      div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by linarith)
    have hhM : h ≤ M := by linarith
    set r : ℕ := ⌊(M - δ₀) / h⌋₊ + 1 with hrdef
    set B : ℕ → Set ((ℕ → 𝒳) × 𝒵) := fun j => {ω | δ₀ ≤ ν ω ∧ ⌊(ν ω - δ₀) / h⌋₊ = j} with hBdef
    have hBm : ∀ j, MeasurableSet (B j) := fun j =>
      (measurableSet_le measurable_const hνm).inter
        (measurableSet_eq_fun ((hνm.sub_const _).div_const _).nat_floor measurable_const)
    set t : ℕ → ℝ := fun j => δ₀ + j * h with htdef
    have ht0 : ∀ j, δ₀ ≤ t j := fun j => by
      simp only [htdef]
      have : (0 : ℝ) ≤ j * h := by positivity
      linarith
    set a : ℕ → ℕ → ℕ := fun j n => ⌈c n * t j⌉₊ with hadef
    have ha : ∀ j, Tendsto (a j) atTop atTop := fun j =>
      tendsto_nat_ceil_atTop.comp (hc.atTop_mul_const (hδ₀.trans_le (ht0 j)))
    -- each cell: conditional portmanteau
    have hj : ∀ j, ∀ᶠ n in atTop,
        μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F}) ≤
          μ (B j) * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) := by
      intro j
      by_cases hB0 : μ (B j) = 0
      · refine Eventually.of_forall fun n => ?_
        rw [hB0, zero_mul]
        exact le_of_le_of_eq (measure_mono Set.inter_subset_left) hB0
      · have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB0
        have hW := hDon.weakConv_cond_empProcLInfOf hFm Q hL (hBm j) hB0
        have hWa : WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ (B j))
            (fun n ω => Gp (a j n) ω) atTop L := fun f => (hW f).comp (ha j)
        have hls := hWa.limsup_measure_le_of_isClosed (F := Metric.cthickening ρ F)
          Metric.isClosed_cthickening
        have hlt := hls.trans_lt (ENNReal.lt_add_right (measure_ne_top L _)
          (ENNReal.ofReal_pos.2 hη).ne')
        filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
        rw [ProbabilityTheory.cond_apply (hBm j)] at hn
        calc μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F})
            = μ (B j) * ((μ (B j))⁻¹ *
                μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F})) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hB0 (measure_ne_top _ _), one_mul]
          _ ≤ _ := mul_le_mul_right hn.le _
    have hall := (Filter.eventually_all_finset (Finset.range r)).2 fun j _ => hj j
    have hE2 := (ENNReal.tendsto_nhds_zero.1 (hN h hh)) (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.2 hη)
    have hm : Tendsto (fun n => ⌈2 * M * c n⌉₊) atTop atTop :=
      tendsto_nat_ceil_atTop.comp (hc.const_mul_atTop (by positivity))
    filter_upwards [hall, hE2, hc.eventually_ge_atTop (1 / h), hm.eventually_ge_atTop m₀]
      with n hn hn2 hcn hmn
    set m : ℕ := ⌈2 * M * c n⌉₊ with hmdef
    have hcpos : 0 < c n := lt_of_lt_of_le (by positivity) hcn
    have hhc : 1 ≤ h * c n := by rwa [div_le_iff₀ hh, mul_comm] at hcn
    have hMc : 1 ≤ M * c n := hhc.trans (mul_le_mul_of_nonneg_right hhM hcpos.le)
    have hm1 : 2 * M * c n ≤ m := Nat.le_ceil _
    have hm2 : (m : ℝ) < 2 * M * c n + 1 := Nat.ceil_lt_add_one (by positivity)
    -- the events
    set E1 : Set ((ℕ → 𝒳) × 𝒵) := {ω | ν ω < δ₀ ∨ M < ν ω}
    set E2 : Set ((ℕ → 𝒳) × 𝒵) := {ω | h < |(N n ω : ℝ) / c n - ν ω|}
    set E3 : Set ((ℕ → 𝒳) × 𝒵) := {ω | ∃ j < K,
      ∃ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => ω.1 i) p -
          centeredPartialSum P f (fun i => ω.1 i) q|}
    have hincl : {ω | Gp (N n ω) ω ∈ F} ⊆ E1 ∪ E2 ∪ E3 ∪
        ⋃ j ∈ Finset.range r, (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F}) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
      simp only [E1, Set.mem_ofPred_eq, not_or, not_lt] at h1
      simp only [E2, Set.mem_ofPred_eq, not_lt] at h2
      simp only [E3, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h3
      obtain ⟨hν1, hν2⟩ := h1
      set j : ℕ := ⌊(ν ω - δ₀) / h⌋₊ with hjdef
      have hνδ : 0 ≤ (ν ω - δ₀) / h := div_nonneg (by linarith) hh.le
      have hjr : j ∈ Finset.range r := by
        refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
        exact div_le_div_of_nonneg_right (by linarith) hh.le
      have hBj : ω ∈ B j := ⟨hν1, rfl⟩
      refine h4 (Set.mem_biUnion hjr ⟨hBj, ?_⟩)
      -- the cell bounds
      have hj1 : (j : ℝ) ≤ (ν ω - δ₀) / h := Nat.floor_le hνδ
      have hj2 : (ν ω - δ₀) / h < j + 1 := Nat.lt_floor_add_one _
      have ht1 : t j ≤ ν ω := by
        simp only [htdef]; rw [le_div_iff₀ hh] at hj1; linarith
      have ht2 : ν ω < t j + h := by
        simp only [htdef]; rw [div_lt_iff₀ hh] at hj2; linarith
      have hNc : |(N n ω : ℝ) - c n * ν ω| ≤ h * c n := by
        have e : (N n ω : ℝ) / c n - ν ω = ((N n ω : ℝ) - c n * ν ω) / c n := by
          field_simp
        rw [e, abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos] at h2
        exact h2
      set p : ℕ := N n ω with hpdef
      set q : ℕ := a j n with hqdef
      have hq1 : c n * t j ≤ q := Nat.le_ceil _
      have hq2 : (q : ℝ) < c n * t j + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hcpos.le (hδ₀.le.trans (ht0 j)))
      have hct1 : c n * t j ≤ c n * ν ω := mul_le_mul_of_nonneg_left ht1 hcpos.le
      have hct2 : c n * ν ω ≤ c n * t j + h * c n := by
        have := mul_lt_mul_of_pos_left ht2 hcpos
        linarith
      have hcδ : c n * δ₀ ≤ c n * t j := mul_le_mul_of_nonneg_left (ht0 j) hcpos.le
      have hcM : c n * ν ω ≤ M * c n := by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hν2 hcpos.le
      have hhcM : h * c n ≤ M * c n := mul_le_mul_of_nonneg_right hhM hcpos.le
      have e1 := abs_le.1 hNc
      have hqδ : c n * δ₀ ≤ q := hcδ.trans hq1
      have hpq : |(p : ℝ) - q| ≤ q / K := by
        have hKpos : (0 : ℝ) < K := by linarith
        rw [le_div_iff₀ hKpos]
        have hd : |(p : ℝ) - q| ≤ 3 * h * c n := by
          rw [abs_le]; constructor <;> linarith
        calc |(p : ℝ) - q| * K ≤ 3 * h * c n * K := mul_le_mul_of_nonneg_right hd hKpos.le
          _ = c n * δ₀ := by rw [← h3hK]; ring
          _ ≤ q := hqδ
      have hpm : p ≤ m := by
        have : (p : ℝ) ≤ m := by linarith
        exact_mod_cast this
      have hqm : q ≤ m := by
        have : (q : ℝ) ≤ m := by linarith
        exact_mod_cast this
      have hq0 : 0 < q := by
        have : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqδ
        exact_mod_cast this
      have hmq : (m : ℝ) ≤ D * q := by
        have h1 : D * (c n * δ₀) = 3 * M * c n := by rw [← hDδ]; ring
        have h2 : D * (c n * δ₀) ≤ D * q := mul_le_mul_of_nonneg_left hqδ hDpos.le
        linarith
      refine Metric.mem_cthickening_of_dist_le _ (Gp (N n ω) ω) ρ F hω ?_
      rw [dist_eq_norm]
      refine lp.norm_le_of_forall_le hρ.le fun f => ?_
      have hb : ∀ j' < K, ∀ p' ∈ Set.Icc (m * j' / K) (min m (m * (j' + 1) / K)),
          ∀ q' ∈ Set.Icc (m * j' / K) (min m (m * (j' + 1) / K)),
            |centeredPartialSum P f (fun i => ω.1 i) p' -
              centeredPartialSum P f (fun i => ω.1 i) q'| ≤ x * √(m : ℝ) :=
        fun j' hj' p' hp' q' hq' => h3 j' hj' p' hp' q' hq' f f.2
      have := abs_empProc_sub_le_of_block hK2 hb hpm hqm hq0 hpq hmq
      simp only [hGpdef, FunLike.coe_sub, Pi.sub_apply, empProcLInfOf_apply, Real.norm_eq_abs]
      rw [abs_sub_comm]
      exact this.trans hxD
    -- the bound
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range r)) B := fun j _ j' _ hjj' =>
      Set.disjoint_left.2 fun ω h1 h2 => hjj' (h1.2.symm.trans h2.2)
    have hsumB : ∑ j ∈ Finset.range r, μ (B j) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj fun j _ => hBm j]
      exact prob_le_one
    calc μ {ω | Gp (N n ω) ω ∈ F}
        ≤ μ (E1 ∪ E2 ∪ E3 ∪
          ⋃ j ∈ Finset.range r, (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F})) :=
          measure_mono hincl
      _ ≤ μ E1 + μ E2 + μ E3 + ∑ j ∈ Finset.range r,
          μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F}) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ (measure_biUnion_finset_le _ _))
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η +
          ∑ j ∈ Finset.range r, μ (B j) * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) :=
          add_le_add (add_le_add (add_le_add hE1 hn2) (hm₀ m hmn))
            (Finset.sum_le_sum fun j hj => hn j hj)
      _ = ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η +
          (∑ j ∈ Finset.range r, μ (B j)) * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) := by
          rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η +
          1 * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) := by gcongr
      _ = L (Metric.cthickening ρ F) + ENNReal.ofReal (4 * η) := by
          rw [one_mul, show (4 : ℝ) * η = η + η + η + η by ring,
            ENNReal.ofReal_add (by positivity) hη.le, ENNReal.ofReal_add (by positivity) hη.le,
            ENNReal.ofReal_add hη.le hη.le]
          ring
  -- the closed-set criterion
  refine weakConv_of_forall_isClosed fun F hF => ENNReal.le_of_forall_pos_le_add
    fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  have hth := tendsto_measure_cthickening_of_isClosed (μ := L) ⟨1, one_pos, measure_ne_top _ _⟩
    hF
  have hlt : L F < L F + (ε / 2 : ℝ≥0) :=
    ENNReal.lt_add_right (measure_ne_top _ _) (by simpa using hε.ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hth.eventually (gt_mem_nhds hlt))
  have hρ : L (Metric.cthickening (δ / 2) F) < L F + (ε / 2 : ℝ≥0) :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have hb := key F hF (δ / 2) (half_pos hδ) (ε / 8) (by positivity)
  refine (limsup_le_of_le (h := hb)).trans ?_
  have e : ENNReal.ofReal (4 * ((ε : ℝ) / 8)) = ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show 4 * ((ε : ℝ) / 8) = ((ε / 2 : ℝ≥0) : ℝ) by push_cast; ring, ENNReal.ofReal_coe_nnreal]
  rw [e]
  calc L (Metric.cthickening (δ / 2) F) + ((ε / 2 : ℝ≥0) : ℝ≥0∞)
      ≤ L F + (ε / 2 : ℝ≥0) + (ε / 2 : ℝ≥0) := add_le_add hρ.le le_rfl
    _ = L F + ε := by
        rw [add_assoc, ← ENNReal.coe_add, add_halves]

/-- **Theorem 3.6.1** (p. 487), the book's form, **for an arbitrary Donsker class**: for a
nonempty `P`-Donsker class of measurable functions and `N_n / c_n → ν` in outer probability on
`(𝒳^∞ × 𝒵, P^∞ ⊗ Q)` (`c_n → ∞` deterministic, `ν` a random variable with `P(ν > 0) = 1`), the
processes `𝔾_n` and `𝔾_{N_n}` converge weakly in `ℓ^∞(𝓕)` to the same tight Borel law `L`, the
limit in the definition of a Donsker class (a tight Brownian bridge). See
`IsDonsker.weakConv_empProcLInfOf_randomIndex` for the hypotheses dropped relative to the
book. -/
theorem IsDonsker.exists_weakConv_empProcLInfOf_randomIndex {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {N : ℕ → (ℕ → 𝒳) × 𝒵 → ℕ} {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {ν : (ℕ → 𝒳) × 𝒵 → ℝ} (hνm : Measurable ν)
    (hνpos : ∀ᵐ p ∂(canonLaw P).prod Q, 0 < ν p)
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((canonLaw P).prod Q)
      {p | ε < |(N n p : ℝ) / c n - ν p|}) atTop (𝓝 0)) :
    ∃ L : Measure (LInf 𝓕), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
        (fun n p => empProcLInfOf P hDon.1 (fun i : Fin n => p.1 i)) atTop L ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
        (fun n p => empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i)) atTop L := by
  have hD' := hDon
  obtain ⟨hB, L, hLp, hLt, hL⟩ := hD'
  exact ⟨L, hLp, hLt, hL.comp_fst_prod,
    hDon.weakConv_empProcLInfOf_randomIndex hFm Q hL hc hνm hνpos hN⟩

end RandomLimit

/-! ### Corollary 3.6.3 and the joint convergence for arbitrary Donsker classes -/

section Stable

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- **Corollary 3.6.3** (p. 489) **for an arbitrary Donsker class**: for a nonempty `P`-Donsker
class of measurable functions with `𝔾ₙ ⇝ L` on `(𝒳^∞, P^∞)`, the empirical process of the
first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)` converges stably and mixing to `L`:
`E* f(𝔾ₙ) Z → ∫ f dL · E Z` for every `f ∈ C_b(ℓ^∞(𝓕))` and every bounded measurable `Z` on the
product (`StableConv` with the product limit `L ⊗ (P^∞ ⊗ Q)`, §1.15, p. 114). Relative to
`stableConv_empProcLInf`: no `L₂` form, envelope or pointwise separability. -/
theorem IsDonsker.stableConv_empProcLInfOf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin n => canonSample i ω)) atTop L) :
    StableConv ((canonLaw P).prod Q) Prod.instMeasurableSpace
      (fun n p => empProcLInfOf P hDon.1 (fun i : Fin n => p.1 i)) atTop
      (L.prod ((canonLaw P).prod Q)) :=
  stableConv_prod_of_weakConv_cond_self fun _ hB hB0 =>
    hDon.weakConv_cond_empProcLInfOf hFm Q hL hB hB0

/-- **Joint convergence with an independent limit for an arbitrary Donsker class**
(Corollary 3.6.3, p. 489, with Example 1.15.7, p. 118; the analogue for `𝔾ₙ` of
Theorem 3.6.2, p. 488): under the hypotheses of `IsDonsker.stableConv_empProcLInfOf`, if
`νₙ → ν` in outer probability for a measurable `ν` with values in a separable pseudometric
space `E`, then `(𝔾ₙ, νₙ) ⇝ L ⊗ (P ∘ ν⁻¹)`: the limits are independent. The book's Theorem 3.6.2
concerns the sequential process `ℤₙ` on `[0, M] × 𝓕`; for arbitrary Donsker classes see
`IsDonsker.weakConv_seqEmpProcLInfOf_prodMk` and, for real `M`,
`IsDonsker.weakConv_seqEmpProcLInfRealOf_prodMk`. -/
theorem IsDonsker.weakConv_empProcLInfOf_prodMk {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {E : Type*} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : (ℕ → 𝒳) × 𝒵 → E} (hν : Measurable ν)
    {νn : ℕ → (ℕ → 𝒳) × 𝒵 → E} (hνn : TendstoOuterProb ((canonLaw P).prod Q) νn atTop ν) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
      (fun n p => (empProcLInfOf P hDon.1 (fun i : Fin n => p.1 i), νn n p)) atTop
      (L.prod (((canonLaw P).prod Q).map ν)) :=
  StableConv.weakConv_prodMk_of_mixing le_rfl (stableConv_prod_of_weakConv_cond le_rfl
    fun _ hB hB0 => hDon.weakConv_cond_empProcLInfOf hFm Q hL hB hB0) hν hνn

end Stable

/-! ### Theorem 3.6.2 on `[0, 1] × 𝓕` for arbitrary Donsker classes -/

section Sequential

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- **Rényi mixing of the sequential empirical process of an arbitrary Donsker class** (the core
of Theorem 3.6.2, pp. 488–489, on `[0, 1] × 𝓕`). Let `𝓕` be a nonempty `P`-Donsker class of
measurable functions (`IsDonsker`, p. 130) and let `ℤₙ ⇝ L` in `ℓ^∞([0, 1] × 𝓕)` on
`(𝒳^∞, P^∞)` (Theorem 2.12.1, `IsDonsker.exists_weakConv_seqEmpProcLInfOf`). For the
observations on the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`, `ℤₙ ⇝ L` under `P(· | B)` for every
measurable `B` with `P(B) > 0`. This is `weakConv_cond_seqEmpProcLInf` without the `L₂` form,
envelope and pointwise separability; the marginals are handled through finite subclasses, as
in `IsDonsker.weakConv_cond_empProcLInfOf`. -/
theorem IsDonsker.weakConv_cond_seqEmpProcLInfOf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))}
    [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => canonSample i ω)) atTop L)
    {B : Set ((ℕ → 𝒳) × 𝒵)} (hB : MeasurableSet B) (hB0 : ((canonLaw P).prod Q) B ≠ 0) :
    WeakConv (fun _ : ℕ => ProbabilityTheory.cond ((canonLaw P).prod Q) B)
      (fun n p => seqEmpProcLInfOf P hDon.1 n (fun i => p.1 i)) atTop L := by
  classical
  set μ := (canonLaw P).prod Q with hμdef
  set X : ℕ → (ℕ → 𝒳) × 𝒵 → 𝒳 := fun i p => p.1 i with hXdef
  have hX : ∀ i, Measurable (X i) := fun i => (measurable_pi_apply i).comp measurable_fst
  have hind : iIndepFun X μ := iIndepFun_fst_canonLaw_prod Q
  have hlaw : ∀ i, μ.map (X i) = P := fun i => map_fst_canonLaw_prod Q i
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hDon.memLp_two hf (hFm f hf)
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB0
  have hBr : μ.real B ≠ 0 := (ENNReal.toReal_pos hB0 (measure_ne_top _ _)).ne'
  set N : ∀ k, (Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) → Measure (EuclideanSpace ℝ (Fin k)) :=
    fun k c => multivariateGaussian 0
      (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2) with hNdef
  obtain ⟨L', hL'p, hL't, hL', hmarg'⟩ := hDon.exists_weakConv_seqEmpProcLInfOf hFm hDon.1
  have hLeq : L' = L := hL'.unique hL
  have hT : AsymptoticallyTight (fun _ : ℕ => ProbabilityTheory.cond μ B)
      (fun n p => seqEmpProcLInfOf P hDon.1 n (fun i => p.1 i)) atTop :=
    ((hL'.asymptoticallyTight_of_isTight hL't).comp_fst_prod (μ₂ := fun _ => Q)).cond hB hB0
  have hmarg : ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕),
      WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ B)
        (fun n p => coordVec c (seqEmpProcLInfOf P hDon.1 n (fun i => p.1 i))) atTop
        (N k c) := by
    intro k c
    set 𝓕c : Set (𝒳 → ℝ) := Set.range fun j => ((c j).2 : 𝒳 → ℝ) with h𝓕c
    set c' : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕c := fun j => ((c j).1, ⟨(c j).2, j, rfl⟩)
      with hc'def
    set G : 𝒳 → ℝ := fun z => ∑ j, |((c j).2 : 𝒳 → ℝ) z| with hGdef
    have hG : ∀ f ∈ 𝓕c, ∀ z, |f z| ≤ G z := by
      rintro _ ⟨j, rfl⟩ z
      exact Finset.single_le_sum (f := fun j => |((c j).2 : 𝒳 → ℝ) z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hGi : Integrable G P :=
      integrable_finsetSum _ fun j _ => ((hf2 _ (c j).2.2).integrable one_le_two).abs
    have hFmc : ∀ f ∈ 𝓕c, Measurable f := by
      rintro _ ⟨j, rfl⟩
      exact hFm _ (c j).2.2
    have hf2c : ∀ f ∈ 𝓕c, MemLp f 2 P := by
      rintro _ ⟨j, rfl⟩
      exact hf2 _ (c j).2.2
    have hcv : (fun n p => coordVec c (seqEmpProcLInfOf P hDon.1 n (fun i => p.1 i))) =
        fun n p => coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p)) := rfl
    rw [hcv]
    refine weakConv_of_lipschitz fun f hlip _ a ha => ?_
    obtain ⟨Kf, hKf⟩ := hlip
    have hlim := tendsto_setIntegral_coordVec_seqEmpProcLInf hX hind hlaw hFmc hf2c hGi hG c'
      f hKf hB
    have hfm : ∀ n, Measurable fun p =>
        f (coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p))) := fun n =>
      f.continuous.measurable.comp (measurable_toLp_mul_sum (X := X)
        (fun j => range ⌊(n : ℝ) * ((c' j).1 : ℝ)⌋₊) (fun j i _ => hX i)
        (fun j => ((c' j).2 : 𝒳 → ℝ)) (fun j => hFmc _ (c' j).2.2) (fun _ => (√(n : ℝ))⁻¹)
        (fun j => ∫ z, ((c' j).2 : 𝒳 → ℝ) z ∂P))
    have hfb : ∀ n, IsBoundedMap fun p =>
        f (coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p))) := fun n =>
      ⟨‖f‖, fun ω => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩
    have e : ∀ n, innerExp (ProbabilityTheory.cond μ B) (fun p =>
        f (coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p)))) =
        (μ.real B)⁻¹ * ∫ p in B, f (coordVec c'
          (seqEmpProcLInf P hGi hG n (fun i => X i p))) ∂μ := fun n => by
      rw [innerExp_eq_integral (hfb n) (hfm n), ProbabilityTheory.cond,
        integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
    have hlim' : Tendsto (fun n => innerExp (ProbabilityTheory.cond μ B) (fun p =>
        f (coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p))))) atTop
        (𝓝 (∫ v, f v ∂(N k c))) := by
      simp_rw [e]
      have := hlim.const_mul (μ.real B)⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ hBr, one_mul] at this
    exact hlim'.eventually (lt_mem_nhds ha)
  obtain ⟨LB, hLBp, hLBt, hW, hmargB⟩ := exists_weakConv_of_asymptoticallyTight N hT hmarg
  have hEq : LB = L' := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hLBt hL't fun k c => ?_
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable,
      integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable, hmargB k c g, hmarg' k c g]
  rw [← hLeq, ← hEq]
  exact hW

/-- **The sequential empirical process of an arbitrary Donsker class converges stably and
mixing** (Theorem 3.6.2 and the remark after it, p. 489, on `[0, 1] × 𝓕`): under the hypotheses
of `IsDonsker.weakConv_cond_seqEmpProcLInfOf`, `ℤₙ` converges stably to `L ⊗ (P^∞ ⊗ Q)`. -/
theorem IsDonsker.stableConv_seqEmpProcLInfOf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))}
    [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => canonSample i ω)) atTop L) :
    StableConv ((canonLaw P).prod Q) Prod.instMeasurableSpace
      (fun n p => seqEmpProcLInfOf P hDon.1 n (fun i => p.1 i)) atTop
      (L.prod ((canonLaw P).prod Q)) :=
  stableConv_prod_of_weakConv_cond_self fun _ hB hB0 =>
    hDon.weakConv_cond_seqEmpProcLInfOf hFm Q hL hB hB0

/-- **Theorem 3.6.2** (mixing Donsker theorem, p. 488) **for an arbitrary Donsker class**, on
`[0, 1] × 𝓕`: let `𝓕` be a nonempty `P`-Donsker class of measurable functions, so that `ℤₙ ⇝ L`
in `ℓ^∞([0, 1] × 𝓕)` with `L` the Kiefer–Müller law (Theorem 2.12.1,
`IsDonsker.exists_weakConv_seqEmpProcLInfOf`). On `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`, if `νₙ → ν` in outer
probability for a measurable `ν` with values in a separable pseudometric space `E`, then
`(ℤₙ, νₙ) ⇝ L ⊗ (P ∘ ν⁻¹)`: the limits `ℤ` and `ν` are independent.

Relative to the book: `E` need not be complete, `νₙ` need not be measurable, convergence is in
outer probability, and `ν`, `νₙ` may use the extra factor. The time interval is `[0, 1]`; for
`[0, M]` with real `M` see `IsDonsker.weakConv_seqEmpProcLInfRealOf_prodMk`. Relative to
`weakConv_seqEmpProcLInf_prodMk`: no `L₂` form, envelope or pointwise separability. -/
theorem IsDonsker.weakConv_seqEmpProcLInfOf_prodMk {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))}
    [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => canonSample i ω)) atTop L)
    {E : Type*} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : (ℕ → 𝒳) × 𝒵 → E} (hν : Measurable ν)
    {νn : ℕ → (ℕ → 𝒳) × 𝒵 → E} (hνn : TendstoOuterProb ((canonLaw P).prod Q) νn atTop ν) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
      (fun n p => (seqEmpProcLInfOf P hDon.1 n (fun i => p.1 i), νn n p)) atTop
      (L.prod (((canonLaw P).prod Q).map ν)) :=
  StableConv.weakConv_prodMk_of_mixing le_rfl (stableConv_prod_of_weakConv_cond le_rfl
    fun _ hB hB0 => hDon.weakConv_cond_seqEmpProcLInfOf hFm Q hL hB hB0) hν hνn

end Sequential

/-! ### Theorem 3.6.2 on `[0, M] × 𝓕` for arbitrary Donsker classes -/

section TimeRescaling

variable {𝓕 : Set (𝒳 → ℝ)}

omit [IsProbabilityMeasure P] in
/-- The bound on the paths of `seqEmpProcLInfMOf` for `s ≤ M`. -/
theorem abs_seqEmpProc_le_of_le_nat {𝓕 : Set (𝒳 → ℝ)} (hB : IsPointwiseCenteredBounded P 𝓕)
    (M n : ℕ) (x : ℕ → 𝒳) {s : ℝ} (hs : s ≤ M) (f : 𝓕) :
    |seqEmpProc P n x s f| ≤ (√(n : ℝ))⁻¹ * ∑ i ∈ range (M * n), max (hB (x i)).choose 0 := by
  rw [seqEmpProc, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  calc |centeredPartialSum P f x ⌊(n : ℝ) * s⌋₊|
      ≤ ∑ i ∈ range ⌊(n : ℝ) * s⌋₊, |(f : 𝒳 → ℝ) (x i) - ∫ z, (f : 𝒳 → ℝ) z ∂P| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range ⌊(n : ℝ) * s⌋₊, max (hB (x i)).choose 0 :=
        Finset.sum_le_sum fun i _ =>
          ((hB (x i)).choose_spec (Set.mem_range_self f)).trans (le_max_left _ _)
    _ ≤ ∑ i ∈ range (M * n), max (hB (x i)).choose 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (natFloor_mul_le_mul hs)) fun i _ _ => le_max_right _ _

/-- **The sequential empirical process on `[0, M] × 𝓕`** (p. 488, proof of Theorem 3.6.1), for
natural `M` and any class with `sup_f |f(x) − Pf| < ∞` for every `x` (p. 130):
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(xᵢ) − Pf)`, `0 ≤ s ≤ M`. No envelope is needed, unlike
`seqEmpProcLInfM`. -/
noncomputable def seqEmpProcLInfMOf (P : Measure 𝒳) (hB : IsPointwiseCenteredBounded P 𝓕)
    (M n : ℕ) (x : ℕ → 𝒳) : LInf (Set.Icc (0 : ℝ) M × 𝓕) :=
  ⟨fun p => seqEmpProc P n x p.1 p.2, memℓp_infty_iff.2
    ⟨(√(n : ℝ))⁻¹ * ∑ i ∈ range (M * n), max (hB (x i)).choose 0, by
      rintro _ ⟨p, rfl⟩
      exact abs_seqEmpProc_le_of_le_nat hB M n x p.1.2.2 p.2⟩⟩

omit [IsProbabilityMeasure P] in
/-- `R_M(ℤ_{Mn})` on `[0, 1]` is `ℤₙ` on `[0, M]`, where `R_M z(s, f) = √M z(s/M, f)`. -/
theorem rescaleTimeLInf_seqEmpProcLInfOf (hB : IsPointwiseCenteredBounded P 𝓕) {M : ℕ}
    (hM : 0 < M) (n : ℕ) (x : ℕ → 𝒳) :
    rescaleTimeLInf M (seqEmpProcLInfOf P hB (M * n) x) = seqEmpProcLInfMOf P hB M n x := by
  ext p
  show √(M : ℝ) * seqEmpProc P (M * n) x (p.1 / M) p.2 = seqEmpProc P n x p.1 p.2
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((M * n : ℕ) : ℝ) * ((p.1 : ℝ) / M) = n * p.1 := by
    push_cast
    field_simp
  have h2 : √(M : ℝ) * (√((M * n : ℕ) : ℝ))⁻¹ = (√(n : ℝ))⁻¹ := by
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.2 hM').ne', one_mul]
  simp only [seqEmpProc]
  rw [h1, ← mul_assoc, h2]

omit [IsProbabilityMeasure P] in
/-- For `M = 0` the process on `[0, 0] × 𝓕` is `0`, as is `R_0 z` for every `z`. -/
theorem seqEmpProcLInfMOf_zero (hB : IsPointwiseCenteredBounded P 𝓕) (n : ℕ) (x : ℕ → 𝒳)
    (z : LInf (Set.Icc (0 : ℝ) 1 × 𝓕)) : seqEmpProcLInfMOf P hB 0 n x = rescaleTimeLInf 0 z := by
  ext p
  show seqEmpProc P n x p.1 p.2 = √((0 : ℕ) : ℝ) * _
  have hp : (p.1 : ℝ) = 0 := le_antisymm (by exact_mod_cast p.1.2.2) p.1.2.1
  simp [seqEmpProc, hp, centeredPartialSum]

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- **The sequential empirical process on `[0, M] × 𝓕` of an arbitrary Donsker class converges
stably and mixing** (Theorem 3.6.2, p. 488, natural `M`): under the hypotheses of
`IsDonsker.stableConv_seqEmpProcLInfOf`, `ℤₙ` on `[0, M] × 𝓕` converges stably to
`(L ∘ R_M⁻¹) ⊗ (P^∞ ⊗ Q)`. Proof as for `stableConv_seqEmpProcLInfM`: along `Mn`, apply
`R_M` to `ℤ_{Mn}` on `[0, 1]`. -/
theorem IsDonsker.stableConv_seqEmpProcLInfMOf [Nonempty 𝓕] (hDon : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵) [IsProbabilityMeasure Q]
    {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => canonSample i ω)) atTop L) (M : ℕ) :
    StableConv ((canonLaw P).prod Q) Prod.instMeasurableSpace
      (fun n p => seqEmpProcLInfMOf P hDon.1 M n (fun i => p.1 i)) atTop
      ((L.map (rescaleTimeLInf M)).prod ((canonLaw P).prod Q)) := by
  have hS := hDon.stableConv_seqEmpProcLInfOf hFm Q hL
  have hRc := continuous_rescaleTimeLInf (𝓕 := 𝓕) M
  obtain ⟨φ, htend, hid⟩ : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ n x,
      rescaleTimeLInf M (seqEmpProcLInfOf P hDon.1 (φ n) x) =
        seqEmpProcLInfMOf P hDon.1 M n x := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact ⟨id, tendsto_id, fun n x => (seqEmpProcLInfMOf_zero hDon.1 n x _).symm⟩
    · exact ⟨(M * ·), tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hM) tendsto_id,
        rescaleTimeLInf_seqEmpProcLInfOf hDon.1 hM⟩
  intro f Z hZ hZb
  have h := (hS (f.compContinuous ⟨_, hRc⟩) Z hZ hZb).comp htend
  convert h using 1
  · funext n
    simp only [Function.comp_apply, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk, hid]
  · have e : (fun p : LInf (Set.Icc (0 : ℝ) 1 × 𝓕) × ((ℕ → 𝒳) × 𝒵) =>
        (f.compContinuous ⟨_, hRc⟩) p.1 * Z p.2) =
        fun p => f (rescaleTimeLInf M p.1) * Z p.2 := rfl
    rw [e, integral_prod_mul (fun z => f z) Z,
      integral_prod_mul (fun z => f (rescaleTimeLInf M z)) Z,
      integral_map hRc.measurable.aemeasurable f.continuous.aestronglyMeasurable]

/-- **Theorem 3.6.2** (mixing Donsker theorem, p. 488) **for an arbitrary Donsker class**, on
`[0, M] × 𝓕` for natural `M ≥ 1`, in the book's form: let `𝓕` be a nonempty `P`-Donsker class
of measurable functions and let the observations be the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`.
There is a Kiefer–Müller law `K` on `ℓ^∞([0, M] × 𝓕)` (`IsKieferMullerLaw`: tight, centered
Gaussian marginals with covariance `(s ∧ t)(Pfg − PfPg)`, unique by Lemma 1.5.3) such that,
whenever `νₙ → ν` in outer probability for a measurable `ν` with values in a separable
pseudometric space `E`, `(ℤₙ, νₙ) ⇝ K ⊗ (P ∘ ν⁻¹)`: `ℤ` and `ν` are independent.

Relative to the book: `M` is a natural number here (the book leaves `M` unquantified, read as
every `M > 0`; for real `M` see
`IsDonsker.weakConv_seqEmpProcLInfRealOf_prodMk`); `E` need not be complete; `νₙ` need not be
measurable; convergence is in outer probability. Relative to
`weakConv_seqEmpProcLInfM_prodMk`: no `L₂` form, envelope or pointwise separability. -/
theorem IsDonsker.exists_isKieferMullerLaw_weakConv_seqEmpProcLInfMOf_prodMk [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {M : ℕ} (hM : 0 < M) :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕)), IsKieferMullerLaw P M K ∧
      ∀ {E : Type*} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E]
        [MeasurableSpace E] [OpensMeasurableSpace E] {ν : (ℕ → 𝒳) × 𝒵 → E},
        Measurable ν → ∀ {νn : ℕ → (ℕ → 𝒳) × 𝒵 → E},
        TendstoOuterProb ((canonLaw P).prod Q) νn atTop ν →
        WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
          (fun n p => (seqEmpProcLInfMOf P hDon.1 M n (fun i => p.1 i), νn n p)) atTop
          (K.prod (((canonLaw P).prod Q).map ν)) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hDon.memLp_two hf (hFm f hf)
  obtain ⟨L, hLp, hLt, hL, hmarg⟩ := hDon.exists_weakConv_seqEmpProcLInfOf hFm hDon.1
  have hKM : IsKieferMullerLaw P 1 L := by
    refine ⟨hLp, hLt, fun k c => ?_⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    exact hmarg k c g
  refine ⟨L.map (rescaleTimeLInf M), hKM.map_rescaleTimeLInf hf2 hM, ?_⟩
  intro E _ _ _ _ ν hν νn hνn
  refine StableConv.weakConv_prodMk_of_mixing le_rfl ?_ hν hνn
  rw [trim_eq_self]
  exact hDon.stableConv_seqEmpProcLInfMOf hFm Q hL M

end TimeRescaling

/-! ### Non-vacuity: a Donsker class that is not pointwise separable -/

section Examples

/-- A deterministic bound `|Yₙ| ≤ bₙ → 0`, eventually in `n`, gives `Yₙ → 0` in outer
probability. -/
theorem tendsto_measure_lt_abs_of_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hY : ∀ᶠ n in atTop, ∀ ω, |Y n ω| ≤ b n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < |Y n ω|}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hY, hb.eventually (gt_mem_nhds hε)] with n hn hbn
  rw [eq_comm, measure_eq_zero_iff_ae_notMem]
  exact Eventually.of_forall fun ω hω => absurd (lt_of_lt_of_le hω ((hn ω).trans hbn.le))
    (lt_irrefl _)

/-- The half-value steps are measurable. -/
theorem measurable_halfStepClass : ∀ f ∈ halfStepClass, Measurable f := by
  rintro _ ⟨μ, rfl⟩
  exact measurable_halfStep μ

/-- `halfStepClass` is nonempty. -/
instance instNonemptyHalfStepClass : Nonempty halfStepClass := ⟨⟨halfStep 0, 0, rfl⟩⟩

/-- **Non-vacuity of Theorem 3.6.1 beyond pointwise separability.** The half-value steps
`x ↦ (1 + sign(x − μ))/2` (`halfStepClass`) form a Donsker class under every law `P` on `ℝ`
(`isDonsker_halfStepClass`), which is not pointwise separable when `P` has no atoms
(`not_isPointwiseSeparable_halfStepClass`), so the earlier `weakConv_empProcLInf_randomIndex`
does not apply. Take the extra factor `(ℝ, N(0, 1))` with coordinate `Z`, the random limit
`ν = 1 + Z²`, independent of the data and not degenerate, and `N_n = ⌊n ν⌋`. Then `𝔾_n` and
`𝔾_{N_n}` converge weakly in `ℓ^∞(halfStepClass)` to the same tight law. -/
theorem exists_weakConv_empProcLInfOf_randomIndex_halfStepClass (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ L : Measure (LInf halfStepClass), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf halfStepClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (gaussianReal 0 1))
        (fun n p => empProcLInfOf P (isDonsker_halfStepClass P).1
          (fun i : Fin n => p.1 i)) atTop L ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (gaussianReal 0 1))
        (fun n p => empProcLInfOf P (isDonsker_halfStepClass P).1
          (fun i : Fin ⌊(n : ℝ) * (1 + p.2 ^ 2)⌋₊ => p.1 i)) atTop L := by
  refine (isDonsker_halfStepClass P).exists_weakConv_empProcLInfOf_randomIndex
    measurable_halfStepClass (gaussianReal 0 1) (c := fun n => (n : ℝ))
    tendsto_natCast_atTop_atTop (ν := fun p => 1 + p.2 ^ 2)
    (measurable_const.add (measurable_snd.pow_const 2))
    (Eventually.of_forall fun p => by positivity) fun ε hε => ?_
  refine tendsto_measure_lt_abs_of_eventually_le (b := fun n => 1 / (n : ℝ))
    tendsto_one_div_atTop_nhds_zero_nat ?_ hε
  filter_upwards [eventually_gt_atTop 0] with n hn p
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set v : ℝ := 1 + p.2 ^ 2
  have hv : 0 ≤ (n : ℝ) * v := by positivity
  have h1 : (⌊(n : ℝ) * v⌋₊ : ℝ) ≤ n * v := Nat.floor_le hv
  have h2 : (n : ℝ) * v < ⌊(n : ℝ) * v⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [show (⌊(n : ℝ) * v⌋₊ : ℝ) / n - v = ((⌊(n : ℝ) * v⌋₊ : ℝ) - n * v) / n by field_simp,
    abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn', abs_le]
  constructor <;> linarith

/-- **Non-vacuity of Theorem 3.6.4 beyond pointwise separability**: for the half-value steps
under any law `P` on `ℝ` and the data-dependent sample sizes `N_n = n + 1{X₀ > 0}`,
`𝔾_{N_n} − 𝔾_n → 0` in outer probability in `ℓ^∞(halfStepClass)` (with a trivial extra
factor). -/
theorem tendstoOuterProb_empProcLInfOf_sub_halfStepClass (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    TendstoOuterProb ((canonLaw P).prod (Measure.dirac ()))
      (fun n p => empProcLInfOf P (isDonsker_halfStepClass P).1
          (fun i : Fin (n + if 0 < p.1 0 then 1 else 0) => p.1 i) -
        empProcLInfOf P (isDonsker_halfStepClass P).1 (fun i : Fin n => p.1 i))
      atTop (fun _ => 0) := by
  refine (isDonsker_halfStepClass P).tendstoOuterProb_empProcLInfOf_sub
    measurable_halfStepClass (Measure.dirac ()) fun ε hε => ?_
  refine tendsto_measure_lt_abs_of_eventually_le (b := fun n => 1 / (n : ℝ))
    tendsto_one_div_atTop_nhds_zero_nat ?_ hε
  filter_upwards [eventually_gt_atTop 0] with n hn p
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h : 0 < p.1 0
  · simp only [h, ↓reduceIte]
    push_cast
    rw [show ((n : ℝ) + 1) / n - 1 = 1 / n by field_simp; ring, abs_of_pos (by positivity)]
  · simp only [h, ↓reduceIte]
    push_cast
    rw [add_zero, div_self hn'.ne', sub_self, abs_zero]
    positivity

/-- **Non-vacuity of Theorem 3.6.2 beyond pointwise separability**: for the half-value steps
under any law `P` on `ℝ` (a Donsker class that is not pointwise separable when `P` has no
atoms), with the extra factor `(ℝ, N(0, 1))` and `νₙ = ν = Z` its coordinate, the pair
`(ℤₙ, Z)` converges weakly in `ℓ^∞([0, 1] × halfStepClass) × ℝ` to `L ⊗ N(0, 1)`, with `L` the
tight limit of `ℤₙ`. -/
theorem exists_weakConv_seqEmpProcLInfOf_prodMk_halfStepClass (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ L : Measure (LInf (Set.Icc (0 : ℝ) 1 × halfStepClass)), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × halfStepClass)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (gaussianReal 0 1))
        (fun n p => (seqEmpProcLInfOf P (isDonsker_halfStepClass P).1 n (fun i => p.1 i), p.2))
        atTop (L.prod (gaussianReal 0 1)) := by
  obtain ⟨L, hLp, hLt, hL, -⟩ := (isDonsker_halfStepClass P).exists_weakConv_seqEmpProcLInfOf
    measurable_halfStepClass (isDonsker_halfStepClass P).1
  refine ⟨L, hLp, hLt, ?_⟩
  have h := (isDonsker_halfStepClass P).weakConv_seqEmpProcLInfOf_prodMk
    measurable_halfStepClass (gaussianReal 0 1) hL measurable_snd (νn := fun _ p => p.2)
    (fun ε hε => by simp [not_lt.2 hε.le])
  rwa [Measure.map_snd_prod, measure_univ, one_smul] at h

/-- **Non-vacuity of the joint convergence `(𝔾ₙ, νₙ) ⇝ L ⊗ (P ∘ ν⁻¹)` beyond pointwise
separability** (`IsDonsker.weakConv_empProcLInfOf_prodMk`, hence also of
`IsDonsker.stableConv_empProcLInfOf` and `IsDonsker.weakConv_cond_empProcLInfOf`): the
half-value steps under any law `P` on `ℝ`, the extra factor `(ℝ, N(0, 1))` and `νₙ = ν = Z`. -/
theorem exists_weakConv_empProcLInfOf_prodMk_halfStepClass (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ L : Measure (LInf halfStepClass), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf halfStepClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (gaussianReal 0 1))
        (fun n p => (empProcLInfOf P (isDonsker_halfStepClass P).1 (fun i : Fin n => p.1 i),
          p.2)) atTop (L.prod (gaussianReal 0 1)) := by
  have hD' := isDonsker_halfStepClass P
  obtain ⟨hB, L, hLp, hLt, hL⟩ := hD'
  refine ⟨L, hLp, hLt, ?_⟩
  have h := (isDonsker_halfStepClass P).weakConv_empProcLInfOf_prodMk
    measurable_halfStepClass (gaussianReal 0 1) hL measurable_snd (νn := fun _ p => p.2)
    (fun ε hε => by simp [not_lt.2 hε.le])
  rwa [Measure.map_snd_prod, measure_univ, one_smul] at h

/-- **Non-vacuity of Theorem 3.6.2 on `[0, M] × 𝓕` beyond pointwise separability**, with
`M = 2`: the half-value steps under any law `P` on `ℝ`, the extra factor `(ℝ, N(0, 1))` and
`νₙ = ν = Z`. The Kiefer–Müller law is not degenerate (`kieferMullerCov_halfStep_pos`). -/
theorem exists_isKieferMullerLaw_weakConv_seqEmpProcLInfMOf_halfStepClass (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) ((2 : ℕ) : ℝ) × halfStepClass)),
      IsKieferMullerLaw P ((2 : ℕ) : ℝ) K ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (gaussianReal 0 1))
        (fun n p => (seqEmpProcLInfMOf P (isDonsker_halfStepClass P).1 2 n (fun i => p.1 i),
          p.2)) atTop (K.prod (gaussianReal 0 1)) := by
  obtain ⟨K, hK, h⟩ :=
    (isDonsker_halfStepClass P).exists_isKieferMullerLaw_weakConv_seqEmpProcLInfMOf_prodMk
      measurable_halfStepClass (gaussianReal 0 1) (M := 2) two_pos
  refine ⟨K, hK, ?_⟩
  have h' := h measurable_snd (νn := fun _ p => p.2) (fun ε hε => by simp [not_lt.2 hε.le])
  rwa [Measure.map_snd_prod, measure_univ, one_smul] at h'

end Examples

end EmpiricalProcess
