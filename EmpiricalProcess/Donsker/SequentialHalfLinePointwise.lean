/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SequentialContinuousVersion
import EmpiricalProcess.Donsker.SequentialHalfLineDonsker

/-!
# Problems 2.12.5 and 2.12.6 for pointwise measurable Donsker classes

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12,
Problems and Complements 2.12.5 and 2.12.6 (p. 322). Problem 2.12.5: the processes
`(t, f) ↦ ℤₙ(t, f)/(t ∨ 1)` converge weakly in `ℓ^∞(ℝ⁺ × 𝓕)`; Problem 2.12.6:
`sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges weakly to `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕` for the
Kiefer–Müller process `ℤ`. The book assumes only that `𝓕` is Donsker.

The forms in `EmpiricalProcess.Donsker.SequentialHalfLineDonsker` assume that `𝓕` is pointwise
measurable, Donsker in the library's `L₂` form (`IsDonskerL2`) and has an integrable envelope.
Here the last two are dropped: the class is any nonempty pointwise measurable (Example 2.3.4,
p. 174) `P`-Donsker class (`IsDonsker`, p. 130).

## Main results

* `IsDonsker.exists_weakConv_seqEmpProcDivLInf_of_pointwise`: **Problem 2.12.5**, with the limit
  tight and with centered Gaussian marginals of covariance
  `(s ∧ t)(Pfg − PfPg)/((s ∨ 1)(t ∨ 1))`.
* `IsDonsker.weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_pointwise`:
  **Problem 2.12.6**: `ℤₙ` converges to the Kiefer–Müller law `μ` on `[0, 1] × 𝓕`
  (Theorem 2.12.1), and `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges weakly to the law of
  `‖z‖ = sup_{0 ≤ t ≤ 1} ‖z(t, ·)‖_𝓕` under `μ`, which is also that of
  `sup_{0 < t ≤ 1} ‖z(t, ·)‖_𝓕`.
* Non-vacuity: `exists_weakConv_seqEmpProcDivLInf_ratHalfLineAddConst` and
  `weakConv_iSup_sqrt_mul_canonEmpiricalSup_ratHalfLineAddConst`, for the rational half-line
  indicators plus all constants under any law on `ℝ`: a pointwise measurable Donsker class with
  no finite envelope at all, so the earlier forms do not apply. The limit is not degenerate:
  `kieferMullerCov_halfLineIndicator_pos` (under `N(0, 1)` the marginal at `(1, 1{x ≥ 0})` has
  positive variance).
* Supporting: `pullbackLInf` (precomposition `ℓ^∞(T) → ℓ^∞(S)`, `1`-Lipschitz, isometric for a
  surjection, `norm_pullbackLInf`), `centeredIndex`, `seqEmpProcDivLInf_eq_pullbackLInf`,
  `iSup_sqrt_mul_canonEmpiricalSup_centeredClass`, `kieferMullerCov_centeredFun`.

## Proof

The processes, the statistic and the Kiefer–Müller covariance depend on `f` only through
`f − Pf`. The centered class `{f − Pf : f ∈ 𝓕}` of a pointwise measurable Donsker class is
pointwise measurable (`IsDonsker.isPointwiseMeasurable_centeredClass`), satisfies `IsDonskerL2`
(`IsDonsker.isDonskerL2_centeredClass`) and has the integrable envelope `‖f − Pf‖_𝓕`
(Corollary 2.3.13, `IsDonsker.tendsto_sq_mul_measure_lt_centeredSup`), so the forms of
`EmpiricalProcess.Donsker.SequentialHalfLineDonsker` apply to it. The process for `𝓕` is the
image of the process for the centered class under precomposition with `f ↦ f − Pf`, a continuous
map; the limit of Problem 2.12.6 is identified with the Kiefer–Müller law of `𝓕` by uniqueness
(Lemma 1.5.3, `IsKieferMullerLaw.unique`).

## Deviations from the book

* `𝓕` is pointwise measurable. The book assumes only that `𝓕` is Donsker and works with outer
  probabilities; its hint uses the reverse martingale property of `‖ℙₙ − P‖*_𝓕`
  (Lemma 2.4.6), which in the library is available only for pointwise measurable classes, and the
  tail bound uses `sup_k E‖𝔾_k‖_𝓕 < ∞` (Lemma 2.3.11 in the library's form). For a general
  Donsker class both would be needed for outer expectations (with the measurable cover of
  `‖f − Pf‖_𝓕`, whose tail is `o(t⁻²)`); this is not formalized.
* As in the earlier forms, the process of Problem 2.12.5 is `0` on the null set of samples with
  an unbounded path, and the time index is `[0, ∞)`.
* The observations are the coordinates of `(𝒳^∞, P^∞)`. The forms for i.i.d. observations on
  an arbitrary probability space are in `EmpiricalProcess.Statistics.SequentialGeneralSpace`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

section Pullback

variable {S T : Type*}

/-- Precomposition `z ↦ z ∘ e` from `ℓ^∞(T)` to `ℓ^∞(S)`. -/
noncomputable def pullbackLInf (e : S → T) (z : LInf T) : LInf S :=
  ⟨fun s => z (e s), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨s, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

@[simp]
theorem pullbackLInf_apply (e : S → T) (z : LInf T) (s : S) : pullbackLInf e z s = z (e s) := rfl

/-- Precomposition is `1`-Lipschitz. -/
theorem lipschitzWith_pullbackLInf (e : S → T) : LipschitzWith 1 (pullbackLInf e) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun s => ?_
  have := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) (e s)
  simpa using this

theorem continuous_pullbackLInf (e : S → T) : Continuous (pullbackLInf e) :=
  (lipschitzWith_pullbackLInf e).continuous

/-- Precomposition with a surjection preserves the supremum norm. -/
theorem norm_pullbackLInf {e : S → T} (he : Function.Surjective e) (z : LInf T) :
    ‖pullbackLInf e z‖ = ‖z‖ := by
  refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg _) fun s =>
    lp.norm_apply_le_norm ENNReal.top_ne_zero z _) ?_
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
  obtain ⟨s, rfl⟩ := he t
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (pullbackLInf e z) s

end Pullback

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

section Centred

variable [IsProbabilityMeasure P]

/-- `f ↦ f − Pf` as a map from `𝓕` onto its centered class. -/
noncomputable def centeredIndex (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) (f : 𝓕) :
    centeredClass P 𝓕 :=
  ⟨centeredFun P f, mem_image_of_mem _ f.2⟩

theorem centeredIndex_surjective (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) :
    Function.Surjective (centeredIndex P 𝓕) := by
  rintro ⟨_, f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

/-- Partial sums `∑_{i<k} (f(xᵢ) − Pf)` are unchanged by centring `f`. -/
theorem centeredPartialSum_centeredFun {f : 𝒳 → ℝ} (hf : Integrable f P) (x : ℕ → 𝒳) (k : ℕ) :
    centeredPartialSum P (centeredFun P f) x k = centeredPartialSum P f x k := by
  simp only [centeredPartialSum]
  rw [integral_centeredFun hf]
  simp only [centeredFun, sub_zero]

/-- The sequential empirical process is unchanged by centring `f`. -/
theorem seqEmpProc_centeredFun {f : 𝒳 → ℝ} (hf : Integrable f P) (n : ℕ) (x : ℕ → 𝒳) (s : ℝ) :
    seqEmpProc P n x s (centeredFun P f) = seqEmpProc P n x s f := by
  simp only [seqEmpProc, centeredPartialSum_centeredFun hf]

/-- The Kiefer–Müller covariance is unchanged by centring. -/
theorem kieferMullerCov_centeredFun {f g : 𝒳 → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (s t : ℝ) : kieferMullerCov P s t (centeredFun P f) (centeredFun P g) =
      kieferMullerCov P s t f g := by
  rw [kieferMullerCov, kieferMullerCov, integral_centeredFun hf, integral_centeredFun hg]
  simp only [centeredFun, sub_zero]

/-- `ℙ_m f − Pf` is unchanged by centring `f`, for `m ≥ 1`. -/
theorem empDev_centeredFun {f : 𝒳 → ℝ} (hf : Integrable f P) {m : ℕ} (hm : 0 < m)
    (ω : ℕ → 𝒳) :
    empDev P canonSample m (centeredFun P f) ω = empDev P canonSample m f ω := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [empDev, empDev, integral_centeredFun hf]
  simp only [centeredFun, sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp

/-- `‖ℙ_m − P‖` over the centered class equals `‖ℙ_m − P‖_𝓕`, for `m ≥ 1`. -/
theorem canonEmpiricalSup_centeredClass {𝓕 : Set (𝒳 → ℝ)} (hf : ∀ f ∈ 𝓕, Integrable f P)
    {m : ℕ} (hm : 0 < m) (ω : ℕ → 𝒳) :
    canonEmpiricalSup P (centeredClass P 𝓕) m ω = canonEmpiricalSup P 𝓕 m ω := by
  rw [canonEmpiricalSup, canonEmpiricalSup, centeredClass, iSup_image]
  refine iSup_congr fun f => iSup_congr fun hf' => ?_
  rw [empDev_centeredFun (hf f hf') hm]

/-- The statistic `sup_{m ≥ n} √n ‖ℙ_m − P‖` of Problem 2.12.6 is the same for `𝓕` and for its
centered class. -/
theorem iSup_sqrt_mul_canonEmpiricalSup_centeredClass {𝓕 : Set (𝒳 → ℝ)}
    (hf : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) (ω : ℕ → 𝒳) :
    (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) *
      canonEmpiricalSup P (centeredClass P 𝓕) m ω) =
      ⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m ω := by
  refine iSup_congr fun m => iSup_congr fun hnm => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.le_zero.1 hnm]
    simp
  · rw [canonEmpiricalSup_centeredClass hf hm]

/-- The process `ℤₙ(t, f)/(t ∨ 1)` of `𝓕` is the image of that of the centered class under
precomposition with `(t, f) ↦ (t, f − Pf)`, on every sample (the paths are bounded together). -/
theorem seqEmpProcDivLInf_eq_pullbackLInf {𝓕 : Set (𝒳 → ℝ)} (hf : ∀ f ∈ 𝓕, Integrable f P)
    (n : ℕ) (x : ℕ → 𝒳) :
    seqEmpProcDivLInf P 𝓕 n x = pullbackLInf (Prod.map id (centeredIndex P 𝓕))
      (seqEmpProcDivLInf P (centeredClass P 𝓕) n x) := by
  classical
  have hpath : (fun p : Set.Ici (0 : ℝ) × 𝓕 => seqEmpProcDiv P n x p.1 p.2) =
      (fun p : Set.Ici (0 : ℝ) × centeredClass P 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∘
        Prod.map id (centeredIndex P 𝓕) := by
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, centeredIndex,
      seqEmpProcDiv, seqEmpProc_centeredFun (hf _ p.2.2)]
  have hsurj : Function.Surjective (Prod.map (id : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
      (centeredIndex P 𝓕)) :=
    Function.surjective_id.prodMap (centeredIndex_surjective P 𝓕)
  have hr : range (fun p : Set.Ici (0 : ℝ) × 𝓕 =>
      ‖((fun p : Set.Ici (0 : ℝ) × centeredClass P 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∘
        Prod.map id (centeredIndex P 𝓕)) p‖) =
      range (fun q : Set.Ici (0 : ℝ) × centeredClass P 𝓕 => ‖seqEmpProcDiv P n x q.1 q.2‖) := by
    ext y
    simp only [mem_range, Function.comp_apply]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨p, rfl⟩ := hsurj q
      exact ⟨p, rfl⟩
  have hiff : Memℓp (fun p : Set.Ici (0 : ℝ) × 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∞ ↔
      Memℓp (fun p : Set.Ici (0 : ℝ) × centeredClass P 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∞ := by
    rw [hpath, memℓp_infty_iff, memℓp_infty_iff, hr]
  by_cases hC : Memℓp (fun p : Set.Ici (0 : ℝ) × centeredClass P 𝓕 =>
      seqEmpProcDiv P n x p.1 p.2) ∞
  · ext p
    rw [seqEmpProcDivLInf_apply_of_memℓp _ _ _ _ (hiff.2 hC), pullbackLInf_apply,
      seqEmpProcDivLInf_apply_of_memℓp _ _ _ _ hC]
    exact congrFun hpath p
  · have hF := mt hiff.1 hC
    ext p
    simp [seqEmpProcDivLInf, hC, hF]

/-- **Problem 2.12.5** (p. 322) for a nonempty pointwise measurable `P`-Donsker class: the
processes `ℤₙ(t, f)/(t ∨ 1)` converge weakly in `ℓ^∞([0, ∞) × 𝓕)` to a tight Borel law with
centered Gaussian marginals of covariance `(s ∧ t)(Pfg − PfPg)/((s ∨ 1)(t ∨ 1))`. Compared with
`exists_weakConv_seqEmpProcDivLInf_of_integrable`, no `L₂` form and no envelope are assumed; the
book assumes no measurability either. -/
theorem IsDonsker.exists_weakConv_seqEmpProcDivLInf_of_pointwise {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) :
    ∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x => seqEmpProcDivLInf P 𝓕 n x) atTop ν ∧
      ∀ k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2 /
            (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1))) := by
  have hFm := hpm.1
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  have hfi : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (hf2 f hf).integrable one_le_two
  have hCD : IsDonskerL2 P (centeredClass P 𝓕) := hD.isDonskerL2_centeredClass hFm hf2
  have hCpm := hD.isPointwiseMeasurable_centeredClass hpm
  obtain ⟨hWm, hWi, -⟩ := hD.tendsto_sq_mul_measure_lt_centeredSup hpm
  have hGi : Integrable (fun z => (centeredSup P 𝓕 z).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hWm.aemeasurable hWi
  have : Nonempty (centeredClass P 𝓕) := ⟨centeredIndex P 𝓕 (Classical.arbitrary _)⟩
  obtain ⟨ν, hν, hνt, hw, hm⟩ :=
    exists_weakConv_seqEmpProcDivLInf_of_integrable hCD hCpm hGi hD.abs_centeredFun_le_centeredSup
  set e : Set.Ici (0 : ℝ) × 𝓕 → Set.Ici (0 : ℝ) × centeredClass P 𝓕 :=
    Prod.map id (centeredIndex P 𝓕) with hedef
  have hc := continuous_pullbackLInf e
  refine ⟨ν.map (pullbackLInf e), (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 hν,
    tight_map_of_continuous hνt hc, ?_, fun k c b => ?_⟩
  · have heq : (fun n x => seqEmpProcDivLInf P 𝓕 n x) =
        fun n x => pullbackLInf e (seqEmpProcDivLInf P (centeredClass P 𝓕) n x) := by
      funext n x
      exact seqEmpProcDivLInf_eq_pullbackLInf hfi n x
    rw [heq]
    exact hw.map hc
  · rw [integral_map (f := fun z => b (coordVec c z)) hc.measurable.aemeasurable
      (b.continuous.comp (continuous_coordVec c)).aestronglyMeasurable]
    have hcomp : ∀ z, coordVec c (pullbackLInf e z) = coordVec (e ∘ c) z := fun z => by
      ext j
      rfl
    simp_rw [hcomp]
    rw [hm k (e ∘ c) b]
    congr 3
    ext j l
    simp only [Function.comp_apply, hedef, Prod.map_fst, Prod.map_snd, id,
      centeredIndex]
    rw [kieferMullerCov_centeredFun (hfi _ (c j).2.2) (hfi _ (c l).2.2)]

/-- **Problem 2.12.6** (p. 322) for a nonempty pointwise measurable `P`-Donsker class: the
sequential empirical process converges weakly to the Kiefer–Müller law `μ` on `[0, 1] × 𝓕`
(Theorem 2.12.1), and `(⨆_{m ≥ n} √n ‖ℙ_m − P‖_𝓕).toReal` converges weakly to the law of
`‖z‖ = sup_{0 ≤ t ≤ 1} ‖z(t, ·)‖_𝓕` under `μ`, which is also the law of
`sup_{0 < t ≤ 1} ‖z(t, ·)‖_𝓕`. Compared with
`weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_integrable`, no `L₂` form and no
envelope are assumed; the book assumes no measurability either. -/
theorem IsDonsker.weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_pointwise
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) :
    ∃ μ : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsKieferMullerLaw P 1 μ ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P hD.1 n (fun i => canonSample i ω)) atTop μ ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x).toReal)
        atTop (μ.map fun z => ‖z‖) ∧
      μ.map (fun z => ‖restrictPosLInf z‖) = μ.map (fun z => ‖z‖) := by
  have hFm := hpm.1
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  have hfi : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (hf2 f hf).integrable one_le_two
  have hCD : IsDonskerL2 P (centeredClass P 𝓕) := hD.isDonskerL2_centeredClass hFm hf2
  have hCpm := hD.isPointwiseMeasurable_centeredClass hpm
  obtain ⟨hWm, hWi, -⟩ := hD.tendsto_sq_mul_measure_lt_centeredSup hpm
  have hGi : Integrable (fun z => (centeredSup P 𝓕 z).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hWm.aemeasurable hWi
  have : Nonempty (centeredClass P 𝓕) := ⟨centeredIndex P 𝓕 (Classical.arbitrary _)⟩
  obtain ⟨μC, hμC, hμCt, hμCm, -, hwC, hposC⟩ :=
    weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_integrable hCD hCpm hGi
      hD.abs_centeredFun_le_centeredSup
  have hKC := isKieferMullerLaw_of_integral_eq hμC hμCt hμCm
  set e : Set.Icc (0 : ℝ) 1 × 𝓕 → Set.Icc (0 : ℝ) 1 × centeredClass P 𝓕 :=
    Prod.map id (centeredIndex P 𝓕) with hedef
  have hsurj : Function.Surjective e :=
    Function.surjective_id.prodMap (centeredIndex_surjective P 𝓕)
  have hc := continuous_pullbackLInf e
  set μ := μC.map (pullbackLInf e) with hμdef
  have hKM : IsKieferMullerLaw P 1 μ := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 hμC,
      tight_map_of_continuous hμCt hc, fun k c => ?_⟩
    have hcomp : coordVec c ∘ pullbackLInf e = coordVec (e ∘ c) := by
      funext z
      ext j
      rfl
    rw [hμdef, Measure.map_map (continuous_coordVec c).measurable hc.measurable, hcomp,
      hKC.2.2 k (e ∘ c)]
    congr 2
    ext j l
    simp only [Function.comp_apply, hedef, Prod.map_fst, Prod.map_snd, id,
      centeredIndex]
    rw [kieferMullerCov_centeredFun (hfi _ (c j).2.2) (hfi _ (c l).2.2)]
  obtain ⟨ν, hν, hνt, hwν, hmν⟩ := hD.exists_weakConv_seqEmpProcLInfOf hFm hD.1
  have hνμ : ν = μ := (isKieferMullerLaw_of_integral_eq hν hνt hmν).unique hKM
  have hnorm : μ.map (fun z => ‖z‖) = μC.map (fun z => ‖z‖) := by
    rw [hμdef, Measure.map_map continuous_norm.measurable hc.measurable]
    congr 1
    funext z
    exact norm_pullbackLInf hsurj z
  refine ⟨μ, hKM, hνμ ▸ hwν, ?_, ?_⟩
  · rw [hnorm]
    have heq : (fun (n : ℕ) (x : ℕ → 𝒳) =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x).toReal) =
        fun n x => (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) *
          canonEmpiricalSup P (centeredClass P 𝓕) m x).toReal := by
      funext n x
      rw [iSup_sqrt_mul_canonEmpiricalSup_centeredClass hfi]
    rw [heq]
    exact hwC
  · have hres : ∀ z, ‖restrictPosLInf (pullbackLInf e z)‖ = ‖restrictPosLInf z‖ := fun z => by
      have : restrictPosLInf (pullbackLInf e z) = pullbackLInf
          (Prod.map (id : Set.Ioc (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1) (centeredIndex P 𝓕))
          (restrictPosLInf z) := by
        ext p
        rfl
      rw [this, norm_pullbackLInf (Function.surjective_id.prodMap (centeredIndex_surjective P 𝓕))]
    rw [hnorm, ← hposC, hμdef, Measure.map_map
      (g := fun z : LInf (Set.Icc (0 : ℝ) 1 × 𝓕) => ‖restrictPosLInf z‖)
      (continuous_norm.comp continuous_restrictPosLInf).measurable hc.measurable]
    congr 1
    funext z
    exact hres z

end Centred

section Examples

/-- `1{x ≥ 0}` belongs to the rational half-line indicators plus constants. -/
theorem halfLineIndicator_mem_addConstClass :
    (fun z => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z + 0) ∈
      addConstClass ratHalfLineClass :=
  ⟨_, ⟨0, by simp⟩, 0, rfl⟩

/-- Under `N(0, 1)` the Kiefer–Müller variance at `(1, 1{x ≥ 0})` is positive. -/
theorem kieferMullerCov_halfLineIndicator_pos :
    0 < kieferMullerCov (gaussianReal 0 1) 1 1
      (fun z => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z + 0)
      (fun z => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z + 0) := by
  have h0 : gaussianReal 0 1 {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton (a := 0))
  have hae : (fun z => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z + 0) =ᵐ[gaussianReal 0 1]
      halfStep 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    have hx' : x ≠ 0 := hx
    rcases hx'.lt_or_gt with h | h
    · simp [halfStep, Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from not_le.2 h),
        Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.2 h.le)]
    · simp [halfStep, Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from h.le),
        Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h)]
  rw [kieferMullerCov_eq_mul_covariance, min_self, one_mul, covariance_congr_ae hae hae,
    covariance_self (measurable_halfStep 0).aemeasurable]
  exact variance_halfStep_gaussianReal_pos

/-- **Non-vacuity of Problem 2.12.6 beyond integrable envelopes**: for every law `P` on `ℝ` the
rational half-line indicators plus all constants have no finite envelope, yet
`IsDonsker.weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_pointwise` applies. -/
theorem weakConv_iSup_sqrt_mul_canonEmpiricalSup_ratHalfLineAddConst (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    (¬ ∃ G : ℝ → ℝ, ∀ h ∈ addConstClass ratHalfLineClass, ∀ z, |h z| ≤ G z) ∧
    ∃ μ : Measure (LInf (Set.Icc (0 : ℝ) 1 × addConstClass ratHalfLineClass)),
      IsKieferMullerLaw P 1 μ ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) *
          canonEmpiricalSup P (addConstClass ratHalfLineClass) m x).toReal)
        atTop (μ.map fun z => ‖z‖) := by
  obtain ⟨hpm, hD, hnoG, -⟩ := ratHalfLineAddConst_variance_mean P
  have : Nonempty (addConstClass ratHalfLineClass) := ⟨⟨_, halfLineIndicator_mem_addConstClass⟩⟩
  obtain ⟨μ, hKM, -, hw, -⟩ :=
    hD.weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_pointwise hpm
  exact ⟨hnoG, μ, hKM, hw⟩

/-- **Non-vacuity of Problem 2.12.5 beyond integrable envelopes**: the conclusion of
`IsDonsker.exists_weakConv_seqEmpProcDivLInf_of_pointwise` for the rational half-line
indicators plus all constants, under any law on `ℝ`. -/
theorem exists_weakConv_seqEmpProcDivLInf_ratHalfLineAddConst (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × addConstClass ratHalfLineClass)),
      IsProbabilityMeasure ν ∧ WeakConv (fun _ : ℕ => canonLaw P)
        (fun n x => seqEmpProcDivLInf P (addConstClass ratHalfLineClass) n x) atTop ν := by
  obtain ⟨hpm, hD, -, -⟩ := ratHalfLineAddConst_variance_mean P
  have : Nonempty (addConstClass ratHalfLineClass) := ⟨⟨_, halfLineIndicator_mem_addConstClass⟩⟩
  obtain ⟨ν, hν, -, hw, -⟩ := hD.exists_weakConv_seqEmpProcDivLInf_of_pointwise hpm
  exact ⟨ν, hν, hw⟩

end Examples

end EmpiricalProcess
