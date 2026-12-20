/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrapA9
import EmpiricalProcess.Literature.CubeRootBootstrapFidi
import EmpiricalProcess.Donsker.UniformInP
import EmpiricalProcess.Statistics.RandomEmpiricalUniform

/-!
# Cattaneo, Jansson and Nagasawa (2020): Lemmas A.9–A.10 and display (10)

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, and its Supplemental Material (online appendix;
Lemmas A.9–A.10 and their proofs are on pp. 8–11). Condition CRA is stated on p. 2209.

For i.i.d. data `X i ∼ P`, the bootstrap draws an index map `w : Fin n → Fin n` from Efron's
resampling measure `efronMeasure n` (`n` independent uniform indices; its image under
`w ↦ (z_{w j})ⱼ` is `ℙₙⁿ`, `map_efronMeasure`). The bootstrap process of the paper is
`G̃*ₙ(s) = localize Θ rₙ θ̂ₙ (M̂*ₙ − M̂ₙ) s` (`CubeRoot.bootLocProc`), and Lemmas A.9–A.10 combine
to `G̃*ₙ ⇝_P G₀` in `ℓ^∞(K)` for every compact `K`: the hypothesis `hconv` of display (10) in
`EmpiricalProcess.Literature.CubeRootBootstrapA8`.

## Main declarations

* `tendsto_dBL_efronProc_of_rows`: the bootstrap CLT for changing classes along an array of
  data rows: the changing-laws form of Theorem 2.11.24 of van der Vaart and Wellner (2023)
  (`exists_weakConv_changingLaws_of_uniformEntropy`) applied to the empirical laws of the rows,
  with the limit identified through its marginals.
* `tendstoUniformlyOn_dBL_efronProc`: uniformity over sets of data paths on which the data-level
  conditions hold uniformly.
* `exists_subseq_uniform_eventually_notMem`: from convergence in outer probability of countably
  many events to uniform avoidance outside measurable sets of small measure along subsequences.
* `condWeakConvOuterProb_efronProc`: **the conditional bootstrap CLT for changing classes**, in
  outer probability, from data-level conditions in outer probability (`CubeRoot.rowDev`,
  `CubeRoot.rowLind`); no
  measurability in the data is needed.
* `tendsto_measure_rowLind`, `tendsto_measure_sqDev`: the data-level conditions for i.i.d. data
  (Markov's inequality and the library's uniform law of large numbers for squares).
* `CubeRoot.condWeakConvOuterProb_efronProc_cubeRootClass`: the **`θ₀`-centred analogue used
  for Lemmas A.9–A.10**: conditional convergence of the bootstrap of the localized process at
  `θ₀` on a compact `K ∋ 0`, from Condition CRA (iii)–(v).
* `CubeRoot.condWeakConvOuterProb_bootLocProc_of_CRA`: **Lemmas A.9–A.10**, conditional
  convergence of `G̃*ₙ` (centred at `θ̂ₙ`) on every compact set, through the recentring identity
  `bootLocProc_eq_efronProc_sub` and the 2-Lipschitz increment map `CubeRoot.shiftIncr`.
* `CubeRoot.condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid`: **Theorem 1, display
  (10)** for the nonparametric bootstrap, with `hconv` discharged by the conditional form of
  Lemmas A.9–A.10 (assuming `hstat`).

## Route compared with the paper

The paper proves Lemma A.10 (unconditional stochastic equicontinuity of `G̃*ₙ`) by the argument
of Kim and Pollard (1990), Lemma 4.6, with Pollard's maximal inequality applied to the bootstrap
sample given the data, and Lemma A.9 by the Cramér–Wold device and Lyapunov's condition given
the data. Here both are obtained together, conditionally on the data: given the data the
resample is an i.i.d. sample from `ℙₙ`, so the CLT for i.i.d. rows with changing laws and
classes (van der Vaart and Wellner (2023), §2.8.3 and §2.11.3) applies path by path, with the
laws `ℙₙ`; its law-dependent hypotheses become data-level conditions (uniform convergence of the
empirical squared increments and squared envelopes, the empirical means and the empirical
Lindeberg terms), which hold in probability under Condition CRA (iii)–(v) and the hypothesis
`sup_{‖v‖ ≤ R} |Ĝₙ(v) + Qₙ(v)| = o_P(√n)` of Lemma A.9. A subsequence argument (Lemma 1.9.2 (ii)
of van der Vaart and Wellner (2023)) with uniformity over sets of data paths gives conditional
convergence in outer probability. No bootstrap maximal inequality is assumed for Lemmas
A.9–A.10. The recentring from `θ₀` to `θ̂ₙ` uses `rₙ(θ̂ₙ − θ₀) = O_P(1)`, as in the paper
(p. 10).

## Hypotheses and deviations

* Data are i.i.d. in the canonical form `hlawn`: the law of `(X 0, …, X (n−1))` is `Pⁿ`.
* Conditions CRA (iii)–(v) and the measurability conditions of Lemma A.5 (`hsep`, `hmeas`) are
  in the form of `weakConv_localize_of_CRA` (`EmpiricalProcess.Literature.CubeRootBootstrapFidi`),
  required for every compact set.
* The limit `G₀` enters through its restrictions to compacta, with tight laws and centred
  Gaussian marginals of covariance `C₀` (as for display (9)), and with **stationary increments**
  (`hstat`): the law of `s ↦ G₀(u + s) − G₀(u)` on `K` is that of `G₀` on `K`. For a Gaussian
  `G₀` this is the identity `C₀(u + s, u + t) − C₀(u + s, u) − C₀(u, u + t) + C₀(u, u) = C₀(s, t)`,
  a consequence of the uniformity in `θ` of the covariance display of Condition CRA (iv). In this
  file `hstat` is a hypothesis on the limit process; it is derived from Condition CRA (iv) in
  `EmpiricalProcess.Literature.CubeRootBootstrapA11` (`CubeRoot.map_shiftIncr_eq_of_covariance`,
  `CubeRoot.covariance_shift_eq_of_locallyUniformCovariance`), which also derives `hGQ` and
  gives display (10) without both.
* Lemma A.10 is formalized here in the conditional form used for display (10) (conditional weak
  convergence in `ℓ^∞(K)`); the paper's unconditional form is
  `CubeRoot.tendsto_measure_prod_modulus_bootLocProc_of_CRA` in
  `EmpiricalProcess.Literature.CubeRootBootstrapA11`.
* `Θ` lies in a real normed space `E` (proper where compact balls are needed).

## Not formalized

* A nondegenerate example. The degenerate examples
  `CubeRoot.condWeakConvOuterProb_bootLocProc_of_CRA_example` and
  `CubeRoot.condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_example` (zero criterion)
  check that all hypotheses, including entropy, measurability, `hstat` and the argmax
  conditions, can hold jointly. A nondegenerate instance needs the uniform entropy and
  measurability conditions of Lemma A.5 for the localized classes of a concrete model and, for
  display (10), Pollard's maximal inequality for the bootstrap process (`hmax0`, `hmax`), for a
  class of indicator functions; this is not done in the library (see the module docstring of
  `EmpiricalProcess.Literature.CubeRootBootstrapFidi`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Efron's resampling measure -/

section Efron

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Efron's resampling measure on the index maps `w : Fin n → Fin n`: the product of `n`
uniform laws on `Fin n`, i.e. `n` independent uniform draws of an index. -/
noncomputable def efronMeasure (n : ℕ) : Measure (Fin n → Fin n) :=
  Measure.pi fun _ : Fin n => unifLaw (id : Fin n → Fin n)

instance (n : ℕ) : IsProbabilityMeasure (efronMeasure n) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (unifLaw (id : Fin n → Fin n)) := fun i =>
    have : Nonempty (Fin n) := ⟨i⟩
    isProbabilityMeasure_unifLaw _
  unfold efronMeasure
  infer_instance

/-- The image of the uniform law on `Fin n` under the data `z` is the empirical measure. -/
theorem map_unifLaw_id_eq_empiricalMeasure {n : ℕ} (z : Fin n → 𝒳) :
    (unifLaw (id : Fin n → Fin n)).map z = empiricalMeasure z := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite z) hs]
  simp only [unifLaw, empiricalMeasure, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, smul_eq_mul, Fintype.card_fin, id]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ ((Set.toFinite _).measurableSet), Measure.dirac_apply' _ hs]
  simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
  rfl

/-- **Resampling is sampling from the empirical measure**: the image of Efron's resampling
measure under `w ↦ (z_{w j})ⱼ` is `ℙₙⁿ`, the law of `n` i.i.d. draws from the empirical measure
of `z`. -/
theorem map_efronMeasure {n : ℕ} (z : Fin n → 𝒳) :
    (efronMeasure n).map (fun w j => z (w j)) = Measure.pi fun _ : Fin n => empiricalMeasure z := by
  have : ∀ i : Fin n, SigmaFinite ((unifLaw (id : Fin n → Fin n)).map z) := fun i => by
    have : Nonempty (Fin n) := ⟨i⟩
    have := isProbabilityMeasure_unifLaw (id : Fin n → Fin n)
    infer_instance
  rw [efronMeasure, Measure.pi_map_pi (hμ := this) (fun _ => (measurable_of_finite z).aemeasurable)]
  simp_rw [map_unifLaw_id_eq_empiricalMeasure]

end Efron

/-! ### Outer expectations and image laws -/

section Sandwich

/-- The expectation of `g ∘ h` under `ν` is at most the outer expectation of `g` under the image
law `ν ∘ h⁻¹`, for any bounded `g` with `g ∘ h` measurable. -/
theorem integral_comp_le_outerExp {W Y : Type*} [MeasurableSpace W] [MeasurableSpace Y]
    {ν : Measure W} [IsProbabilityMeasure ν] {h : W → Y} (hh : Measurable h) {g : Y → ℝ}
    (hg : IsBoundedMap g) (hgm : Measurable fun w => g (h w)) :
    ∫ w, g (h w) ∂ν ≤ outerExp (ν.map h) g := by
  obtain ⟨C, hC⟩ := hg
  have hgi : Integrable (fun w => g (h w)) ν :=
    (integrable_const C).mono' hgm.aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC _)
  refine le_outerExp ⟨C, hC⟩ fun U hU hUi hgU => ?_
  rw [integral_map hh.aemeasurable hU.aestronglyMeasurable]
  exact integral_mono hgi ((integrable_map_measure hU.aestronglyMeasurable hh.aemeasurable).1 hUi)
    fun w => hgU (h w)

/-- The bounded Lipschitz distance between the image law of `X ∘ h` under `ν` and `L` is at most
the quantity `sup_{f ∈ BL₁} |E* f(Xᵢ) − ∫ f dL|` (`supBL1`) for the law `μᵢ = ν ∘ h⁻¹`. -/
theorem dBL_map_comp_le_supBL1 {ι : Type*} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {μs : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μs i)] {D : Type*}
    [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Y i → D}
    {L : Measure D} [IsProbabilityMeasure L] (i : ι) {W : Type*} [MeasurableSpace W]
    {ν : Measure W} [IsProbabilityMeasure ν] {h : W → Y i} (hh : Measurable h)
    (hν : ν.map h = μs i) (hXh : Measurable fun w => X i (h w)) :
    dBL (ν.map fun w => X i (h w)) L ≤ supBL1 μs X L i := by
  refine Real.iSup_le (fun f => ?_) (supBL1_nonneg i)
  have hfc : Continuous (f : D → ℝ) := f.2.2.continuous
  rw [integral_map hXh.aemeasurable hfc.aestronglyMeasurable]
  have hneg : (fun x => -(f : D → ℝ) x) ∈ BL1 D := by
    refine ⟨fun x => by rw [abs_neg]; exact f.2.1 x, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
    exact f.2.2.dist_le_mul x y
  have hb : IsBoundedMap fun y => (f : D → ℝ) (X i y) := ⟨1, fun y => f.2.1 _⟩
  have hb' : IsBoundedMap fun y => -(f : D → ℝ) (X i y) := hb.neg
  have h1 := integral_comp_le_outerExp (ν := ν) hh hb (hfc.measurable.comp hXh)
  have h2 := integral_comp_le_outerExp (ν := ν) hh hb' (hfc.measurable.comp hXh).neg
  rw [hν] at h1 h2
  have e1 := abs_outerExp_sub_le_supBL1 (μ := μs) (X := X) (L := L) f.2 i
  have e2 := abs_outerExp_sub_le_supBL1 (μ := μs) (X := X) (L := L) hneg i
  rw [integral_neg] at h2 e2
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end Sandwich

/-! ### The bootstrap of changing classes, row by row -/

section ArrayBootstrap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*} [PseudoMetricSpace T]

/-- A sequence converges if it converges along a strictly increasing subsequence `N` and agrees
off the range of `N` with a convergent sequence with the same limit. -/
theorem CubeRoot.tendsto_of_strictMono_of_eq_off {α : Type*} [TopologicalSpace α] {a b : ℕ → α}
    {x : α}
    {N : ℕ → ℕ} (hN : StrictMono N) (h1 : Tendsto (fun k => a (N k)) atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 x)) (hab : ∀ n, (¬ ∃ k, N k = n) → a n = b n) :
    Tendsto a atTop (𝓝 x) := by
  intro U hU
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h1 hU)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hb hU)
  refine eventually_atTop.2 ⟨max M (N K), fun n hn => ?_⟩
  by_cases h : ∃ k, N k = n
  · obtain ⟨k, rfl⟩ := h
    exact hK k (hN.le_iff_le.1 (le_of_max_le_right hn))
  · show a n ∈ U
    rw [hab n h]
    exact hM n (le_of_max_le_left hn)

/-- `‖g‖_{ℙₙ,2} = (n⁻¹ ∑ᵢ g(xᵢ)²)^{1/2}` as a real number. -/
theorem eLpNorm_two_empiricalMeasure_eq_ofReal {n : ℕ} (x : Fin n → 𝒳) {g : 𝒳 → ℝ}
    (hg : Measurable g) :
    eLpNorm g 2 (empiricalMeasure x) = ENNReal.ofReal √((n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2) := by
  have hfin : eLpNorm g 2 (empiricalMeasure x) ≠ ⊤ := by
    rw [eLpNorm_two_empiricalMeasure x hg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 (by exact_mod_cast hn.ne')) ?_)
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top
  have hmem : MemLp g 2 (empiricalMeasure x) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hfin.lt_top
  rw [eLpNorm_two_eq_ofReal_sqrt hmem, integral_empiricalMeasure x (hg.pow_const 2)]

/-- The bootstrap empirical process of the class `{f t : t ∈ T}` for the data `z : Fin n → 𝒳`
and the index map `w` of a resample: `t ↦ n^{-1/2} ∑ⱼ (f t (z_{w j}) − ℙₙ f t)`, as an element
of `ℓ^∞(T)` (bounded when `f` has a finite envelope). -/
noncomputable def efronProc (f : T → 𝒳 → ℝ) {n : ℕ} (z : Fin n → 𝒳) (w : Fin n → Fin n) :
    LInf T :=
  CubeRoot.toLInf fun t => (√(n : ℝ))⁻¹ * ∑ j, (f t (z (w j)) - (n : ℝ)⁻¹ * ∑ i, f t (z i))

/-- **The bootstrap CLT for changing classes along an array of data rows** (the conditional
form, given the data, of the CLT for i.i.d. rows with changing laws and classes, van der Vaart
and Wellner (2023), §2.8.3 and §2.11.3, applied to the laws `ℙ_{Nₖ}` of the resamples). Let
`fₙ = {fₙ,ₜ : t ∈ T}` be classes satisfying the hypotheses of
`exists_weakConv_changingLaws_of_uniformEntropy` under a fixed law `P` (envelope, Lindeberg and
`L₂` conditions, uniform entropy, measurability), with `P fₙ,ₜ → 0` and `fₙ,ₜ₀ = 0` for some
`t₀`, and `L` a tight law on `ℓ^∞(T)` with centred Gaussian marginals of covariance `K`. Let row
`k` consist of the first `Nₖ` points of a sequence `zₖ` (`Nₖ` strictly increasing), and suppose
that on the rows the empirical squared distances, squared envelopes and means of the class
`f_{Nₖ}` are uniformly within `Dₖ → 0` of their `P`-values (`hdev`, `hdevF`, `hmz`) and the
Lindeberg condition holds for the empirical measures (`hLindz`). Then the laws of the bootstrap
processes `efronProc f_{Nₖ} zₖ` under Efron's resampling converge to `L` in the bounded
Lipschitz distance.

The proof applies `exists_weakConv_changingLaws_of_uniformEntropy` to the laws `Pₙ = ℙ_{Nₖ}`
for `n = Nₖ` and `Pₙ = P` otherwise (the measurability and entropy conditions do not involve
the law), identifies the limit with `L` through its marginals and tightness, and passes from
weak convergence under `ℙ_{Nₖ}^{Nₖ}` to the bounded Lipschitz distance of the resampling laws
by `map_efronMeasure` and `dBL_map_comp_le_supBL1`. -/
theorem tendsto_dBL_efronProc_of_rows (P : Measure 𝒳) [IsProbabilityMeasure P] [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm (F n) 2 P ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0))
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (f n) ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray f n) δ) (x, e))
    {Kc : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (Kc s t)))
    (hmean : ∀ t, Tendsto (fun n => ∫ z, f n t z ∂P) atTop (𝓝 0))
    {t0 : T} (ht0 : ∀ n z, f n t0 z = 0)
    {L : Measure (LInf T)} [IsProbabilityMeasure L]
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hLm : ∀ k (c : Fin k → T), L.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {N : ℕ → ℕ} (hN : StrictMono N) (hN0 : ∀ k, 0 < N k) {z : ℕ → ℕ → 𝒳} {D : ℕ → ℝ}
    (hD : Tendsto D atTop (𝓝 0))
    (hdev : ∀ k s t, |(N k : ℝ)⁻¹ * ∑ i : Fin (N k), (f (N k) s (z k i) - f (N k) t (z k i)) ^ 2 -
      ∫ y, (f (N k) s y - f (N k) t y) ^ 2 ∂P| ≤ D k)
    (hdevF : ∀ k, |(N k : ℝ)⁻¹ * ∑ i : Fin (N k), F (N k) (z k i) ^ 2 -
      ∫ y, F (N k) y ^ 2 ∂P| ≤ D k)
    (hmz : ∀ k t, |(N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) t (z k i)| ≤ D k)
    (hLindz : ∀ η : ℝ, 0 < η → Tendsto (fun k => (N k : ℝ)⁻¹ * ∑ i : Fin (N k),
      {x : ℝ | η * √(N k : ℝ) < x}.indicator (fun x => x ^ 2) (F (N k) (z k i))) atTop (𝓝 0)) :
    Tendsto (fun k => dBL ((efronMeasure (N k)).map
      (efronProc (f (N k)) fun i : Fin (N k) => z k i)) L) atTop (𝓝 0) := by
  classical
  -- the laws of the rows
  set P' : ℕ → Measure 𝒳 := fun n => if h : ∃ k, N k = n then
    empiricalMeasure (fun i : Fin n => z (Classical.choose h) i) else P with hP'
  have hP'N : ∀ k, P' (N k) = empiricalMeasure (fun i : Fin (N k) => z k i) := by
    intro k
    have h : ∃ k', N k' = N k := ⟨k, rfl⟩
    have hk : Classical.choose h = k := hN.injective (Classical.choose_spec h)
    simp only [hP', dite_eq_left h, hk]
  have hP'off : ∀ n, (¬ ∃ k, N k = n) → P' n = P := fun n h => by
    simp only [hP', dite_eq_right h]
  have hP'prob : ∀ n, IsProbabilityMeasure (P' n) := by
    intro n
    by_cases h : ∃ k, N k = n
    · obtain ⟨k, rfl⟩ := h
      rw [hP'N k]
      exact isProbabilityMeasure_empiricalMeasure _ (hN0 k)
    · rw [hP'off n h]; infer_instance
  obtain ⟨CP, hCP⟩ := hFb
  have hF2P : ∀ n, MemLp (F n) 2 P := fun n => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hCP n) ENNReal.coe_lt_top)
  have hPF2 : ∀ n, ∫ y, F n y ^ 2 ∂P ≤ (CP : ℝ) ^ 2 := by
    intro n
    have h1 := hCP n
    rw [eLpNorm_two_eq_ofReal_sqrt (hF2P n)] at h1
    have h2 : √(∫ y, F n y ^ 2 ∂P) ≤ CP := by
      have := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 h1
      simpa using this
    have h0 : 0 ≤ ∫ y, F n y ^ 2 ∂P := integral_nonneg fun y => sq_nonneg _
    calc ∫ y, F n y ^ 2 ∂P = √(∫ y, F n y ^ 2 ∂P) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ (CP : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  obtain ⟨B, hB⟩ := hD.bddAbove_range
  have hDB : ∀ k, D k ≤ B := fun k => hB ⟨k, rfl⟩
  -- the hypotheses of the changing-laws theorem for `P'`
  have hFb' : ∃ C : ℝ≥0, ∀ n, eLpNorm (F n) 2 (P' n) ≤ C := by
    refine ⟨max CP (Real.toNNReal √((CP : ℝ) ^ 2 + B)), fun n => ?_⟩
    by_cases h : ∃ k, N k = n
    · obtain ⟨k, rfl⟩ := h
      rw [hP'N k, eLpNorm_two_empiricalMeasure_eq_ofReal _ (hFm _)]
      refine le_trans ?_ (ENNReal.coe_le_coe.2 (le_max_right _ _))
      rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
        Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have := hdevF k
      have := hPF2 (N k)
      have := hDB k
      rw [abs_le] at *
      linarith
    · rw [hP'off n h]
      exact (hCP n).trans (ENNReal.coe_le_coe.2 (le_max_left _ _))
  have hindm : ∀ (η : ℝ) (n : ℕ), Measurable fun y =>
      {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n y) := fun η n =>
    ((measurable_id.pow_const 2).indicator (measurableSet_lt measurable_const measurable_id)).comp
      (hFm n)
  have hLind' : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P' n) atTop
      (𝓝 0) := by
    intro η hη
    refine CubeRoot.tendsto_of_strictMono_of_eq_off hN ((hLindz η hη).congr fun k => ?_)
      (hLind η hη)
      (fun n h => by rw [hP'off n h])
    rw [hP'N k, integral_empiricalMeasure _ (hindm η _)]
  have hL2' : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P' n)) atTop (𝓝 0) := by
    intro δ hδa hδp hδ0
    refine CubeRoot.tendsto_of_strictMono_of_eq_off hN ?_ (hL2 δ hδa hδp hδ0)
      (fun n h => by rw [hP'off n h])
    have hsum : Tendsto (fun k => (⨆ (s : T) (t : T) (_ : dist s t < δ (N k)),
        ENNReal.ofReal (∫ z, (f (N k) s z - f (N k) t z) ^ 2 ∂P)) + ENNReal.ofReal (D k))
        atTop (𝓝 0) := by
      have h1 := (hL2 δ hδa hδp hδ0).comp hN.tendsto_atTop
      have h2 := ENNReal.tendsto_ofReal hD
      rw [ENNReal.ofReal_zero] at h2
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun k => ?_
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
    rw [hP'N k, integral_empiricalMeasure _ (show Measurable fun y =>
      (f (N k) s y - f (N k) t y) ^ 2 from ((hfm _ s).sub (hfm _ t)).pow_const 2)]
    have hd := hdev k s t
    rw [abs_le] at hd
    calc ENNReal.ofReal ((N k : ℝ)⁻¹ * ∑ i : Fin (N k), (f (N k) s (z k i) - f (N k) t (z k i)) ^ 2)
        ≤ ENNReal.ofReal (∫ y, (f (N k) s y - f (N k) t y) ^ 2 ∂P + D k) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (∫ y, (f (N k) s y - f (N k) t y) ^ 2 ∂P) + ENNReal.ofReal (D k) :=
          ENNReal.ofReal_add_le
      _ ≤ _ := by
          gcongr
          apply le_iSup_of_le s
          apply le_iSup_of_le t
          exact le_iSup_of_le hst le_rfl
  -- covariances along the rows
  have hf2 : ∀ n t, MemLp (f n t) 2 P := fun n t =>
    memLp_two_of_abs_le_envelope (W := fun y t => f n t y) (fun t => hfm n t) (hF2P n)
      (fun y t => hfF n t y) t
  have hK' : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P' n) *
      (f n t z - ∫ z', f n t z' ∂P' n) ∂P' n) atTop (𝓝 (Kc s t)) := by
    intro s t
    refine CubeRoot.tendsto_of_strictMono_of_eq_off hN ?_ (hK s t) (fun n h => by rw [hP'off n h])
    -- the empirical covariance along the rows
    set ms : ℕ → ℝ := fun k => (N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) s (z k i) with hms
    set mt : ℕ → ℝ := fun k => (N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) t (z k i) with hmt
    set A : ℕ → ℝ := fun k => (N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) s (z k i) * f (N k) t (z k i) -
      ∫ y, f (N k) s y * f (N k) t y ∂P with hA
    set cP : ℕ → ℝ := fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P with hcP
    have hcPeq : ∀ n, cP n = ∫ y, f n s y * f n t y ∂P -
        (∫ y, f n s y ∂P) * ∫ y, f n t y ∂P := by
      intro n
      have hi1 := (hf2 n s).integrable one_le_two
      have hi2 := (hf2 n t).integrable one_le_two
      have hi12 := (hf2 n s).integrable_mul (hf2 n t)
      have hfun : (fun z => (f n s z - ∫ z', f n s z' ∂P) * (f n t z - ∫ z', f n t z' ∂P)) =
          fun z => f n s z * f n t z - (∫ z', f n t z' ∂P) * f n s z -
            (∫ z', f n s z' ∂P) * f n t z + (∫ z', f n s z' ∂P) * ∫ z', f n t z' ∂P := by
        funext z; ring
      simp only [hcP]
      have j1 : Integrable (fun z => f n s z * f n t z - (∫ z', f n t z' ∂P) * f n s z) P :=
        hi12.sub (hi1.const_mul _)
      have j2 : Integrable (fun z => f n s z * f n t z - (∫ z', f n t z' ∂P) * f n s z -
          (∫ z', f n s z' ∂P) * f n t z) P := j1.sub (hi2.const_mul _)
      have j3 : Integrable (fun z => (∫ z', f n t z' ∂P) * f n s z) P := hi1.const_mul _
      have j4 : Integrable (fun z => (∫ z', f n s z' ∂P) * f n t z) P := hi2.const_mul _
      have j0 : Integrable (fun z => f n s z * f n t z) P := hi12
      rw [hfun, integral_add j2 (integrable_const _), integral_sub j1 j4, integral_sub j0 j3,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    have hcov_eq : ∀ k, ∫ y, (f (N k) s y - ∫ z', f (N k) s z' ∂P' (N k)) *
        (f (N k) t y - ∫ z', f (N k) t z' ∂P' (N k)) ∂P' (N k) =
        A k + cP (N k) + (∫ y, f (N k) s y ∂P) * (∫ y, f (N k) t y ∂P) - ms k * mt k := by
      intro k
      have hn0 : (N k : ℝ) ≠ 0 := by exact_mod_cast (hN0 k).ne'
      rw [hcPeq, hP'N k, integral_empiricalMeasure _ (hfm _ s),
        integral_empiricalMeasure _ (hfm _ t)]
      rw [integral_empiricalMeasure _ (show Measurable fun y =>
        (f (N k) s y - (N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) s (z k i)) *
        (f (N k) t y - (N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) t (z k i)) from
        ((hfm _ s).sub_const _).mul ((hfm _ t).sub_const _))]
      simp only [hA, hms, hmt]
      have hsum : ∑ i : Fin (N k), (f (N k) s (z k i) - (N k : ℝ)⁻¹ *
          ∑ i : Fin (N k), f (N k) s (z k i)) * (f (N k) t (z k i) - (N k : ℝ)⁻¹ *
          ∑ i : Fin (N k), f (N k) t (z k i)) =
          ∑ i : Fin (N k), f (N k) s (z k i) * f (N k) t (z k i) - (N k : ℝ)⁻¹ *
            (∑ i : Fin (N k), f (N k) s (z k i)) * ∑ i : Fin (N k), f (N k) t (z k i) := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      rw [hsum]
      field_simp
      ring
    have hA0 : Tendsto A atTop (𝓝 0) := by
      have hb : ∀ k, |A k| ≤ 3 / 2 * D k := by
        intro k
        have h1 := hdev k s t0
        have h2 := hdev k t t0
        have h3 := hdev k s t
        simp only [ht0, sub_zero] at h1 h2
        have hi12 := (hf2 (N k) s).integrable_mul (hf2 (N k) t)
        have hpol : ∫ y, f (N k) s y * f (N k) t y ∂P = (∫ y, f (N k) s y ^ 2 ∂P +
            ∫ y, f (N k) t y ^ 2 ∂P - ∫ y, (f (N k) s y - f (N k) t y) ^ 2 ∂P) / 2 := by
          have hs2 : Integrable (fun y => f (N k) s y ^ 2) P := (hf2 (N k) s).integrable_sq
          have ht2 : Integrable (fun y => f (N k) t y ^ 2) P := (hf2 (N k) t).integrable_sq
          have hst2 : Integrable (fun y => (f (N k) s y - f (N k) t y) ^ 2) P :=
            ((hf2 (N k) s).sub (hf2 (N k) t)).integrable_sq
          have hss : Integrable (fun y => f (N k) s y ^ 2 + f (N k) t y ^ 2) P := hs2.add ht2
          rw [← integral_add hs2 ht2, ← integral_sub hss hst2, ← integral_div]
          exact integral_congr_ae (Eventually.of_forall fun y => by
            ring)
        have hpol' : (N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) s (z k i) * f (N k) t (z k i) =
            ((N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) s (z k i) ^ 2 +
              (N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) t (z k i) ^ 2 -
              (N k : ℝ)⁻¹ * ∑ i : Fin (N k), (f (N k) s (z k i) - f (N k) t (z k i)) ^ 2) / 2 := by
          rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
            mul_div_assoc, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        simp only [hA]
        rw [hpol, hpol']
        rw [abs_le] at h1 h2 h3 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
      have hD' : Tendsto (fun k => 3 / 2 * D k) atTop (𝓝 0) := by
        simpa using hD.const_mul (3 / 2)
      exact squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hb k) hD'
    have hm0 : ∀ u : T, Tendsto (fun k => (N k : ℝ)⁻¹ * ∑ i : Fin (N k), f (N k) u (z k i))
        atTop (𝓝 0) := fun u =>
      squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hmz k u) hD
    have hlim := ((hA0.add ((hK s t).comp hN.tendsto_atTop)).add
      (((hmean s).comp hN.tendsto_atTop).mul ((hmean t).comp hN.tendsto_atTop))).sub
      ((hm0 s).mul (hm0 t))
    simp only [zero_add, mul_zero, add_zero, sub_zero] at hlim
    refine hlim.congr fun k => ?_
    rw [hcov_eq k]
    simp only [Function.comp_apply, hcP, hms, hmt]
  -- the empirical processes of the rows under `P'`
  have hFint : ∀ n, Integrable (F n) (P' n) := fun n => by
    obtain ⟨C, hC⟩ := hFb'
    exact MemLp.integrable one_le_two ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_of_le_of_lt (hC n) ENNReal.coe_lt_top))
  set X : ∀ n, (Fin n → 𝒳) → LInf T := fun n y => CubeRoot.toLInf fun t =>
    (√(n : ℝ))⁻¹ * ∑ i, (f n t (y i) - ∫ z, f n t z ∂P' n) with hXdef
  have hX : ∀ n y t, X n y t = (√(n : ℝ))⁻¹ * ∑ i, (f n t (y i) - ∫ z, f n t z ∂P' n) := by
    intro n y t
    refine CubeRoot.toLInf_apply ⟨(√(n : ℝ))⁻¹ * ∑ i, (F n (y i) + ∫ z, F n z ∂P' n), ?_⟩ t
    rintro _ ⟨u, rfl⟩
    have hint : |∫ z, f n u z ∂P' n| ≤ ∫ z, F n z ∂P' n :=
      (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ => abs_nonneg _) (hFint n) (Eventually.of_forall (hfF n u)))
    show ‖(√(n : ℝ))⁻¹ * ∑ i, (f n u (y i) - ∫ z, f n u z ∂P' n)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (inv_nonneg.2 (Real.sqrt_nonneg _))
    exact (abs_sub _ _).trans (add_le_add (hfF n u (y i)) hint)
  obtain ⟨ν, hνp, hνt, hw, hνm, -⟩ := exists_weakConv_changingLaws_of_uniformEntropy (P := P') hT
    hfm hFm hfF hFb' hLind' hL2' hJ hsep hmeas hK' hX
  have hνL : ν = L := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hνt hLt fun k c => ?_
    rw [hLm]
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    exact hνm k c g
  subst hνL
  -- a separable set carrying `ν`
  choose Kt hKt hKtm using fun j : ℕ => hLt (1 / ((j : ℝ) + 1)) (by positivity)
  have hSsep : TopologicalSpace.IsSeparable (⋃ j, Kt j) :=
    TopologicalSpace.IsSeparable.iUnion fun j => (hKt j).isSeparable
  have hSc : ν (⋃ j, Kt j)ᶜ = 0 := by
    have hle : ∀ j : ℕ, ν (⋃ j, Kt j)ᶜ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := fun j =>
      (measure_mono (compl_subset_compl.2 (subset_iUnion Kt j))).trans
        (measure_compl_le_of_ofReal_one_sub_le (hKt j).isClosed.measurableSet (hKtm j))
    have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_antisymm (ge_of_tendsto' hlim hle) bot_le
  have hsup := (hw.tendsto_supBL1 hSsep hSc).comp hN.tendsto_atTop
  refine squeeze_zero (fun k => dBL_nonneg _ _) (fun k => ?_) hsup
  have hh : Measurable fun (w : Fin (N k) → Fin (N k)) (j : Fin (N k)) => z k (w j) :=
    measurable_of_finite _
  have hν : (efronMeasure (N k)).map (fun w (j : Fin (N k)) => z k (w j)) =
      Measure.pi fun _ : Fin (N k) => P' (N k) := by
    rw [hP'N k]
    exact map_efronMeasure (fun i : Fin (N k) => z k i)
  have heq : (efronProc (f (N k)) fun i : Fin (N k) => z k i) =
      fun w => X (N k) fun j => z k (w j) := by
    funext w
    simp only [efronProc, hXdef, hP'N k, integral_empiricalMeasure _ (hfm _ _)]
  rw [heq]
  exact dBL_map_comp_le_supBL1 (μs := fun n => Measure.pi fun _ : Fin n => P' n) (X := X)
    (N k) hh hν (measurable_of_finite _)

end ArrayBootstrap

/-! ### Uniformity over sets of data paths -/

section Uniform

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*} [PseudoMetricSpace T]

/-- The data-level deviations of a row `x : Fin n → 𝒳` for the class `{f t}` with envelope `F`:
the supremum of `|ℙₙ(f s − f t)² − P(f s − f t)²|`, `|ℙₙF² − PF²|` and `|ℙₙ f t|`. -/
noncomputable def CubeRoot.rowDev (P : Measure 𝒳) (f : T → 𝒳 → ℝ) (F : 𝒳 → ℝ) {n : ℕ}
    (x : Fin n → 𝒳) : ℝ≥0∞ :=
  (⨆ (s : T) (t : T), ‖(n : ℝ)⁻¹ * ∑ i, (f s (x i) - f t (x i)) ^ 2 -
      ∫ y, (f s y - f t y) ^ 2 ∂P‖ₑ) ⊔
    ‖(n : ℝ)⁻¹ * ∑ i, F (x i) ^ 2 - ∫ y, F y ^ 2 ∂P‖ₑ ⊔ ⨆ t : T, ‖(n : ℝ)⁻¹ * ∑ i, f t (x i)‖ₑ

/-- The empirical Lindeberg term `ℙₙ F² 1{F > η√n}` of a row. -/
noncomputable def CubeRoot.rowLind (F : 𝒳 → ℝ) {n : ℕ} (x : Fin n → 𝒳) (η : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, {u : ℝ | η * √(n : ℝ) < u}.indicator (fun u => u ^ 2) (F (x i))

omit [MeasurableSpace 𝒳] in
theorem CubeRoot.antitone_rowLind (F : 𝒳 → ℝ) {n : ℕ} (x : Fin n → 𝒳) {η η' : ℝ} (h : η ≤ η') :
    CubeRoot.rowLind F x η' ≤ CubeRoot.rowLind F x η := by
  unfold CubeRoot.rowLind
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) h1) h2
  · exact sq_nonneg _
  · exact le_rfl

/-- **Uniform bootstrap convergence over a set of data paths.** Under the hypotheses of
`tendsto_dBL_efronProc_of_rows` on the classes, if along a strictly increasing `φ` the
data-level deviations `CubeRoot.rowDev` and Lindeberg terms `CubeRoot.rowLind` of the
first `φ k` points of the
paths `X · ω` tend to zero uniformly over `ω ∈ A`, then the bounded Lipschitz distances of the
bootstrap laws from `L` tend to zero uniformly on `A`. The proof argues by contradiction: a
sequence `ωₘ ∈ A` along which the distance stays away from zero gives an array of data rows to
which `tendsto_dBL_efronProc_of_rows` applies. -/
theorem tendstoUniformlyOn_dBL_efronProc (P : Measure 𝒳) [IsProbabilityMeasure P] [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm (F n) 2 P ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0))
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (f n) ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray f n) δ) (x, e))
    {Kc : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (Kc s t)))
    (hmean : ∀ t, Tendsto (fun n => ∫ z, f n t z ∂P) atTop (𝓝 0))
    {t0 : T} (ht0 : ∀ n z, f n t0 z = 0)
    {L : Measure (LInf T)} [IsProbabilityMeasure L]
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hLm : ∀ k (c : Fin k → T), L.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {Ω : Type*} {X : ℕ → Ω → 𝒳} {A : Set Ω} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hdev : ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, ∀ ω ∈ A,
      CubeRoot.rowDev P (f (φ k)) (F (φ k)) (fun i : Fin (φ k) => X i ω) ≤ ENNReal.ofReal e)
    (hlind : ∀ η : ℝ, 0 < η → ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, ∀ ω ∈ A,
      CubeRoot.rowLind (F (φ k)) (fun i : Fin (φ k) => X i ω) η ≤ e) :
    TendstoUniformlyOn (fun k ω => dBL ((efronMeasure (φ k)).map
      (efronProc (f (φ k)) fun i : Fin (φ k) => X i ω)) L) (fun _ => 0) atTop A := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hne
  rw [not_eventually] at hne
  simp only [not_forall, not_lt] at hne
  -- a bad sequence
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hdev 1 one_pos)
  have hfreq : ∃ᶠ k in atTop, max k₀ 1 ≤ k ∧ ∃ ω ∈ A, ε ≤ dist 0 (dBL ((efronMeasure (φ k)).map
      (efronProc (f (φ k)) fun i : Fin (φ k) => X i ω)) L) :=
    (hne.and_eventually (eventually_ge_atTop (max k₀ 1))).mono fun k h => by
      obtain ⟨ω, hω, h'⟩ := h.1
      exact ⟨h.2, ω, hω, h'⟩
  obtain ⟨κ, hκ, hκbad⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose ω hωA hωbad using fun m => (hκbad m).2
  have hκ0 : ∀ m, k₀ ≤ κ m := fun m => (le_max_left _ _).trans (hκbad m).1
  have hκ1 : ∀ m, 1 ≤ κ m := fun m => (le_max_right _ _).trans (hκbad m).1
  set N : ℕ → ℕ := fun m => φ (κ m) with hNdef
  have hN : StrictMono N := hφ.comp hκ
  have hκt : Tendsto κ atTop atTop := hκ.tendsto_atTop
  set D : ℕ → ℝ := fun m =>
    (CubeRoot.rowDev P (f (N m)) (F (N m)) fun i : Fin (N m) => X i (ω m)).toReal
    with hDdef
  have hDfin : ∀ m, CubeRoot.rowDev P (f (N m)) (F (N m)) (fun i : Fin (N m) => X i (ω m)) ≠ ⊤ :=
    fun m => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hk₀ (κ m) (hκ0 m) (ω m) (hωA m))
  have hD : Tendsto D atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hdev (e / 2) (half_pos he))
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hκt.eventually_ge_atTop K₁)
    refine ⟨M, fun m hm => ?_⟩
    have h1 := hK₁ (κ m) (hM m hm) (ω m) (hωA m)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    calc D m ≤ (ENNReal.ofReal (e / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      _ = e / 2 := ENNReal.toReal_ofReal (half_pos he).le
      _ < e := half_lt_self he
  have hle : ∀ m {a : ℝ},
      ‖a‖ₑ ≤ CubeRoot.rowDev P (f (N m)) (F (N m)) (fun i : Fin (N m) => X i (ω m)) →
      |a| ≤ D m := by
    intro m a ha
    have h1 : (‖a‖ₑ).toReal ≤ D m := ENNReal.toReal_mono (hDfin m) ha
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg a), Real.norm_eq_abs] at h1
  have hN0 : ∀ m, 0 < N m := fun m => lt_of_lt_of_le (hκ1 m) (hφ.id_le _)
  have hdevN : ∀ m s t, |(N m : ℝ)⁻¹ * ∑ i : Fin (N m), (f (N m) s (X i (ω m)) -
      f (N m) t (X i (ω m))) ^ 2 - ∫ y, (f (N m) s y - f (N m) t y) ^ 2 ∂P| ≤ D m :=
    fun m s t => hle m ((le_iSup₂ (f := fun (s t : T) => ‖(N m : ℝ)⁻¹ * ∑ i : Fin (N m),
      (f (N m) s (X i (ω m)) - f (N m) t (X i (ω m))) ^ 2 -
        ∫ y, (f (N m) s y - f (N m) t y) ^ 2 ∂P‖ₑ) s t).trans (le_sup_left.trans le_sup_left))
  have hdevFN : ∀ m, |(N m : ℝ)⁻¹ * ∑ i : Fin (N m), F (N m) (X i (ω m)) ^ 2 -
      ∫ y, F (N m) y ^ 2 ∂P| ≤ D m :=
    fun m => hle m (le_sup_right.trans le_sup_left)
  have hmzN : ∀ m t, |(N m : ℝ)⁻¹ * ∑ i : Fin (N m), f (N m) t (X i (ω m))| ≤ D m :=
    fun m t => hle m ((le_iSup (f := fun t : T => ‖(N m : ℝ)⁻¹ * ∑ i : Fin (N m),
      f (N m) t (X i (ω m))‖ₑ) t).trans le_sup_right)
  have hLindN : ∀ η : ℝ, 0 < η → Tendsto (fun m => (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
      {x : ℝ | η * √(N m : ℝ) < x}.indicator (fun x => x ^ 2) (F (N m) (X i (ω m)))) atTop
      (𝓝 0) := by
    intro η hη
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hlind η hη (e / 2) (half_pos he))
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hκt.eventually_ge_atTop K₁)
    refine ⟨M, fun m hm => ?_⟩
    have h1 : CubeRoot.rowLind (F (N m)) (fun i : Fin (N m) => X i (ω m)) η ≤ e / 2 :=
      hK₁ (κ m) (hM m hm) (ω m) (hωA m)
    have h0 : 0 ≤ CubeRoot.rowLind (F (N m)) (fun i : Fin (N m) => X i (ω m)) η :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        indicator_nonneg (fun _ _ => sq_nonneg _) _)
    rw [Real.dist_eq, sub_zero]
    unfold CubeRoot.rowLind at h1 h0
    rw [abs_of_nonneg h0]
    linarith
  have hconv := tendsto_dBL_efronProc_of_rows P hT hfm hFm hfF hFb hLind hL2 hJ hsep hmeas hK
    hmean ht0 hLt hLm hN hN0 (z := fun m i => X i (ω m)) hD hdevN hdevFN hmzN hLindN
  have hbad : ∀ m, ε ≤ dBL ((efronMeasure (N m)).map
      (efronProc (f (N m)) fun i : Fin (N m) => X i (ω m))) L := by
    intro m
    have := hωbad m
    rwa [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)] at this
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hconv.eventually (gt_mem_nhds hε))
  exact absurd (hM M le_rfl) (not_lt.2 (hbad M))

end Uniform

/-! ### From outer probability to almost uniform convergence along subsequences -/

section Extraction

/-- **Uniform eventual avoidance along a subsequence.** If countably many sequences of sets
`Aⱼ(n)` have outer probabilities tending to zero, every subsequence `φ` has a further
subsequence `φ ∘ ψ` such that, outside measurable sets of arbitrarily small probability, every
`Aⱼ(φ(ψ k))` is avoided for all large `k`, uniformly. (The sets need not be measurable.) -/
theorem exists_subseq_uniform_eventually_notMem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {κ : Type*} [Countable κ] {A : κ → ℕ → Set Ω}
    (hA : ∀ j, Tendsto (fun n => μ (A j n)) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ε : ℝ, 0 < ε → ∃ B : Set Ω, MeasurableSet B ∧
      μ Bᶜ ≤ ENNReal.ofReal ε ∧ ∀ j, ∀ᶠ k in atTop, ∀ ω ∈ B, ω ∉ A j (φ (ψ k)) := by
  set A' : κ → ℕ → Set Ω := fun j n => toMeasurable μ (A j n) with hA'
  have hA'm : ∀ j n, MeasurableSet (A' j n) := fun j n => measurableSet_toMeasurable _ _
  have hA'0 : ∀ j, Tendsto (fun n => μ (A' j n)) atTop (𝓝 0) := fun j => by
    simpa only [hA', measure_toMeasurable] using hA j
  obtain ⟨ψ, hψ, hae⟩ := CubeRoot.exists_subseq_ae_eventually_notMem hA'0 hφ
  refine ⟨ψ, hψ, fun ε hε => ?_⟩
  -- the tails `Cⱼ(K) = ⋃_{k ≥ K} A'ⱼ(φ(ψ k))` decrease to a null set
  set C : κ → ℕ → Set Ω := fun j K => ⋃ k, ⋃ (_ : K ≤ k), A' j (φ (ψ k)) with hC
  have hCm : ∀ j K, MeasurableSet (C j K) := fun j K =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hA'm _ _
  have hCanti : ∀ j, Antitone (C j) := fun j K K' hKK' => by
    simp only [hC]
    exact iUnion_mono fun k => iUnion_subset fun h => subset_iUnion_of_subset (hKK'.trans h)
      subset_rfl
  have hCnull : ∀ j, μ (⋂ K, C j K) = 0 := by
    intro j
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
    simp only [mem_iInter, hC, mem_iUnion] at hω
    simp only [mem_ofPred_eq, not_forall, not_eventually, not_not]
    exact ⟨j, frequently_atTop.2 fun K => let ⟨k, hk, h⟩ := hω K; ⟨k, hk, h⟩⟩
  have hClim : ∀ j, Tendsto (fun K => μ (C j K)) atTop (𝓝 0) := by
    intro j
    rw [← hCnull j]
    exact tendsto_measure_iInter_atTop (fun K => (hCm j K).nullMeasurableSet) (hCanti j)
      ⟨0, measure_ne_top _ _⟩
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨univ, MeasurableSet.univ, by simp, fun j => isEmptyElim j⟩
  obtain ⟨e, he⟩ := exists_surjective_nat κ
  -- a summable allocation of `ε`
  have hpos : ∀ i : ℕ, 0 < ENNReal.ofReal ε * (2⁻¹ : ℝ≥0∞) ^ (i + 1) := fun i =>
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hε).ne' (ENNReal.pow_pos (by norm_num) _).ne'
  choose K hK using fun i : ℕ =>
    eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 (hClim (e i))) _ (hpos i))
  refine ⟨(⋃ i, C (e i) (K i))ᶜ, (MeasurableSet.iUnion fun i => hCm _ _).compl, ?_, fun j => ?_⟩
  · rw [compl_compl]
    calc μ (⋃ i, C (e i) (K i)) ≤ ∑' i, μ (C (e i) (K i)) := measure_iUnion_le _
      _ ≤ ∑' i : ℕ, ENNReal.ofReal ε * (2⁻¹ : ℝ≥0∞) ^ (i + 1) :=
          ENNReal.tsum_le_tsum fun i => hK i (K i) le_rfl
      _ = ENNReal.ofReal ε := by
          rw [ENNReal.tsum_mul_left]
          simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
            ENNReal.one_sub_inv_two, inv_inv]
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  · obtain ⟨i, rfl⟩ := he j
    filter_upwards [eventually_ge_atTop (K i)] with k hk ω hω hmem
    exact hω (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨k, hk, subset_toMeasurable _ _ hmem⟩⟩)

end Extraction

/-! ### The conditional bootstrap CLT for changing classes -/

section Conditional

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*} [PseudoMetricSpace T]

/-- **The conditional bootstrap CLT for changing classes, in outer probability.** Under the
hypotheses of `tendsto_dBL_efronProc_of_rows` on the classes `fₙ` and the limit `L`, if the
data-level deviations `CubeRoot.rowDev` and Lindeberg terms `CubeRoot.rowLind` of the
first `n` points of the
random data `X i : Ω → 𝒳` tend to zero in outer probability, then the laws of the bootstrap
processes given the data converge to `L` conditionally in outer probability
(`CondWeakConvOuterProb`). No measurability in the data is needed. The proof combines Lemma
1.9.2 (ii) of van der Vaart and Wellner (2023) for conditional laws
(`condWeakConvOuterProb_iff_subseq`) with `exists_subseq_uniform_eventually_notMem` and
`tendstoUniformlyOn_dBL_efronProc`. -/
theorem condWeakConvOuterProb_efronProc (P : Measure 𝒳) [IsProbabilityMeasure P] [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm (F n) 2 P ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0))
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (f n) ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray f n) δ) (x, e))
    {Kc : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (Kc s t)))
    (hmean : ∀ t, Tendsto (fun n => ∫ z, f n t z ∂P) atTop (𝓝 0))
    {t0 : T} (ht0 : ∀ n z, f n t0 z = 0)
    {L : Measure (LInf T)} [IsProbabilityMeasure L]
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hLm : ∀ k (c : Fin k → T), L.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → 𝒳}
    (hdevP : ∀ e : ℝ, 0 < e → Tendsto (fun n : ℕ => μ {ω | ENNReal.ofReal e <
      CubeRoot.rowDev P (f n) (F n) (fun i : Fin n => X i ω)}) atTop (𝓝 0))
    (hlindP : ∀ η : ℝ, 0 < η → ∀ e : ℝ, 0 < e → Tendsto (fun n : ℕ => μ {ω |
      e < CubeRoot.rowLind (F n) (fun i : Fin n => X i ω) η}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ (fun n ω => (efronMeasure n).map
      (efronProc (f n) fun i : Fin n => X i ω)) atTop L := by
  rw [condWeakConvOuterProb_iff_subseq]
  intro φ hφ
  let A : ℕ ⊕ (ℕ × ℕ) → ℕ → Set Ω := Sum.elim
    (fun j n => {ω | ENNReal.ofReal (1 / ((j : ℝ) + 1)) <
      CubeRoot.rowDev P (f n) (F n) (fun i : Fin n => X i ω)})
    (fun p n => {ω | 1 / ((p.2 : ℝ) + 1) <
      CubeRoot.rowLind (F n) (fun i : Fin n => X i ω) (1 / ((p.1 : ℝ) + 1))})
  have hA : ∀ j, Tendsto (fun n => μ (A j n)) atTop (𝓝 0) := by
    rintro (j | ⟨a, b⟩)
    · exact hdevP _ (by positivity)
    · exact hlindP _ (by positivity) _ (by positivity)
  obtain ⟨ψ, hψ, hB⟩ := exists_subseq_uniform_eventually_notMem hA hφ
  refine ⟨ψ, hψ, fun ε hε => ?_⟩
  obtain ⟨B, hBm, hBμ, hBev⟩ := hB ε hε
  refine ⟨B, hBm, hBμ, ?_⟩
  refine tendstoUniformlyOn_dBL_efronProc P hT hfm hFm hfF hFb hLind hL2 hJ hsep hmeas hK hmean
    ht0 hLt hLm (φ := fun k => φ (ψ k)) (hφ.comp hψ) (fun e he => ?_) (fun η hη e he => ?_)
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt he
    filter_upwards [hBev (Sum.inl j)] with k hk ω hω
    have h1 := hk ω hω
    simp only [A, Sum.elim_inl, mem_ofPred_eq, not_lt] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal hj.le)
  · obtain ⟨a, ha⟩ := exists_nat_one_div_lt hη
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt he
    filter_upwards [hBev (Sum.inr (a, b))] with k hk ω hω
    have h1 := hk ω hω
    simp only [A, Sum.elim_inr, mem_ofPred_eq, not_lt] at h1
    exact (CubeRoot.antitone_rowLind _ _ ha.le).trans (h1.trans hb.le)

end Conditional

/-! ### Data-level conditions for i.i.d. data -/

section IID

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
/-- The outer probability of an event of the first `n` observations of i.i.d. data is at most
its probability under the product law `Pⁿ`. -/
theorem CubeRoot.measure_preimage_le_pi (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P) (n : ℕ)
    (S : Set (Fin n → 𝒳)) :
    μ {ω | (fun i : Fin n => X i ω) ∈ S} ≤ (Measure.pi fun _ : Fin n => P) S := by
  rw [← hlawn n]
  exact Measure.le_map_apply (f := fun ω (i : Fin n) => X i ω)
    (measurable_pi_iff.2 fun (i : Fin n) => hX i).aemeasurable S

omit [IsProbabilityMeasure μ] in
/-- **The empirical Lindeberg terms tend to zero in probability**, by Markov's inequality, when
`P Fₙ² 1{Fₙ > η√n} → 0`. -/
theorem tendsto_measure_rowLind (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n)) (hF2 : ∀ n, MemLp (F n) 2 P)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n : ℕ => μ {ω | e < CubeRoot.rowLind (F n) (fun i : Fin n => X i ω) η}) atTop
      (𝓝 0) := by
  set g : ℕ → 𝒳 → ℝ := fun n y => {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2)
    (F n y) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    ((measurable_id.pow_const 2).indicator (measurableSet_lt measurable_const measurable_id)).comp
      (hFm n)
  have hg0 : ∀ n y, 0 ≤ g n y := fun n y => indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hgi : ∀ n, Integrable (g n) P := fun n =>
    (hF2 n).integrable_sq.mono' (hgm n).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 n y)]
      exact indicator_le_self' (fun _ _ => sq_nonneg _) _)
  have hlim : Tendsto (fun n => ENNReal.ofReal ((∫ y, g n y ∂P) / e)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((hLind η hη).div_const e)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Y : (Fin n → 𝒳) → ℝ := fun y => (n : ℝ)⁻¹ * ∑ i, g n (y i) with hY
  have hYm : Measurable Y := (Finset.measurable_sum _ fun i _ =>
    (hgm n).comp (measurable_pi_apply i)).const_mul _
  have hYi : Integrable Y (Measure.pi fun _ : Fin n => P) :=
    (integrable_finsetSum _ fun i _ =>
      integrable_comp_eval (μ := fun _ : Fin n => P) (i := i) (hgi n)).const_mul _
  have hYint : ∫ y, Y y ∂(Measure.pi fun _ : Fin n => P) = ∫ y, g n y ∂P := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_comp_eval (μ := fun _ : Fin n => P) (i := i) (hgi n)]
    simp_rw [integral_comp_eval (μ := fun _ : Fin n => P) (hgm n).aestronglyMeasurable]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  calc μ {ω | e < CubeRoot.rowLind (F n) (fun i : Fin n => X i ω) η}
      ≤ (Measure.pi fun _ : Fin n => P) {y | e < Y y} :=
        CubeRoot.measure_preimage_le_pi hX hlawn n {y | e < Y y}
    _ ≤ (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal e ≤ ENNReal.ofReal (Y y)} :=
        measure_mono fun y (hy : e < Y y) => ENNReal.ofReal_le_ofReal hy.le
    _ ≤ (∫⁻ y, ENNReal.ofReal (Y y) ∂(Measure.pi fun _ : Fin n => P)) / ENNReal.ofReal e :=
        meas_ge_le_lintegral_div hYm.ennreal_ofReal.aemeasurable
          (ENNReal.ofReal_pos.2 he).ne' ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((∫ y, g n y ∂P) / e) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hYi (Eventually.of_forall fun y =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg0 n _)), hYint,
          ENNReal.ofReal_div_of_pos he]

omit [IsProbabilityMeasure μ] in
/-- **The uniform law of large numbers for squares in probability**, for i.i.d. data, from the
library's `tendsto_lintegral_sqDev_of_uniformEntropy_lindeberg` (on `(𝒳ⁿ, Pⁿ)`) and Markov's
inequality. -/
theorem tendsto_measure_sqDev (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {𝓖 : ℕ → Set (𝒳 → ℝ)} {F : ℕ → 𝒳 → ℝ}
    (h𝓖c : ∀ n, (𝓖 n).Countable) (h𝓖m : ∀ n, ∀ f ∈ 𝓖 n, Measurable f)
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (h𝓖F : ∀ n, ∀ f ∈ 𝓖 n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < F n z}.indicator
      (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hJ1 : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖 n) (F n) 1 ≤ B)
    {e : ℝ} (he : 0 < e) :
    Tendsto (fun n : ℕ => μ {ω | ENNReal.ofReal e < sqDev P (𝓖 n) fun i : Fin n => X i ω})
      atTop (𝓝 0) := by
  have h := RandomEmpirical.tendsto_lintegral_sqDev_of_uniformEntropy_lindeberg P h𝓖c h𝓖m hFm
    hF0 h𝓖F hF2 hLind hB hJ1
  have hlim := ENNReal.Tendsto.div_const h (Or.inr (ENNReal.ofReal_pos.2 he).ne')
  rw [ENNReal.zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => ?_
  calc μ {ω | ENNReal.ofReal e < sqDev P (𝓖 n) fun i : Fin n => X i ω}
      ≤ (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal e < sqDev P (𝓖 n) y} :=
        CubeRoot.measure_preimage_le_pi hX hlawn n {y | ENNReal.ofReal e < sqDev P (𝓖 n) y}
    _ ≤ (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal e ≤ sqDev P (𝓖 n) y} :=
        measure_mono fun y (hy : ENNReal.ofReal e < sqDev P (𝓖 n) y) => hy.le
    _ ≤ _ := meas_ge_le_lintegral_div (measurable_sqDev P (h𝓖c n) (h𝓖m n) n).aemeasurable
        (ENNReal.ofReal_pos.2 he).ne' ENNReal.ofReal_ne_top

end IID

/-! ### The bootstrap of the localized process at `θ₀` -/

/-- The uniform entropy integral of a single function with itself as envelope is at most
`ψ₂⁻¹(1)`. -/
theorem uniformEntropyIntegral_singleton_le {𝒳 : Type*} [MeasurableSpace 𝒳] (F : 𝒳 → ℝ) :
    uniformEntropyIntegral {F} F 1 ≤ youngInv (psiExp 2) 1 := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun _ => ?_
  unfold sampleEntropyIntegral
  calc ∫⁻ u in Ioc (0 : ℝ) 1, youngInv (psiExp 2) (lpPackingNumber 2 (empiricalMeasure y)
        ((u * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) {F})
      ≤ ∫⁻ _u in Ioc (0 : ℝ) 1, youngInv (psiExp 2) 1 := by
        refine lintegral_mono fun u => youngInv_mono _ ?_
        have h : lpPackingNumber 2 (empiricalMeasure y)
            ((u * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) {F} ≤ 1 :=
          iSup_le fun S => iSup_le fun hS => iSup_le fun _ =>
            (encard_le_encard hS).trans (encard_singleton F).le
        exact_mod_cast h
    _ = youngInv (psiExp 2) 1 := by simp

namespace CubeRoot

section LemmaA10

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace 𝒳] in
/-- The empirical mean of the localized class is the localized sample criterion:
`n⁻¹ ∑ᵢ fₙ,ₛ(xᵢ) = n^{-1/2} localize Θ rₙ θ₀ M̂ₙ s`. -/
theorem mean_cubeRootClass_eq {Θ : Set E} {r : ℕ → ℝ} {θ0 : E} {m : ℕ → E → 𝒳 → ℝ}
    {K : Set E} {n : ℕ} (x : Fin n → 𝒳) (s : K) :
    (n : ℝ)⁻¹ * ∑ i, cubeRootClass Θ r θ0 m K n s (x i) =
      (√(n : ℝ))⁻¹ * localize Θ (r n) θ0 (sampleMean (fun z θ => m n θ z) x) s := by
  by_cases h : θ0 + (r n)⁻¹ • (s : E) ∈ Θ
  · simp only [cubeRootClass_of_mem h, localize, indicator_of_mem h, sampleMean,
      ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib]
    ring
  · simp only [cubeRootClass_of_notMem h, localize, indicator_of_notMem h]
    simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The `θ₀`-centred analogue used for Lemmas A.9–A.10**: the bootstrap of the localized
process at `θ₀` (the paper's Lemma A.10 concerns `G̃*ₙ`, centred at `θ̂ₙ`; see
`condWeakConvOuterProb_bootLocProc_of_CRA`)
(online appendix, pp. 8–11): for i.i.d. data `X i ∼ P` and a compact `K ∋ 0`, the bootstrap
process `efronProc fₙ`, `fₙ = cubeRootClass` (the bootstrap version of
`Ĝₙ(s) = localize Θ rₙ θ₀ (M̂ₙ − Mₙ) s`, i.e. `localize Θ rₙ θ₀ (M̂*ₙ − M̂ₙ) s`), converges
conditionally in outer probability in `ℓ^∞(K)` to the law of `G₀` on `K`.

Hypotheses: those of `weakConv_localize_of_CRA` (Conditions CRA (iii)–(v), `Qₙ(s) = o(√n)` and
the measurability conditions `hsep`, `hmeas`), i.i.d. data in the canonical form `hlawn`,
`sup_{‖v‖ ≤ R} |Ĝₙ(v) + Qₙ(v)| = o_P(√n)` (`hGQ`, as in Lemma A.9) and `0 ∈ K`. No maximal
inequality is assumed: the conditional equicontinuity of the paper's Lemma A.10 (proved there
through Kim and Pollard (1990), Lemma 4.6, and Pollard's maximal inequality for the bootstrap
sample) is obtained from the changing-laws form of Theorem 2.11.24 of van der Vaart and
Wellner (2023) applied to the resampling laws `ℙₙ` given the data
(`condWeakConvOuterProb_efronProc`), whose data-level conditions are the uniform law of large
numbers for the squared increments (`tendsto_measure_sqDev`), the Lindeberg condition in
probability (`tendsto_measure_rowLind`) and `hGQ`.

Non-vacuity: no nondegenerate example is given; a degenerate instance of its hypotheses is
checked in `condWeakConvOuterProb_bootLocProc_of_CRA_example` (see the module docstring). -/
theorem condWeakConvOuterProb_efronProc_cubeRootClass (P : Measure 𝒳) [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) (h0K : (0 : E) ∈ K)
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool, Measurable fun x =>
      indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ)
        (x, e))
    (hGQ : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ v : E, ‖v‖ ≤ R ∧
      ε * √(n : ℝ) < |localize Θ (r n) θ0
        (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : Ω' → LInf K}
    (hG'tight : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map G' C)
    (hG'marg : ∀ k (c : Fin k → K), (P'.map G').map (coordVec c) =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l))) :
    CondWeakConvOuterProb μ (fun n ω => (efronMeasure n).map
      (efronProc (cubeRootClass Θ r θ0 m K n) fun i : Fin n => X i ω)) atTop (P'.map G') := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have : Nonempty K := ⟨⟨0, h0K⟩⟩
  have hT : TotallyBounded (univ : Set K) := (isCompact_iff_isCompact_univ.1 hK).totallyBounded
  set f := cubeRootClass Θ r θ0 m K with hfdef
  have hcond := changingClassUniformEntropy_cubeRootClass P hη hint hr hrq hq hm hdm hd hd2 hmom
    hJ0 hent htail hlip hK hsep hmeas
  obtain ⟨F, hFm, hfF, hFb, hLind, hJ⟩ := hcond.exists_envelope
  have hK' := tendsto_covariance_cubeRootClass P hη hint hr hrq hm hmint hd hd2 hcov hQ K
  -- `P fₙ,ₜ → 0`
  have hmean : ∀ t : K, Tendsto (fun n => ∫ z, f n t z ∂P) atTop (𝓝 0) := by
    intro t
    refine (hQ t).congr' ?_
    have hball : Tendsto (fun n => ‖(t : E)‖ / r n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hr
    filter_upwards [hball.eventually (gt_mem_nhds hη), hr.eventually_gt_atTop 0] with n hn hrn
    have hmem : θ0 + (r n)⁻¹ • (t : E) ∈ Θ := by
      refine hint ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hrn, inv_mul_eq_div]
      exact hn
    simp only [hfdef]
    rw [funext (cubeRootClass_of_mem hmem), integral_const_mul,
      integral_sub (hmint n _ hmem) (hmint n θ0 hθ0)]
    simp only [localize, indicator_of_mem hmem]
    ring
  have ht0 : ∀ n z, f n ⟨0, h0K⟩ z = 0 := fun n z => by
    simp only [hfdef]
    rw [cubeRootClass_of_mem (by simpa using hθ0)]
    simp
  have hF0 : ∀ n z, 0 ≤ F n z := fun n z => (abs_nonneg _).trans (hfF n ⟨0, h0K⟩ z)
  obtain ⟨CF, hCF⟩ := hFb
  have hF2 : ∀ n, MemLp (F n) 2 P := fun n => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hCF n) ENNReal.coe_lt_top)
  have hlindP : ∀ η' : ℝ, 0 < η' → ∀ e : ℝ, 0 < e → Tendsto (fun n : ℕ => μ {ω |
      e < CubeRoot.rowLind (F n) (fun i : Fin n => X i ω) η'}) atTop (𝓝 0) :=
    fun η' hη' e he => tendsto_measure_rowLind hX hlawn hFm hF2 hLind hη' he
  -- the countable classes of the uniform law of large numbers
  choose 𝓖 h𝓖 h𝓖c happrox using hcond.separable
  set 𝓖' : ℕ → Set (𝒳 → ℝ) := fun n => insert 0 (𝓖 n) ∪ {F n} with h𝓖'
  set G : ℕ → 𝒳 → ℝ := fun n => F n + F n with hG
  have h𝓖m : ∀ n, ∀ g ∈ 𝓖 n, Measurable g := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hcond.measurable n t
  have h𝓖F : ∀ n, ∀ g ∈ 𝓖 n, ∀ z, |g z| ≤ F n z := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hfF n t
  have h𝓖'c : ∀ n, (𝓖' n).Countable := fun n =>
    ((h𝓖c n).insert 0).union (countable_singleton _)
  have hAm : ∀ n, ∀ g ∈ insert 0 (𝓖 n), Measurable g := by
    intro n g hg
    rcases hg with rfl | hg
    · exact measurable_const
    · exact h𝓖m n g hg
  have hAF : ∀ n, ∀ g ∈ insert 0 (𝓖 n), ∀ z, |g z| ≤ F n z := by
    intro n g hg z
    rcases hg with rfl | hg
    · simpa using hF0 n z
    · exact h𝓖F n g hg z
  have h𝓖'm : ∀ n, ∀ g ∈ 𝓖' n, Measurable g := by
    intro n g hg
    rcases hg with hg | hg
    · exact hAm n g hg
    · rw [mem_singleton_iff.1 hg]; exact hFm n
  have h𝓖'G : ∀ n, ∀ g ∈ 𝓖' n, ∀ z, |g z| ≤ G n z := by
    intro n g hg z
    have h0 := hF0 n z
    simp only [hG, Pi.add_apply]
    rcases hg with hg | hg
    · linarith [hAF n g hg z]
    · rw [mem_singleton_iff.1 hg, abs_of_nonneg h0]; linarith
  have hGm : ∀ n, Measurable (G n) := fun n => (hFm n).add (hFm n)
  have hG0 : ∀ n z, 0 ≤ G n z := fun n z => add_nonneg (hF0 n z) (hF0 n z)
  have hG2 : ∀ n, eLpNorm (G n) 2 P ≤ ENNReal.ofReal (2 * CF) := by
    intro n
    calc eLpNorm (G n) 2 P ≤ eLpNorm (F n) 2 P + eLpNorm (F n) 2 P :=
          eLpNorm_add_le (by norm_num)
      _ ≤ (CF : ℝ≥0∞) + CF := add_le_add (hCF n) (hCF n)
      _ = ENNReal.ofReal (2 * CF) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat,
            two_mul]
  have hLindG : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < G n z}.indicator
      (fun z => ENNReal.ofReal (G n z ^ 2)) z ∂P) atTop (𝓝 0) := by
    intro ε hε
    have h := ENNReal.tendsto_ofReal ((hLind (ε / 2) (half_pos hε)).const_mul 4)
    rw [mul_zero, ENNReal.ofReal_zero] at h
    refine h.congr fun n => ?_
    have hpt : ∀ z, {z | ε * Real.sqrt n < G n z}.indicator (fun z => ENNReal.ofReal (G n z ^ 2)) z
        = ENNReal.ofReal (4 * {x : ℝ | ε / 2 * Real.sqrt n < x}.indicator (fun x => x ^ 2)
          (F n z)) := by
      intro z
      simp only [Set.indicator_apply, mem_ofPred_eq, hG, Pi.add_apply]
      by_cases h1 : ε / 2 * Real.sqrt n < F n z
      · have h2 : ε * Real.sqrt n < F n z + F n z := by linarith
        rw [ite_eq_left h2, ite_eq_left h1]
        congr 1
        ring
      · have h2 : ¬ ε * Real.sqrt n < F n z + F n z := fun h => h1 (by linarith)
        rw [ite_eq_right h2, ite_eq_right h1, mul_zero,
          ENNReal.ofReal_zero]
    have hgm : Measurable fun z => {x : ℝ | ε / 2 * Real.sqrt n < x}.indicator
        (fun x => x ^ 2) (F n z) :=
      ((measurable_id.pow_const 2).indicator (measurableSet_lt measurable_const
        measurable_id)).comp (hFm n)
    have hgi : Integrable (fun z => 4 * {x : ℝ | ε / 2 * Real.sqrt n < x}.indicator
        (fun x => x ^ 2) (F n z)) P :=
      ((hF2 n).integrable_sq.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)]
        exact indicator_le_self' (fun _ _ => sq_nonneg _) _)).const_mul 4
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun z =>
      mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => sq_nonneg _) _)),
      integral_const_mul]
  -- uniform entropy of the enlarged classes
  obtain ⟨δ₀, hδ₀, hev₀⟩ := exists_pos_eventually_le_of_forall_antitone
    (u := fun n δ => uniformEntropyIntegral (range (f n)) (F n) δ) hJ one_pos
  set δ₁ : ℝ := min (δ₀ : ℝ) 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by exact_mod_cast hδ₀) one_pos
  have hJf : ∀ᶠ n in atTop, uniformEntropyIntegral (range (f n)) (F n) 1 ≤
      ENNReal.ofReal δ₁⁻¹ := by
    filter_upwards [hev₀] with n hn
    have ha : 1 ≤ δ₁⁻¹ := by rw [le_inv_comm₀ one_pos hδ₁0, inv_one]; exact min_le_right _ _
    have h1 := uniformEntropyIntegral_mul_le (range (f n)) (F n) ha δ₁
    rw [inv_mul_cancel₀ hδ₁0.ne'] at h1
    calc uniformEntropyIntegral (range (f n)) (F n) 1
        ≤ ENNReal.ofReal δ₁⁻¹ * uniformEntropyIntegral (range (f n)) (F n) δ₁ := h1
      _ ≤ ENNReal.ofReal δ₁⁻¹ * 1 := by
          gcongr
          exact (uniformEntropyIntegral_mono _ _ (min_le_left _ _)).trans hn
      _ = ENNReal.ofReal δ₁⁻¹ := mul_one _
  set c1 : ℝ≥0∞ := 2 * (ENNReal.ofReal 1 * youngInv (psiExp 2) 1) with hc1
  have hy1 : youngInv (psiExp 2) 1 ≠ ⊤ := by
    rw [youngInv_psiExp (by norm_num) ENNReal.one_ne_top]; exact ENNReal.ofReal_ne_top
  have hBfin : ENNReal.ofReal δ₁⁻¹ + c1 + youngInv (psiExp 2) 1 + c1 ≠ ⊤ := by
    simp only [hc1, ne_eq, ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.ofReal_ne_top, hy1]
    simp
  have hJ1 : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖' n) (G n) 1 ≤
      ENNReal.ofReal δ₁⁻¹ + c1 + youngInv (psiExp 2) 1 + c1 := by
    filter_upwards [hJf] with n hn
    have hu := RandomEmpirical.uniformEntropyIntegral_union_le (A := insert 0 (𝓖 n))
      (B := {F n}) (hFm n) (hFm n) (hF0 n) (hF0 n) (hAm n)
      (fun g hg => by rw [mem_singleton_iff.1 hg]; exact hFm n) (hAF n)
      (fun g hg z => by rw [mem_singleton_iff.1 hg, abs_of_nonneg (hF0 n z)]) 1
    have hi := RandomEmpirical.uniformEntropyIntegral_insert_zero_le (hFm n) (hF0 n) (h𝓖m n)
      (h𝓖F n) 1
    have hs := uniformEntropyIntegral_singleton_le (F n)
    have hm := uniformEntropyIntegral_mono_set (h𝓖 n) (F n) 1
    calc uniformEntropyIntegral (𝓖' n) (G n) 1 ≤ _ := hu
      _ ≤ (ENNReal.ofReal δ₁⁻¹ + c1) + youngInv (psiExp 2) 1 + c1 := by
          gcongr
          exact hi.trans (by gcongr; exact hm.trans hn)
  have hsq := fun e (he : (0 : ℝ) < e) => tendsto_measure_sqDev hX hlawn h𝓖'c h𝓖'm hGm hG0
    h𝓖'G hG2 hLindG hBfin hJ1 he
  -- the data-level deviations are bounded by the squares' deviation and the means
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hrow : ∀ n (x : Fin n → 𝒳), CubeRoot.rowDev P (f n) (F n) x ≤
      sqDev P (𝓖' n) x + ⨆ t : K, ‖(n : ℝ)⁻¹ * ∑ i, f n t (x i)‖ₑ := by
    intro n x
    have hF𝓖 : F n ∈ 𝓖' n := Or.inr rfl
    have h0𝓖 : (0 : 𝒳 → ℝ) ∈ 𝓖' n := Or.inl (Or.inl rfl)
    refine sup_le (sup_le ?_ ?_) (le_add_left le_rfl)
    · refine iSup₂_le fun s t => le_add_right ?_
      obtain ⟨a, ha𝓖, ha⟩ := happrox n s
      obtain ⟨b, hb𝓖, hb⟩ := happrox n t
      exact enorm_sqDev_le_of_tendsto P (hF2 n) (fun k => Or.inl (Or.inr (ha𝓖 k)))
        (fun k => Or.inl (Or.inr (hb𝓖 k))) (fun k => h𝓖m n _ (ha𝓖 k))
        (fun k => h𝓖m n _ (hb𝓖 k)) (fun k => h𝓖F n _ (ha𝓖 k)) (fun k => h𝓖F n _ (hb𝓖 k))
        ha hb x
    · refine le_add_right ?_
      refine le_trans ?_ (le_iSup₂_of_le (F n) hF𝓖 (le_iSup₂_of_le 0 h0𝓖 le_rfl))
      simp only [Pi.zero_apply, sub_zero]
      exact le_rfl
  have hdevP : ∀ e : ℝ, 0 < e → Tendsto (fun n : ℕ => μ {ω | ENNReal.ofReal e <
      CubeRoot.rowDev P (f n) (F n) (fun i : Fin n => X i ω)}) atTop (𝓝 0) := by
    intro e he
    have he2 : 0 < e / 2 := half_pos he
    have h2 := hGQ R (e / 2) he2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hsq (e / 2) he2).add h2) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hcon hω
    obtain ⟨h1, h2'⟩ := hcon
    have hmean' : (⨆ t : K, ‖(n : ℝ)⁻¹ * ∑ i : Fin n, f n t (X i ω)‖ₑ) ≤
        ENNReal.ofReal (e / 2) := by
      refine iSup_le fun t => ?_
      rw [mean_cubeRootClass_eq, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have := h2' t (hR t t.2)
      rw [abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hn')), inv_mul_le_iff₀
        (Real.sqrt_pos.2 hn')]
      linarith
    have := (hrow n _).trans (add_le_add h1 hmean')
    rw [← ENNReal.ofReal_add he2.le he2.le, add_halves] at this
    exact absurd hω (not_lt.2 this)
  exact condWeakConvOuterProb_efronProc P hT hcond.measurable hFm hfF ⟨CF, hCF⟩ hLind
    hcond.L2 hJ hcond.separable hcond.measurable_signedSup hK' hmean ht0 hG'tight hG'marg
    hdevP hlindP

end LemmaA10

end CubeRoot

/-! ### Recentring at the estimator -/

section Shift

variable {𝒳 : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `toLInf` of the coordinate function of an element of `ℓ^∞(T)` is that element. -/
theorem CubeRoot.toLInf_coe {T : Type*} (z : LInf T) : CubeRoot.toLInf (fun t => z t) = z := by
  ext t
  rw [CubeRoot.toLInf_apply ⟨‖z‖, by
    rintro _ ⟨s, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z s⟩]

/-- The increment map `z ↦ (s ↦ z(u + s) − z(u))` from `ℓ^∞(K')` to `ℓ^∞(K)`, for `u ∈ K'` and
`u + K ⊆ K'`: the recentring of a localized process from `θ₀` to `θ₀ + u/r`. -/
noncomputable def CubeRoot.shiftIncr {K K' : Set E} {u : E} (hu : u ∈ K') (hK : ∀ s ∈ K, u + s ∈ K')
    (z : LInf K') : LInf K :=
  ⟨fun s => z ⟨u + s, hK s s.2⟩ - z ⟨u, hu⟩, memℓp_infty_iff.2 ⟨2 * ‖z‖, by
    rintro _ ⟨s, rfl⟩
    calc ‖z ⟨u + s, hK s s.2⟩ - z ⟨u, hu⟩‖ ≤ ‖z ⟨u + s, hK s s.2⟩‖ + ‖z ⟨u, hu⟩‖ :=
          norm_sub_le _ _
      _ ≤ ‖z‖ + ‖z‖ := add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
          (lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
      _ = 2 * ‖z‖ := by ring⟩⟩

omit [NormedSpace ℝ E] in
@[simp] theorem CubeRoot.shiftIncr_apply {K K' : Set E} {u : E} (hu : u ∈ K')
    (hK : ∀ s ∈ K, u + s ∈ K') (z : LInf K') (s : K) :
    CubeRoot.shiftIncr hu hK z s = z ⟨u + s, hK s s.2⟩ - z ⟨u, hu⟩ := rfl

omit [NormedSpace ℝ E] in
theorem CubeRoot.lipschitzWith_shiftIncr {K K' : Set E} {u : E} (hu : u ∈ K')
    (hK : ∀ s ∈ K, u + s ∈ K') : LipschitzWith 2 (CubeRoot.shiftIncr hu hK) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm]
    refine lp.norm_le_of_forall_le (by positivity) fun s => ?_
    have h : (CubeRoot.shiftIncr hu hK z - CubeRoot.shiftIncr hu hK w) s =
        (z - w) ⟨u + s, hK s s.2⟩ - (z - w) ⟨u, hu⟩ := by
      simp only [lp.coeFn_sub, Pi.sub_apply, CubeRoot.shiftIncr_apply]
      ring
    rw [h]
    calc ‖(z - w) ⟨u + s, hK s s.2⟩ - (z - w) ⟨u, hu⟩‖
        ≤ ‖(z - w) ⟨u + s, hK s s.2⟩‖ + ‖(z - w) ⟨u, hu⟩‖ := norm_sub_le _ _
      _ ≤ ‖z - w‖ + ‖z - w‖ := add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
          (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
      _ = ((2 : ℝ≥0) : ℝ) * ‖z - w‖ := by push_cast; ring

/-- The value of the bootstrap process of a class with a finite envelope. -/
theorem efronProc_apply {T : Type*} {f : T → 𝒳 → ℝ} {F : 𝒳 → ℝ} (hfF : ∀ t z, |f t z| ≤ F z)
    {n : ℕ} (z : Fin n → 𝒳) (w : Fin n → Fin n) (t : T) :
    efronProc f z w t = (√(n : ℝ))⁻¹ * ∑ j, (f t (z (w j)) - (n : ℝ)⁻¹ * ∑ i, f t (z i)) := by
  refine CubeRoot.toLInf_apply ⟨(√(n : ℝ))⁻¹ * ∑ j, (F (z (w j)) + (n : ℝ)⁻¹ * ∑ i, F (z i)),
    ?_⟩ t
  rintro _ ⟨u, rfl⟩
  show ‖(√(n : ℝ))⁻¹ * ∑ j, (f u (z (w j)) - (n : ℝ)⁻¹ * ∑ i, f u (z i))‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)) (inv_nonneg.2 (Real.sqrt_nonneg _))
  refine (abs_sub _ _).trans (add_le_add (hfF u _) ?_)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hfF u _)) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- **Recentring identity**: on `{θ̂, θ̂ + s/rₙ ∈ Θ}`, the bootstrap process centred at `θ̂`
(`CubeRoot.bootLocProc`) is the increment of the bootstrap process of the localized class
at `θ₀` (`efronProc` of `cubeRootClass`) between `u + s` and `u`, `u = rₙ(θ̂ − θ₀)`. -/
theorem bootLocProc_eq_efronProc_sub {Θ : Set E} {r : ℕ → ℝ} {θ0 θh : E}
    {m : ℕ → E → 𝒳 → ℝ} {K' : Set E} {F : 𝒳 → ℝ} {n : ℕ} (hn : n ≠ 0) (hr : r n ≠ 0)
    (hfF : ∀ t z, |CubeRoot.cubeRootClass Θ r θ0 m K' n t z| ≤ F z)
    (hθh : θh ∈ Θ) {s : E} (hs : θh + (r n)⁻¹ • s ∈ Θ)
    (hu : r n • (θh - θ0) ∈ K') (hus : r n • (θh - θ0) + s ∈ K')
    (x : Fin n → 𝒳) (w : Fin n → Fin n) :
    CubeRoot.bootLocProc Θ (r n) θh (m n) x w s =
      efronProc (CubeRoot.cubeRootClass Θ r θ0 m K' n) x w ⟨_, hus⟩ -
        efronProc (CubeRoot.cubeRootClass Θ r θ0 m K' n) x w ⟨_, hu⟩ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h1 : θ0 + (r n)⁻¹ • (r n • (θh - θ0) + s) = θh + (r n)⁻¹ • s := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hr, one_smul]; abel
  have h2 : θ0 + (r n)⁻¹ • (r n • (θh - θ0)) = θh := by
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]; abel
  rw [efronProc_apply hfF, efronProc_apply hfF]
  have e1 : ∀ z, CubeRoot.cubeRootClass Θ r θ0 m K' n ⟨_, hus⟩ z =
      (√(n : ℝ))⁻¹ * r n ^ 2 * (m n (θh + (r n)⁻¹ • s) z - m n θ0 z) := fun z => by
    rw [CubeRoot.cubeRootClass_of_mem (by simpa only [h1] using hs)]
    simp only [h1]
  have e2 : ∀ z, CubeRoot.cubeRootClass Θ r θ0 m K' n ⟨_, hu⟩ z =
      (√(n : ℝ))⁻¹ * r n ^ 2 * (m n θh z - m n θ0 z) := fun z => by
    rw [CubeRoot.cubeRootClass_of_mem (by simpa only [h2] using hθh)]
    simp only [h2]
  simp only [e1, e2, CubeRoot.bootLocProc, CubeRoot.localize, indicator_of_mem hs,
    CubeRoot.sampleMean, Pi.sub_apply]
  have hs2 : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn'.le]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring

end Shift

/-! ### Lemmas A.9–A.10: the bootstrap process centred at the estimator -/

namespace CubeRoot

section Hconv

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lemmas A.9–A.10: conditional convergence of the bootstrap process `G̃*ₙ`** (online
appendix, pp. 8–11: the two lemmas "can be combined to show that `G̃*ₙ ⇝_P 𝒢₀` in the topology
of uniform convergence on compacta"): for every compact `K`, the conditional law given the data
of `s ↦ G̃*ₙ(s) = localize Θ rₙ θ̂ₙ (M̂*ₙ − M̂ₙ) s` (`bootLocProc`) on `K` converges in outer
probability, in `ℓ^∞(K)`, to the law of `G₀` on `K`.

Hypotheses: those of `condWeakConvOuterProb_efronProc_cubeRootClass` for every compact set
(Conditions CRA (iii)–(v), `Qₙ(s) = o(√n)`, measurability, i.i.d. data, and
`sup_{‖v‖ ≤ R}|Ĝₙ(v) + Qₙ(v)| = o_P(√n)`), `rₙ(θ̂ₙ − θ₀) = O_P(1)` (`hrate`, as in Lemmas
A.9–A.10), and on the limit: tight laws on compacta with centred Gaussian marginals of
covariance `C₀` (`hG0Ktight`, `hG0Kmarg`, as in display (9)) and **stationarity of the
increments** (`hstat`): the law of `s ↦ G₀(u + s) − G₀(u)` on `K` is that of `G₀` on `K`. For a
Gaussian `G₀` with covariance `C₀`, `hstat` holds when
`C₀(u + s, u + t) − C₀(u + s, u) − C₀(u, u + t) + C₀(u, u) = C₀(s, t)`, which follows from the
uniformity in `θ` of the covariance display of Condition CRA (iv); here `hstat` is a hypothesis
on the limit process, and `condWeakConvOuterProb_bootLocProc_of_CRA_of_locallyUniformCovariance`
derives it (and `hGQ`) from Condition CRA.

Non-vacuity: `condWeakConvOuterProb_bootLocProc_of_CRA_example` (degenerate).

Proof: on `{rₙ‖θ̂ₙ − θ₀‖ ≤ k}` the bootstrap process centred at `θ̂ₙ` is the increment map
`CubeRoot.shiftIncr` (2-Lipschitz) of the bootstrap process at `θ₀` on the larger compact
`K' = closedBall 0 (R + k)` (`bootLocProc_eq_efronProc_sub`), whose conditional convergence is
`condWeakConvOuterProb_efronProc_cubeRootClass`, and `dBL_map_le_of_lipschitzWith` transfers
it; the complement has small probability by `hrate`. -/
theorem condWeakConvOuterProb_bootLocProc_of_CRA (P : Measure 𝒳) [IsProbabilityMeasure P]
    [ProperSpace E] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0))
    (hsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧ ∀ s, ∃ g : ℕ → 𝒳 → ℝ,
        (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ) (x, e))
    (hGQ : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ v : E, ‖v‖ ≤ R ∧
      ε * √(n : ℝ) < |localize Θ (r n) θ0
        (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|}) atTop (𝓝 0))
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    (hstat : ∀ K K' : Set E, IsCompact K → IsCompact K' → ∀ u (hu : u ∈ K')
      (hK : ∀ s ∈ K, u + s ∈ K'), (P'.map (G0K K')).map (CubeRoot.shiftIncr hu hK) = P'.map (G0K K))
    {K : Set E} (hK : IsCompact K) :
    CondWeakConvOuterProb μ (fun n ω => (efronMeasure n).map fun w =>
      toLInf fun s : K => bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s)
      atTop (P'.map (G0K K)) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  rw [condWeakConvOuterProb_iff]
  intro ε hε
  refine tendsto_zero_of_forall_le_ofReal_add fun ρ hρ => ?_
  obtain ⟨K₀, hK₀⟩ := hrate ρ hρ
  set k := max K₀ 0 with hk
  have hk0 : 0 ≤ k := le_max_right _ _
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R := max R₀ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hKR : ∀ s ∈ K, ‖s‖ ≤ R := fun s hs => (hR₀ s hs).trans (le_max_left _ _)
  set K' : Set E := closedBall 0 (R + k) with hK'def
  have hK'c : IsCompact K' := isCompact_closedBall _ _
  have h0K' : (0 : E) ∈ K' := mem_closedBall_self (by positivity)
  have hK'R : ∀ s ∈ K', ‖s‖ ≤ R + k := fun s hs => by
    rw [hK'def, mem_closedBall, dist_zero_right] at hs; exact hs
  have hA10 := condWeakConvOuterProb_efronProc_cubeRootClass P hX hlawn hη hint hr hrq hq hm hmint
    hdm hd hd2 hmom hJ0 hent htail hlip hcov hQ hK'c h0K' (hsep K' hK'c) (hmeas K' hK'c) hGQ
    (hG0Ktight K' hK'c) (hG0Kmarg K' hK'c)
  rw [condWeakConvOuterProb_iff] at hA10
  refine ⟨fun n => μ {ω | ε / 2 < dBL ((efronMeasure n).map
      (efronProc (cubeRootClass Θ r θ0 m K' n) fun i : Fin n => X i ω)) (P'.map (G0K K'))},
    hA10 (ε / 2) (half_pos hε), ?_⟩
  have hRη : ∀ᶠ n in atTop, (R + k) / r n < η :=
    (tendsto_const_nhds.div_atTop hr).eventually (gt_mem_nhds hη)
  filter_upwards [hK₀, eventually_ne_atTop 0, hr.eventually_gt_atTop 0, hRη] with n hKn hn hrn hRn
  have hfF := abs_cubeRootClass_le (r := r) (m := m) (K := K') hθ0 hd (by positivity) hK'R n
  have hsub : {ω | ε < dBL ((efronMeasure n).map fun w => toLInf fun s : K =>
      bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s) (P'.map (G0K K))} ⊆
      {ω | K₀ < |r n * ‖θhat n ω - θ0‖|} ∪ {ω | ε / 2 < dBL ((efronMeasure n).map
        (efronProc (cubeRootClass Θ r θ0 m K' n) fun i : Fin n => X i ω)) (P'.map (G0K K'))} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hω
    obtain ⟨hG, h2⟩ := hcon
    set θh := θhat n ω with hθh
    set u := r n • (θh - θ0) with hu_def
    have hθk : r n * ‖θh - θ0‖ ≤ k := (le_abs_self _).trans (hG.trans (le_max_left _ _))
    have hun : ‖u‖ ≤ k := by
      rw [hu_def, norm_smul, Real.norm_eq_abs, abs_of_pos hrn]; exact hθk
    have hu : u ∈ K' := by
      rw [hK'def, mem_closedBall, dist_zero_right]; linarith
    have hus : ∀ s ∈ K, u + s ∈ K' := fun s hs => by
      rw [hK'def, mem_closedBall, dist_zero_right]
      linarith [norm_add_le u s, hKR s hs]
    have hmemΘ : ∀ v : E, ‖v‖ ≤ R → θh + (r n)⁻¹ • v ∈ Θ := by
      intro v hv
      refine hint ?_
      rw [mem_ball, dist_eq_norm]
      calc ‖θh + (r n)⁻¹ • v - θ0‖ = ‖(θh - θ0) + (r n)⁻¹ • v‖ := by congr 1; abel
        _ ≤ ‖θh - θ0‖ + ‖(r n)⁻¹ • v‖ := norm_add_le _ _
        _ = ‖θh - θ0‖ + ‖v‖ / r n := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrn, inv_mul_eq_div]
        _ ≤ k / r n + R / r n := by
            gcongr
            rw [le_div_iff₀ hrn, mul_comm]; exact hθk
        _ = (R + k) / r n := by ring
        _ < η := hRn
    have hθhΘ : θh ∈ Θ := by simpa using hmemΘ 0 (by simpa using hR0)
    set x : Fin n → 𝒳 := fun i => X i ω with hx
    set Φ := CubeRoot.shiftIncr hu hus with hΦ
    have hfun : (fun w => toLInf fun s : K => bootLocProc Θ (r n) θh (m n) x w s) =
        fun w => Φ (efronProc (cubeRootClass Θ r θ0 m K' n) x w) := by
      funext w
      rw [← CubeRoot.toLInf_coe (Φ _)]
      congr 1
      funext s
      rw [hΦ, CubeRoot.shiftIncr_apply]
      exact bootLocProc_eq_efronProc_sub hn hrn.ne' hfF hθhΘ (hmemΘ s (hKR s s.2)) hu
        (hus s s.2) x w
    have hΦm : Measurable Φ := (CubeRoot.lipschitzWith_shiftIncr hu hus).continuous.measurable
    have hmap : (efronMeasure n).map (fun w => Φ (efronProc (cubeRootClass Θ r θ0 m K' n) x w))
        = ((efronMeasure n).map (efronProc (cubeRootClass Θ r θ0 m K' n) x)).map Φ := by
      rw [Measure.map_map hΦm (measurable_of_finite _)]
      rfl
    have hL : P'.map (G0K K) = (P'.map (G0K K')).map Φ := (hstat K K' hK hK'c u hu hus).symm
    have hle := dBL_map_le_of_lipschitzWith
      (μ := (efronMeasure n).map (efronProc (cubeRootClass Θ r θ0 m K' n) x))
      (ν := P'.map (G0K K')) (CubeRoot.lipschitzWith_shiftIncr hu hus) hΦm
    have h2' : dBL ((efronMeasure n).map (efronProc (cubeRootClass Θ r θ0 m K' n) x))
        (P'.map (G0K K')) ≤ ε / 2 := h2
    rw [show ((2 : ℝ≥0) : ℝ) = 2 by norm_num, max_eq_left (by norm_num : (1 : ℝ) ≤ 2)] at hle
    have : dBL ((efronMeasure n).map fun w => toLInf fun s : K =>
        bootLocProc Θ (r n) θh (m n) x w s) (P'.map (G0K K)) ≤ ε := by
      rw [hfun, hmap, hL]
      linarith
    exact absurd hω (not_lt.2 this)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ρ + _ := by gcongr

end Hconv

/-! ### Non-vacuity (degenerate) -/

section Example

/-- The product of point masses at `0` is the point mass at `0`. -/
theorem pi_dirac_zero (n : ℕ) :
    Measure.pi (fun _ : Fin n => Measure.dirac (0 : ℝ)) = Measure.dirac fun _ => 0 := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · rw [indicator_of_mem (by simpa [Set.mem_univ_pi] using h)]
    simp [indicator_of_mem (h _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [indicator_of_notMem (fun h' => hi (by simpa [Set.mem_univ_pi] using h' i)),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator_of_notMem hi])]

/-- The zero criterion: the localized class is zero. -/
theorem cubeRootClass_zero {K : Set ℝ} (n : ℕ) (s : K) :
    cubeRootClass (univ : Set ℝ) (fun n => (n : ℝ)) 0 (fun _ _ (_ : ℝ) => (0 : ℝ)) K n s =
      (0 : ℝ → ℝ) := by
  funext z
  simp [cubeRootClass, localCritClass]

/-- **Non-vacuity of `condWeakConvOuterProb_bootLocProc_of_CRA`** (degenerate): for the zero
criterion `mₙ = 0` (data `z ∼ δ₀` on `ℝ`, `Θ = ℝ`, `θ₀ = θ̂ₙ = 0`, `rₙ = n`, `qₙ = n²`,
`d̄ = 0`, `C₀ = 0`, `G₀ = 0`) all hypotheses, including the entropy, measurability and
stationarity conditions, hold; the conditional limit is the point mass at `0`. -/
theorem condWeakConvOuterProb_bootLocProc_of_CRA_example {K : Set ℝ} (hK : IsCompact K) :
    CondWeakConvOuterProb (Measure.dirac (0 : ℝ)) (fun n ω => (efronMeasure n).map fun w =>
      toLInf fun s : K => bootLocProc (univ : Set ℝ) (n : ℝ) 0 (fun _ _ => (0 : ℝ))
        (fun _ : Fin n => ω) w s) atTop
      ((Measure.dirac ()).map fun _ => (0 : LInf K)) := by
  have h := condWeakConvOuterProb_bootLocProc_of_CRA (Measure.dirac (0 : ℝ))
    (μ := Measure.dirac (0 : ℝ)) (X := fun _ => id) (fun _ => measurable_id)
    (fun n => by
      have hm : Measurable fun (ω : ℝ) (_ : Fin n) => id ω :=
        measurable_pi_iff.2 fun _ => measurable_id
      rw [pi_dirac_zero]
      ext S hS
      rw [Measure.map_apply hm hS, Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
      rfl)
    (θ0 := (0 : ℝ)) one_pos (subset_univ _) (r := fun n => (n : ℝ)) (q := fun n => (n : ℝ) ^ 2)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => by ring)
    (by filter_upwards [eventually_gt_atTop 0] with n hn; exact pow_pos (Nat.cast_pos.2 hn) 2)
    (m := fun _ _ _ => (0 : ℝ)) (fun _ _ => measurable_const) (fun _ _ _ => integrable_const _)
    (dbar := fun _ _ _ => 0) (fun _ _ => measurable_const) (fun _ _ _ _ _ _ => by simp)
    (fun _ _ => memLp_const _) (A := 0) (Eventually.of_forall fun _ _ _ _ => by simp)
    (J0 := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun _ _ _ _ x => iSup_le fun _ => iSup_le fun _ => iSup_le fun hy =>
      absurd (by simp) hy)
    (fun _ _ ε hε => ⟨0, Eventually.of_forall fun _ => by simp [hε.le]⟩)
    (fun _ _ => ⟨0, Eventually.of_forall fun _ _ _ _ _ => by simp⟩) (C0 := fun _ _ => 0)
    (fun _ _ => by simp) (fun _ => by simp [localize])
    (fun K' _ n => ⟨range (cubeRootClass (univ : Set ℝ) (fun n => (n : ℝ)) 0
      (fun _ _ _ => (0 : ℝ)) K' n), subset_rfl,
      (countable_singleton (0 : ℝ → ℝ)).mono (by rintro _ ⟨s, rfl⟩; exact cubeRootClass_zero n s),
      fun s => ⟨fun _ => _, fun _ => ⟨s, rfl⟩, fun z => tendsto_const_nhds⟩⟩)
    (fun K' _ n δ _ e => by
      convert (measurable_const (a := (0 : ℝ≥0∞))) using 1
      funext x
      simp [indepSignedSup, closePairIncr, changingClassArray, cubeRootClass_zero])
    (fun R ε hε => by
      refine tendsto_const_nhds.congr fun n => ?_
      symm
      refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun ω hω => ?_)
      obtain ⟨v, -, hv⟩ := hω
      have h0 : localize (univ : Set ℝ) (n : ℝ) 0
          (sampleMean (fun _ _ => (0 : ℝ)) fun i : Fin n => (id ω : ℝ)) v = 0 := by
        simp [localize, sampleMean]
      rw [h0, abs_zero] at hv
      exact absurd hv (not_lt.2 (mul_nonneg hε.le (Real.sqrt_nonneg _))))
    (θhat := fun _ _ => 0) (fun ε hε => ⟨0, Eventually.of_forall fun _ => by simp⟩)
    (P' := Measure.dirac ()) (G0K := fun K' _ => 0)
    (fun K' _ ε hε => ⟨{0}, isCompact_singleton, by simp [hε.le]⟩)
    (fun K' _ k c => by
      simp only [Measure.map_const, measure_univ, one_smul]
      rw [show (Matrix.of fun (_ _ : Fin k) => (0 : ℝ)) = 0 from rfl,
        multivariateGaussian_zero_zero]
      have h0 : coordVec c (0 : LInf K') = 0 := by ext j; simp [coordVec]
      ext S hS
      rw [Measure.map_apply (continuous_coordVec c).measurable hS,
        Measure.dirac_apply' _ ((continuous_coordVec c).measurable hS),
        Measure.dirac_apply' _ hS]
      simp only [Set.indicator]
      split_ifs with h1 h2 h2 <;> simp_all [Set.mem_preimage])
    (fun K₁ K₂ _ _ u hu hK₁ => by
      simp only [Measure.map_const, measure_univ, one_smul]
      have hm := (CubeRoot.lipschitzWith_shiftIncr hu hK₁).continuous.measurable
      have h0 : CubeRoot.shiftIncr hu hK₁ (0 : LInf K₂) = 0 := by ext s; simp
      ext S hS
      rw [Measure.map_apply hm hS, Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
      simp only [Set.indicator]
      split_ifs with h1 h2 h2 <;> simp_all [Set.mem_preimage])
    hK
  exact h

end Example

end CubeRoot

/-! ### Display (10) -/

namespace CubeRoot

section Display10

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace 𝒳] in
/-- The bootstrap process is bounded on bounded sets of directions, when `θ̂ ∈ Θ` and the
increments of the criterion have finite envelopes (`hd`). -/
theorem bddAbove_bootLocProc {Θ : Set E} {θ0 : E} {m : ℕ → E → 𝒳 → ℝ}
    {dbar : ℕ → ℝ → 𝒳 → ℝ}
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    {n : ℕ} {r : ℝ} {θh : E} (hθh : θh ∈ Θ) {K : Set E} {R : ℝ}
    (hKR : ∀ s ∈ K, ‖s‖ ≤ R) (x : Fin n → 𝒳) (w : Fin n → Fin n) :
    BddAbove (range fun s : K => ‖bootLocProc Θ r θh (m n) x w s‖) := by
  set δ := ‖θh - θ0‖ + |r⁻¹| * |R| with hδ
  set B : 𝒳 → ℝ := fun z => |m n θ0 z| + dbar n δ z with hB
  have hmB : ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z| ≤ B z := by
    intro θ hθ hθδ z
    have := hd n δ θ hθ hθδ z
    have := abs_sub_abs_le_abs_sub (m n θ z) (m n θ0 z)
    simp only [hB]; linarith
  set S : ℝ := (n : ℝ)⁻¹ * ∑ j, B (x (w j)) + (n : ℝ)⁻¹ * ∑ i, B (x i) with hS
  have hF : ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ →
      |(sampleMean (fun z θ => m n θ z) (fun j => x (w j)) -
        sampleMean (fun z θ => m n θ z) x) θ| ≤ S := by
    intro θ hθ hθδ
    simp only [Pi.sub_apply, sampleMean, hS]
    have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
    · rw [abs_mul, abs_of_nonneg hn0]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hmB θ hθ hθδ _)) hn0
  have hδ0 : ‖θh - θ0‖ ≤ δ := by
    rw [hδ]; linarith [mul_nonneg (abs_nonneg r⁻¹) (abs_nonneg R)]
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hF _ hθh hδ0)
  refine ⟨r ^ 2 * (S + S), ?_⟩
  rintro _ ⟨s, rfl⟩
  simp only [bootLocProc, localize]
  by_cases h : θh + r⁻¹ • (s : E) ∈ Θ
  · rw [indicator_of_mem h, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have h1 : ‖θh + r⁻¹ • (s : E) - θ0‖ ≤ δ := by
      calc ‖θh + r⁻¹ • (s : E) - θ0‖ = ‖(θh - θ0) + r⁻¹ • (s : E)‖ := by congr 1; abel
        _ ≤ ‖θh - θ0‖ + ‖r⁻¹ • (s : E)‖ := norm_add_le _ _
        _ ≤ δ := by
            rw [hδ, norm_smul, Real.norm_eq_abs]
            gcongr
            exact (hKR s s.2).trans (le_abs_self R)
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hF _ h h1)
      (hF _ hθh hδ0))) (sq_nonneg r)
  · rw [indicator_of_notMem h, norm_zero]
    positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Theorem 1, display (10)** (p. 2210) **for the nonparametric bootstrap, with `hconv`
discharged by the conditional form of Lemmas A.9–A.10 (assuming `hstat`)**: for i.i.d. data
`X i ∼ P`, `M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(Xᵢ, θ)`, Efron's resampling
`w ∼ efronMeasure n` and `M̂*ₙ(θ) = n⁻¹∑ⱼ mₙ(X_{w j}, θ)`,
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) + Q₀(s)}`, `Q₀(s) = −½ s′H₀s`.

This is `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA` (display (10) from Condition CRA
up to Lemmas A.9–A.10) with its hypothesis `hconv` discharged by
`condWeakConvOuterProb_bootLocProc_of_CRA`. The hypotheses are those two theorems' hypotheses:
Condition CRA (iii)–(v) with `Qₙ(s) = o(√n)` and the measurability conditions of Lemma A.5 for
every compact set; `sup_{‖v‖ ≤ R}|Ĝₙ(v) + Qₙ(v)| = o_P(√n)` (`hGQ`, the hypothesis of Lemma A.9);
Pollard's maximal inequality for the bootstrap process (`hmax0`, `hmax`, literature input,
Pollard (1989), Theorem 4.2, see `boundedOuterProb_rate_reshape_sub_of_CRA`); the consistency
`hθhat` (Lemma A.1), the rate `hrate` (Lemma A.3) and `H̃ₙ →_P H`; near maximization; the
measurability conditions `hθhatm`, `hθtm`; and on the limit: tight laws on compacta with
centred Gaussian marginals of covariance `C₀`, stationary increments (`hstat`, see
`condWeakConvOuterProb_bootLocProc_of_CRA`), and the argmax conditions `hpath`, `hltight`.
Lemma A.9 takes `hGQ` as a hypothesis; the paper does not derive it separately, but it is
implicit in the proof of Theorem 1 (Lemma A.2 and Lemmas A.4–A.5 give `Ĝₙ + Qₙ = O_P(1)` on
compacta); here it is taken as a hypothesis. Both `hGQ` and `hstat`
are derived from Condition CRA in
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`.

Non-vacuity: `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_example` (degenerate); a
nondegenerate instance needs Pollard's inequality and the uniform entropy and measurability
conditions for a concrete class (see the module docstring). -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid (P : Measure 𝒳)
    [IsProbabilityMeasure P] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmomA : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0))
    (hsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧ ∀ s, ∃ g : ℕ → 𝒳 → ℝ,
        (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ) (x, e))
    (hGQ : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ v : E, ‖v‖ ≤ R ∧
      ε * √(n : ℝ) < |localize Θ (r n) θ0
        (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|}) atTop (𝓝 0))
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n))
    (hθhat : TendstoOuterProb μ θhat atTop fun _ => θ0) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : TendstoOuterProb μ Ht atTop fun _ => H)
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {K0 A0 C A' : ℝ} {e0 : ℕ → ℝ} {e : ℕ → ℝ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A' * δ)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω' (s : K), G0K K ω' s = G0 ω' s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    (hstat : ∀ K K' : Set E, IsCompact K → IsCompact K' → ∀ u (hu : u ∈ K')
      (hK : ∀ s ∈ K, u + s ∈ K'), (P'.map (G0K K')).map (CubeRoot.shiftIncr hu hK) = P'.map (G0K K))
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P', UpperSemicontinuous (fun s => G0 ω' s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω' →
        G0 ω' s + -(1 / 2) * H s s < G0 ω' (sl ω') + -(1 / 2) * H (sl ω') (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w => r n • (θt n ω w - θhat n ω)) atTop
      (P'.map sl) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  refine condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA (W := fun n => Fin n → Fin n)
    (ν := efronMeasure) hη hint hη hr hrq hq hθhatm hθhat hθhatΘ hrate hH hκ hcoer
    (Mhat := fun n ω => sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω)
    (Mstar := fun n ω w => sampleMean (fun z θ => m n θ z) fun j => X (w j) ω)
    hmax0 hmom0 hmax hmom
    (GK := fun K n ω w => toLInf fun s : K =>
      bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s)
    (fun K hK n ω w s => ?_) (fun K _ n ω => measurable_of_finite _) hG0K hG0Km
    (fun K hK => condWeakConvOuterProb_bootLocProc_of_CRA P hX hlawn hη hint hr hrq hq hm hmint
      hdm hd hd2 hmomA hJ0 hent htail hlip hcov hQ hsep hmeas hGQ hrate hG0Ktight hG0Kmarg hstat
      hK) hθtm hθtΘ hnear hslm hpath hltight
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  exact toLInf_apply (bddAbove_bootLocProc hd (hθhatΘ n ω) hR _ w) s

/-- **Non-vacuity of display (10)** (`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid`,
degenerate): the zero criterion `mₙ = 0` of `condWeakConvOuterProb_bootLocProc_of_CRA_example`,
with `G₀ = 0`, `H̃ₙ = H₀ = (s, t) ↦ st`, `θ̂ₙ = θ̃*ₙ = 0` and the limit maximizer `0`: all
hypotheses (including the entropy, measurability, stationarity, maximal-inequality and argmax
conditions) hold, and the conditional limit is the point mass at `0`. -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_example :
    CondWeakConvOuterProb (Measure.dirac (0 : ℝ))
      (fun n (_ : ℝ) => (efronMeasure n).map fun _ => (n : ℝ) • ((0 : ℝ) - 0)) atTop
      ((Measure.dirac ()).map fun _ => (0 : ℝ)) := by
  have hH : ∀ s : ℝ, ContinuousLinearMap.mul ℝ ℝ s s = s * s := fun _ => rfl
  have hS : ∀ (n : ℕ) (x : Fin n → ℝ) (θ : ℝ),
      sampleMean (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) x θ = 0 := fun n x θ => by simp [sampleMean]
  exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid (Measure.dirac (0 : ℝ))
    (μ := Measure.dirac (0 : ℝ)) (X := fun _ => id) (fun _ => measurable_id)
    (fun n => by
      have hm : Measurable fun (ω : ℝ) (_ : Fin n) => id ω :=
        measurable_pi_iff.2 fun _ => measurable_id
      rw [pi_dirac_zero]
      ext S hS
      rw [Measure.map_apply hm hS, Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
      rfl)
    (θ0 := (0 : ℝ)) one_pos (subset_univ _) (r := fun n => (n : ℝ)) (q := fun n => (n : ℝ) ^ 2)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => by ring)
    (by filter_upwards [eventually_gt_atTop 0] with n hn; exact pow_pos (Nat.cast_pos.2 hn) 2)
    (m := fun _ _ _ => (0 : ℝ)) (fun _ _ => measurable_const) (fun _ _ _ => integrable_const _)
    (dbar := fun _ _ _ => 0) (fun _ _ => measurable_const) (fun _ _ _ _ _ _ => by simp)
    (fun _ _ => memLp_const _) (A := 0) (Eventually.of_forall fun _ _ _ _ => by simp)
    (J0 := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun _ _ _ _ x => iSup_le fun _ => iSup_le fun _ => iSup_le fun hy =>
      absurd (by simp) hy)
    (fun _ _ ε hε => ⟨0, Eventually.of_forall fun _ => by simp [hε.le]⟩)
    (fun _ _ => ⟨0, Eventually.of_forall fun _ _ _ _ _ => by simp⟩) (C0 := fun _ _ => 0)
    (fun _ _ => by simp) (fun _ => by simp [localize])
    (fun K' _ n => ⟨range (cubeRootClass (univ : Set ℝ) (fun n => (n : ℝ)) 0
      (fun _ _ _ => (0 : ℝ)) K' n), subset_rfl,
      (countable_singleton (0 : ℝ → ℝ)).mono (by rintro _ ⟨s, rfl⟩; exact cubeRootClass_zero n s),
      fun s => ⟨fun _ => _, fun _ => ⟨s, rfl⟩, fun z => tendsto_const_nhds⟩⟩)
    (fun K' _ n δ _ e => by
      convert (measurable_const (a := (0 : ℝ≥0∞))) using 1
      funext x
      simp [indepSignedSup, closePairIncr, changingClassArray, cubeRootClass_zero])
    (fun R ε hε => by
      refine tendsto_const_nhds.congr fun n => ?_
      symm
      refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun ω hω => ?_)
      obtain ⟨v, -, hv⟩ := hω
      have h0 : localize (univ : Set ℝ) (n : ℝ) 0
          (sampleMean (fun _ _ => (0 : ℝ)) fun i : Fin n => (id ω : ℝ)) v = 0 := by
        simp [localize, sampleMean]
      rw [h0, abs_zero] at hv
      exact absurd hv (not_lt.2 (mul_nonneg hε.le (Real.sqrt_nonneg _))))
    (θhat := fun _ _ => 0) (fun _ => measurable_const)
    (fun ε hε => by simp [not_lt.2 hε.le]) (fun _ _ => mem_univ _)
    (fun ε hε => ⟨0, Eventually.of_forall fun _ => by simp⟩)
    (Ht := fun _ _ => ContinuousLinearMap.mul ℝ ℝ) (H := ContinuousLinearMap.mul ℝ ℝ)
    (fun ε hε => by simp [not_lt.2 hε.le]) (κ := 1 / 2) one_half_pos
    (fun h => by rw [hH, Real.norm_eq_abs, sq_abs]; nlinarith)
    (K0 := 0) (A0 := 0) (C := 0) (A' := 0) (e0 := fun _ => 0) (e := fun _ _ => 0)
    (Eventually.of_forall fun n => (outerLIntegral_le_lintegral (U := fun _ => 0)
      measurable_const fun p => by simp [hS]).trans (by simp))
    (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun n δ _ _ => (outerLIntegral_le_lintegral (U := fun _ => 0)
      measurable_const fun p => by simp [hS, MEstimators.locSup]).trans (by simp))
    (Eventually.of_forall fun _ _ _ _ => by simp)
    (P' := Measure.dirac ()) (G0 := fun _ _ => 0) (G0K := fun K' _ => 0)
    (fun _ _ _ _ => rfl) (fun _ _ => aemeasurable_const)
    (fun K' _ ε hε => ⟨{0}, isCompact_singleton, by simp [hε.le]⟩)
    (fun K' _ k c => by
      simp only [Measure.map_const, measure_univ, one_smul]
      rw [show (Matrix.of fun (_ _ : Fin k) => (0 : ℝ)) = 0 from rfl,
        multivariateGaussian_zero_zero]
      have h0 : coordVec c (0 : LInf K') = 0 := by ext j; simp [coordVec]
      ext S hS
      rw [Measure.map_apply (continuous_coordVec c).measurable hS,
        Measure.dirac_apply' _ ((continuous_coordVec c).measurable hS),
        Measure.dirac_apply' _ hS]
      simp only [Set.indicator]
      split_ifs with h1 h2 h2 <;> simp_all [Set.mem_preimage])
    (fun K₁ K₂ _ _ u hu hK₁ => by
      simp only [Measure.map_const, measure_univ, one_smul]
      have hm := (CubeRoot.lipschitzWith_shiftIncr hu hK₁).continuous.measurable
      have h0 : CubeRoot.shiftIncr hu hK₁ (0 : LInf K₂) = 0 := by ext s; simp
      ext S hS
      rw [Measure.map_apply hm hS, Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
      simp only [Set.indicator]
      split_ifs with h1 h2 h2 <;> simp_all [Set.mem_preimage])
    (θt := fun _ _ _ => 0) (fun _ => measurable_const) (fun _ _ _ => mem_univ _)
    (fun ε hε => by
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
      symm
      refine measure_mono_null (fun p hp => ?_) measure_empty
      exfalso
      obtain ⟨θ, -, hθ⟩ := hp
      simp only [reshape, quadDrift, hS, sub_zero, sub_self, hH, zero_add] at hθ
      have : 0 ≤ ε / (n : ℝ) ^ 2 := div_nonneg hε.le (sq_nonneg _)
      nlinarith [sq_nonneg θ])
    (sl := fun _ => 0) measurable_const
    (by
      refine Eventually.of_forall fun _ => ⟨?_, fun s hs => ?_⟩
      · exact (continuous_const.add (continuous_const.mul
          ((ContinuousLinearMap.mul ℝ ℝ).continuous₂.comp
            (continuous_id.prodMk continuous_id)))).upperSemicontinuous
      · simp only [hH]
        have : 0 < s * s := mul_self_pos.2 hs
        linarith)
    (fun ε hε => ⟨{0}, isCompact_singleton, by simp⟩)

end Display10

end CubeRoot

end EmpiricalProcess
