/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.ULLN
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Donsker.Empirical
import EmpiricalProcess.Maximal.VCLemma
import EmpiricalProcess.Probability.BoundedDifference
import EmpiricalProcess.Entropy.Packing
import EmpiricalProcess.Donsker.RandomEntropyCountable
import EmpiricalProcess.Entropy.Haussler
import EmpiricalProcess.VC.Examples

/-!
# Glivenko–Cantelli classes through random `L₁` entropy (Theorem 2.4.3, sufficiency)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4,
Theorem 2.4.3 (p. 186; proof pp. 186–188): for a `P`-measurable class `𝓕` with envelope `F`,
`P* F < ∞`, and truncations `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}`, `‖ℙₙ − P‖*_𝓕 → 0` almost surely if
and only if `n⁻¹ log N(ε, 𝓕_M, L₁(ℙₙ)) → 0` in outer probability for every `ε, M > 0`; both
convergences then also hold in outer mean, and `log N(ε, 𝓕, L₁(ℙₙ)) = o_P(n)` suffices. This
file proves the sufficiency part, in mean and almost surely.

## Main definitions

* `truncClass 𝓕 F M`: the truncated class `𝓕_M`.
* `HasRandomL1Entropy P 𝓕`: `P*(log D(ε, 𝓕, L₁(ℙₙ)) > δ n) → 0` for all `ε, δ > 0`, on
  `(𝒳ⁿ, Pⁿ)` with `ℙₙ` the empirical measure (`empiricalMeasure`).

## Main results

* `lintegral_symmetrizedSup_le_of_lpPackingNumber_le`: the finite-net bound at a fixed sample,
  `E_ε ‖n⁻¹ ∑ εᵢ f(xᵢ)‖_𝓑 ≤ ε + M √(2 log(2N)) / √n` when `D(ε, 𝓑, L₁(ℙₙ)) ≤ N` and `|f| ≤ M`.
* `tendsto_lintegral_empiricalSup_of_bounded`: convergence in mean for a countable bounded class.
* `ae_tendsto_empiricalSup_of_bounded`: from mean to almost sure convergence for a countable
  bounded class.
* `empiricalSup_le_indicator_add`, `tendsto_lintegral_empiricalSup_of_indicator`,
  `ae_tendsto_empiricalSup_of_indicator`: the truncation step, for any measurable truncation
  sets.
* `tendsto_lintegral_and_ae_tendsto_empiricalSup_of_hasRandomL1Entropy`,
  `isGlivenkoCantelli_of_hasRandomL1Entropy`: **Theorem 2.4.3, sufficiency**, for pointwise
  measurable classes; `isGlivenkoCantelli_of_hasRandomL1Entropy_of_countable` for countable
  classes; `isGlivenkoCantelli_of_hasRandomL1Entropy_self`: the last assertion of the theorem
  (untruncated entropy), through `lpPackingNumber_truncClass_le` (Problem 2.4.2, p. 189).
* See also `EmpiricalProcess.Donsker.GlivenkoCantelliNecessity`: the necessity part of
  Theorem 2.4.3 (`IsGlivenkoCantelli.hasRandomL1Entropy_truncClass`) and the equivalence
  (`isGlivenkoCantelli_iff_hasRandomL1Entropy`).
* `isGlivenkoCantelli_of_pointwise_of_ae_tendsto`: almost sure convergence over a countable
  pointwise dense subclass gives the Glivenko–Cantelli property of the class.
* `hasRandomL1Entropy_of_forall_lpPackingNumber_le`, `isGlivenkoCantelli_of_finite`:
  non-vacuity; `isGlivenkoCantelli_Iic`: the classical Glivenko–Cantelli theorem (half-lines
  are `P`-Glivenko–Cantelli for every `P` on `ℝ`), through the sample-uniform VC bound
  `lpPackingNumber_Iic_le`.

## Deviations from the book

* **Measurability.** The book assumes `𝓕` is `P`-measurable (Definition 2.3.3, p. 173). Here
  `𝓕` contains a countable class `𝓖` of measurable functions such that every member of `𝓕` is
  a pointwise limit of a sequence in `𝓖` (pointwise measurable classes, Example 2.3.4, p. 174); the
  members of `𝓕` are then measurable, `‖ℙₙ − P‖_𝓕 = ‖ℙₙ − P‖_𝓖`, and all suprema are
  measurable, so outer expectations and probabilities of the conclusion are ordinary ones. The
  entropy hypothesis is still stated with outer probabilities.
* **Envelope.** The envelope `F` is measurable with `P F < ∞` (the book: `P* F < ∞`), so that
  `{F ≤ M}` is measurable; in the truncation lemmas the envelope `H` is measurable as well, for
  the strong law of large numbers applied to `H 1_{Aᶜ}`. Truncation is at the levels
  `M = k + 1`, `k ∈ ℕ`.
* **Entropy.** Packing numbers `D` replace covering numbers `N`; since `N(ε) ≤ D(ε) ≤ N(ε/2)`
  (p. 147) the conditions for all `ε > 0` agree. For measurable members the `L₁(ℙₙ)` distance
  is the empirical average `n⁻¹ ∑ |f(xᵢ) − g(xᵢ)|` (`eLpNorm_one_empiricalMeasure`).
* **Proof.** The finite maximal inequality for Rademacher sums with the sharp constant replaces
  Lemma 2.2.2 and Hoeffding's inequality; the bound is integrated directly instead of passing
  through convergence in probability and dominated convergence. Almost sure convergence is
  obtained from the bounded difference inequality (Theorem 2.15.1, pp. 364–365) and the
  Borel–Cantelli lemma on the bounded truncated classes, together with the strong law of large
  numbers for `ℙₙ F 1{F > M}`, instead of the reverse submartingale of Lemma 2.4.6.

## Elsewhere in the library

* Theorem 2.4.7, with (iii) ⇒ (ii) as a cited hypothesis:
  `EmpiricalProcess.Donsker.UniversalGlivenkoCantelli`.
* Lemma 2.4.6: for pointwise measurable classes in
  `EmpiricalProcess.Donsker.GlivenkoCantelliReverse`; for arbitrary classes with an integrable
  envelope in `EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable` (first assertion) and
  `EmpiricalProcess.Donsker.GlivenkoCantelliReverseLimit` (last assertion); under the book's
  `P* F < ∞` in `EmpiricalProcess.Donsker.UniversalGlivenkoCantelli` (first assertion) and
  `EmpiricalProcess.Donsker.GlivenkoCantelliEntropyNecessity` (last assertion).
* Theorem 2.4.3 for classes that are pointwise separable relative to `L₁(P)` (approximation off
  sample-dependent null sets): `EmpiricalProcess.Donsker.GlivenkoCantelliSeparable`; for
  `P`-measurable classes (Definition 2.3.3): `EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Definitions -/

/-- The truncated class `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}` (p. 186). -/
noncomputable def truncClass (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (M : ℝ) : Set (𝒳 → ℝ) :=
  (fun f => {z | F z ≤ M}.indicator f) '' 𝓕

/-- **The random `L₁` entropy condition** (p. 186): for every `ε, δ > 0`,
`P*(log D(ε, 𝓕, L₁(ℙₙ)) > δ n) → 0`, i.e. `n⁻¹ log D(ε, 𝓕, L₁(ℙₙ)) → 0` in outer probability,
with `ℙₙ` the empirical measure of the first `n` coordinates of `(𝒳ⁿ, Pⁿ)`. The book uses
covering numbers `N`; since `N(ε) ≤ D(ε) ≤ N(ε/2)` (p. 147), the condition for every `ε` is the
same with packing numbers `D`. -/
def HasRandomL1Entropy (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
    Measure.pi (fun _ : Fin n => P) {x : Fin n → 𝒳 | ENNReal.ofReal (Real.exp (δ * n)) <
      (lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓕 : ℝ≥0∞)}) atTop (𝓝 0)

theorem HasRandomL1Entropy.mono {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h : HasRandomL1Entropy P 𝓕) (h𝓖 : 𝓖 ⊆ 𝓕) : HasRandomL1Entropy P 𝓖 := by
  intro ε hε δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε δ hδ)
    (fun _ => zero_le) fun n => measure_mono fun x hx => ?_
  simp only [mem_ofPred_eq] at hx ⊢
  exact hx.trans_le (ENat.toENNReal_le.2 (lpPackingNumber_mono h𝓖))

/-! ### Nets in `L₁(ℙₙ)` -/

/-- `‖f‖_{ℙₙ,1} = n⁻¹ ∑ |f(xᵢ)|` for a measurable `f` and `n > 0`. -/
theorem eLpNorm_one_empiricalMeasure {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳) {f : 𝒳 → ℝ}
    (hf : Measurable f) :
    eLpNorm f 1 (empiricalMeasure x) = ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, |f (x i)|) := by
  rw [eLpNorm_one_eq_lintegral_eNorm, lintegral_empiricalMeasure x hf.eNorm,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
  · simp only [Real.eNorm_eq_ofReal_abs]
  · exact hf.aestronglyMeasurable

variable {α : Type*} [MeasurableSpace α]

/-- **A packing bound gives a net of bounded size** (p. 147: `N(ε) ≤ D(ε)`): if
`D(ε, 𝓕, L_r(Q)) ≤ N`, a maximal `ε`-separated subset of `𝓕` has at most `N` elements and every
member of `𝓕` is within `ε` of it. -/
theorem exists_finset_net_card_le_of_lpPackingNumber_le {r : ℝ≥0∞} {Q : Measure α}
    {ε : ℝ≥0∞} {𝓕 : Set (α → ℝ)} {N : ℕ} (h : lpPackingNumber r Q ε 𝓕 ≤ N) :
    ∃ S : Finset (α → ℝ), (S : Set (α → ℝ)) ⊆ 𝓕 ∧ S.card ≤ N ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) r Q ≤ ε := by
  classical
  have hne : lpPackingNumber r Q ε 𝓕 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) h
  obtain ⟨S, hS, hsep, hcard⟩ := exists_separated_encard_eq_lpPackingNumber hne
  have hfin : S.Finite := Set.encard_ne_top_iff.1 (hcard ▸ hne)
  refine ⟨hfin.toFinset, by simpa using hS, ?_, fun f hf => ?_⟩
  · have : (hfin.toFinset.card : ℕ∞) ≤ N := by
      rw [← hfin.encard_eq_coe_toFinset_card, hcard]; exact h
    exact_mod_cast this
  by_contra hfar
  push Not at hfar
  have hfar' : ∀ g ∈ S, ε < eLpNorm (f - g) r Q := fun g hg =>
    hfar g (hfin.mem_toFinset.2 hg)
  have hfS : f ∉ S := fun hfS => by
    have := hfar' f hfS
    simp at this
  have hsep' : (insert f S).Pairwise (fun f g => ε < eLpNorm (f - g) r Q) := by
    refine Set.pairwise_insert.2 ⟨hsep, fun g hg _ => ⟨hfar' g hg, ?_⟩⟩
    rw [eLpNorm_sub_comm]
    exact hfar' g hg
  have hle : (insert f S).encard ≤ lpPackingNumber r Q ε 𝓕 :=
    le_iSup₂_of_le (insert f S) (insert_subset hf hS) (le_iSup_of_le hsep' le_rfl)
  rw [encard_insert_of_notMem hfS, hcard] at hle
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hm] at hle
  have := (Nat.cast_le (α := ℕ∞)).1 (by exact_mod_cast hle : ((m + 1 : ℕ) : ℕ∞) ≤ m)
  omega

/-! ### The conditional bound at a fixed sample -/

/-- The pointwise step: if every member of `𝓑` is within `ε` in `L₁(ℙₙ)` of a member of the
finite set `S` of measurable functions, then
`‖n⁻¹ ∑ εᵢ f(xᵢ)‖_𝓑 ≤ ε + n⁻¹ max_{g ∈ S} |∑ εᵢ g(xᵢ)|` for every sign vector. -/
theorem symmetrizedSup_le_of_net {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳) {𝓑 : Set (𝒳 → ℝ)}
    (h𝓑m : ∀ f ∈ 𝓑, Measurable f) {S : Finset (𝒳 → ℝ)} (hSne : S.Nonempty)
    (hSm : ∀ g ∈ S, Measurable g) {ε : ℝ} (hε : 0 ≤ ε)
    (hnet : ∀ f ∈ 𝓑, ∃ g ∈ S, eLpNorm (f - g) 1 (empiricalMeasure x) ≤ ENNReal.ofReal ε)
    (e : Fin n → Bool) :
    symmetrizedSup 𝓑 n (x, e) ≤ ENNReal.ofReal (ε + (n : ℝ)⁻¹ *
      S.sup' hSne fun g => |∑ i, boolSign (e i) * g (x i)|) := by
  unfold symmetrizedSup
  refine iSup₂_le fun f hf => ?_
  obtain ⟨g, hgS, hfg⟩ := hnet f hf
  rw [eLpNorm_one_empiricalMeasure hn x ((h𝓑m f hf).sub (hSm g hgS)),
    ENNReal.ofReal_le_ofReal_iff hε] at hfg
  simp only [Pi.sub_apply] at hfg
  have hgm : |∑ i, boolSign (e i) * g (x i)| ≤
      S.sup' hSne fun g => |∑ i, boolSign (e i) * g (x i)| :=
    Finset.le_sup' (fun g : 𝒳 → ℝ => |∑ i, boolSign (e i) * g (x i)|) hgS
  have hsgn : ∀ i, |boolSign (e i)| = 1 := fun i => by cases e i <;> simp [boolSign]
  have hdiff : |∑ i, boolSign (e i) * (f (x i) - g (x i))| ≤ ∑ i, |f (x i) - g (x i)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
      rw [abs_mul, hsgn, one_mul]))
  have hsplit : ∑ i, boolSign (e i) * f (x i) =
      ∑ i, boolSign (e i) * (f (x i) - g (x i)) + ∑ i, boolSign (e i) * g (x i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  show ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * f (x i)‖ₑ ≤ _
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hinv, hsplit]
  set m := S.sup' hSne fun g => |∑ i, boolSign (e i) * g (x i)|
  calc (n : ℝ)⁻¹ * |∑ i, boolSign (e i) * (f (x i) - g (x i)) +
        ∑ i, boolSign (e i) * g (x i)|
      ≤ (n : ℝ)⁻¹ * (∑ i, |f (x i) - g (x i)| + m) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hdiff hgm)) hinv
    _ = (n : ℝ)⁻¹ * ∑ i, |f (x i) - g (x i)| + (n : ℝ)⁻¹ * m := by ring
    _ ≤ ε + (n : ℝ)⁻¹ * m := by linarith

/-- **The finite-net step of the proof of Theorem 2.4.3** (p. 186, display (2.4.4) and the
next two displays). Fix a sample `x₁, …, xₙ` (`n > 0`) and a class `𝓑` of measurable functions
with `|f(xᵢ)| ≤ M` at the sample points. If `D(ε, 𝓑, L₁(ℙₙ)) ≤ N`, then
`E_ε ‖n⁻¹ ∑ εᵢ f(xᵢ)‖_𝓑 ≤ ε + M √(2 log(2N)) / √n`.
The book bounds the maximum over the net by Lemma 2.2.2 and Hoeffding's inequality with an
unspecified constant; here the sharp finite maximal inequality for Rademacher sums is used. -/
theorem lintegral_symmetrizedSup_le_of_lpPackingNumber_le {n : ℕ} (hn : 0 < n)
    (x : Fin n → 𝒳) {𝓑 : Set (𝒳 → ℝ)} (h𝓑m : ∀ f ∈ 𝓑, Measurable f) {M : ℝ} (hM : 0 < M)
    (h𝓑M : ∀ f ∈ 𝓑, ∀ i, |f (x i)| ≤ M) {ε : ℝ} (hε : 0 ≤ ε) {N : ℕ}
    (hN : lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓑 ≤ N) :
    ∫⁻ e, symmetrizedSup 𝓑 n (x, e) ∂(rademacherMeasure n) ≤
      ENNReal.ofReal (ε + M * √(2 * Real.log (2 * N)) / √n) := by
  classical
  obtain ⟨S, hS, hSN, hnet⟩ := exists_finset_net_card_le_of_lpPackingNumber_le hN
  rcases 𝓑.eq_empty_or_nonempty with h𝓑 | ⟨f₀, hf₀⟩
  · simp [symmetrizedSup, h𝓑]
  have hSne : S.Nonempty := by
    obtain ⟨g, hg, -⟩ := hnet f₀ hf₀
    exact ⟨g, hg⟩
  have hVne : (S.image fun g (i : Fin n) => g (x i)).Nonempty := hSne.image _
  have hVN : (S.image fun g (i : Fin n) => g (x i)).card ≤ N :=
    Finset.card_image_le.trans hSN
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ : 0 < M * √n := mul_pos hM (Real.sqrt_pos.2 hnR)
  have hv : ∀ v ∈ S.image (fun g (i : Fin n) => g (x i)), ∑ i, v i ^ 2 ≤ (M * √n) ^ 2 := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hv
    calc ∑ i, g (x i) ^ 2 ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ => by
          have := h𝓑M g (hS hg) i
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (M * √n) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_pow, Real.sq_sqrt hnR.le]
          ring
  have hmax := sum_sup_abs_rademacher_le _ hVne hσ hv
  have hmS : ∀ e : Fin n → Bool,
      (S.image fun g (i : Fin n) => g (x i)).sup' hVne
        (fun v => |∑ i, boolSign (e i) * v i|) =
      S.sup' hSne fun g => |∑ i, boolSign (e i) * g (x i)| := fun e => by
    rw [Finset.sup'_image]
    rfl
  simp only [hmS] at hmax
  have hm0 : ∀ e : Fin n → Bool, 0 ≤ S.sup' hSne fun g => |∑ i, boolSign (e i) * g (x i)| :=
    fun e => (abs_nonneg _).trans
      (Finset.le_sup' (fun g : 𝒳 → ℝ => |∑ i, boolSign (e i) * g (x i)|) hSne.choose_spec)
  have hpt := symmetrizedSup_le_of_net hn x h𝓑m hSne (fun g hg => h𝓑m g (hS hg)) hε hnet
  -- averaging over the signs
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  calc ∫⁻ e, symmetrizedSup 𝓑 n (x, e) ∂(rademacherMeasure n)
      ≤ ∫⁻ e, ENNReal.ofReal (ε + (n : ℝ)⁻¹ *
          S.sup' hSne fun g => |∑ i, boolSign (e i) * g (x i)|) ∂(rademacherMeasure n) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool, (ε + (n : ℝ)⁻¹ *
          S.sup' hSne fun g => |∑ i, boolSign (e i) * g (x i)|)) := by
        rw [lintegral_rademacherMeasure_eq_inv_mul_sum, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos hpow, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_sum_of_nonneg fun e _ => by have := hm0 e; positivity]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hcardB : ((2 : ℝ) ^ n)⁻¹ * ∑ _e : Fin n → Bool, ε = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
        rw [Finset.sum_add_distrib, mul_add, hcardB, ← Finset.mul_sum, mul_left_comm]
        have hlog : Real.log (2 * (S.image fun g (i : Fin n) => g (x i)).card) ≤
            Real.log (2 * N) := by
          have h1 : (0 : ℝ) < (S.image fun g (i : Fin n) => g (x i)).card := by
            exact_mod_cast hVne.card_pos
          exact Real.log_le_log (by positivity) (by gcongr)
        have hstep := hmax.trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2 * Real.log
            (2 * (S.image fun g (i : Fin n) => g (x i)).card) ≤ 2 * Real.log (2 * N) by linarith))
            hσ.le)
        have hfin : (n : ℝ)⁻¹ * (M * √n * √(2 * Real.log (2 * N))) =
            M * √(2 * Real.log (2 * N)) / √n := by
          calc (n : ℝ)⁻¹ * (M * √n * √(2 * Real.log (2 * N)))
              = M * √(2 * Real.log (2 * N)) * (√n / n) := by ring
            _ = M * √(2 * Real.log (2 * N)) / √n := by
                rw [Real.sqrt_div_self', mul_one_div]
        calc ε + (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool,
              S.sup' hSne fun g => |∑ i, boolSign (e i) * g (x i)|)
            ≤ ε + (n : ℝ)⁻¹ * (M * √n * √(2 * Real.log (2 * N))) := by gcongr
          _ = _ := by rw [hfin]

/-! ### Convergence in mean for a uniformly bounded class -/

omit [MeasurableSpace 𝒳] in
/-- `‖n⁻¹ ∑ εᵢ f(xᵢ)‖_𝓑 ≤ M` for a class bounded by `M` at the sample points. -/
theorem symmetrizedSup_le_of_abs_le {n : ℕ} (hn : 0 < n) {𝓑 : Set (𝒳 → ℝ)} {M : ℝ}
    {x : Fin n → 𝒳} (h𝓑M : ∀ f ∈ 𝓑, ∀ i, |f (x i)| ≤ M) (e : Fin n → Bool) :
    symmetrizedSup 𝓑 n (x, e) ≤ ENNReal.ofReal M := by
  unfold symmetrizedSup
  refine iSup₂_le fun f hf => ?_
  show ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * f (x i)‖ₑ ≤ _
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsgn : ∀ i, |boolSign (e i)| = 1 := fun i => by cases e i <;> simp [boolSign]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (n : ℝ)⁻¹ * |∑ i, boolSign (e i) * f (x i)| ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, hsgn, one_mul]
        exact h𝓑M f hf i
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- A packing number that does not exceed `exp(δ n)` is at most `⌊exp(δ n)⌋`. -/
theorem le_floor_of_not_lt_ofReal {D : ℕ∞} {t : ℝ} (ht : 0 ≤ t)
    (h : ¬ ENNReal.ofReal t < (D : ℝ≥0∞)) : D ≤ (⌊t⌋₊ : ℕ∞) := by
  push Not at h
  induction D using ENat.recTopCoe with
  | top => simp at h
  | coe k =>
      have hk : (k : ℝ) ≤ t := by
        rw [← ENNReal.ofReal_le_ofReal_iff ht, ENNReal.ofReal_natCast]
        exact_mod_cast h
      exact_mod_cast Nat.le_floor hk

/-- `log (2 ⌊exp(δ n)⌋) ≤ log 2 + δ n`. -/
private theorem log_two_mul_floor_exp_le {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    Real.log (2 * (⌊Real.exp (δ * n)⌋₊ : ℝ)) ≤ Real.log 2 + δ * n := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp (δ * n)⌋₊ := by
    exact_mod_cast Nat.le_floor (by
      simpa using Real.one_le_exp (by positivity : (0 : ℝ) ≤ δ * n))
  calc Real.log (2 * (⌊Real.exp (δ * n)⌋₊ : ℝ)) ≤ Real.log (2 * Real.exp (δ * n)) :=
        Real.log_le_log (by positivity) (by gcongr; exact Nat.floor_le (by positivity))
    _ = Real.log 2 + δ * n := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

/-- **Convergence in mean of the symmetrized supremum** (proof of Theorem 2.4.3, p. 186,
fixed `M`): for a class of measurable functions bounded by `M` and satisfying the random `L₁`
entropy condition, `E_X E_ε ‖n⁻¹ ∑ εᵢ f(Xᵢ)‖_𝓑 → 0`. The book argues with convergence in
probability and dominated convergence; here the bound is integrated directly. -/
theorem tendsto_lintegral_symmetrizedSup_of_hasRandomL1Entropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓑 : Set (𝒳 → ℝ)} (h𝓑m : ∀ f ∈ 𝓑, Measurable f) {M : ℝ}
    (hM : 0 < M) (h𝓑M : ∀ f ∈ 𝓑, ∀ z, |f z| ≤ M) (hent : HasRandomL1Entropy P 𝓑) :
    Tendsto (fun n => ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓑 n (x, e) ∂(rademacherMeasure n)
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = r / 3 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (r / (3 * M)) ^ 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = a / 4 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  -- the bad event has small outer probability
  have hbad := hent ε hε δ hδ
  have hev1 : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal M * Measure.pi (fun _ : Fin n => P)
      {x : Fin n → 𝒳 | ENNReal.ofReal (Real.exp (δ * n)) <
        (lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓑 : ℝ≥0∞)} ≤
      ENNReal.ofReal ε := by
    have ht := ENNReal.Tendsto.const_mul hbad (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal M)
    rw [mul_zero] at ht
    exact (ENNReal.tendsto_nhds_zero.1 ht) _ (ENNReal.ofReal_pos.2 hε)
  -- the deterministic part of the bound is small for large `n`
  have hev2 : ∀ᶠ n : ℕ in atTop, M * √(2 * (Real.log 2 + δ * n)) / √n ≤ ε := by
    have hlim : Tendsto (fun n : ℕ => 2 * Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [(hlim.eventually (gt_mem_nhds (show (0 : ℝ) < a / 2 by positivity))),
      eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hsq : √(2 * (Real.log 2 + δ * n)) / √n = √(2 * Real.log 2 / n + 2 * δ) := by
      rw [← Real.sqrt_div' _ hnR.le]
      congr 1
      field_simp
    rw [mul_div_assoc, hsq]
    have hle : 2 * Real.log 2 / n + 2 * δ ≤ a := by rw [hδdef]; linarith
    calc M * √(2 * Real.log 2 / n + 2 * δ) ≤ M * √a := by gcongr
      _ = ε := by
          rw [hadef, Real.sqrt_sq (by positivity), hεdef]
          field_simp
  filter_upwards [hev1, hev2, eventually_gt_atTop 0] with n hn1 hn2 hn0
  obtain ⟨B, hBdef⟩ : ∃ B : Set (Fin n → 𝒳), B = {x : Fin n → 𝒳 |
      ENNReal.ofReal (Real.exp (δ * n)) <
        (lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓑 : ℝ≥0∞)} := ⟨_, rfl⟩
  rw [← hBdef] at hn1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ε + M * √(2 * (Real.log 2 + δ * n)) / √n := ⟨_, rfl⟩
  have hpt : ∀ x, ∫⁻ e, symmetrizedSup 𝓑 n (x, e) ∂(rademacherMeasure n) ≤
      ENNReal.ofReal c + (toMeasurable (Measure.pi fun _ : Fin n => P) B).indicator
        (fun _ => ENNReal.ofReal M) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem (subset_toMeasurable _ B hx)]
      refine le_add_left ?_
      calc ∫⁻ e, symmetrizedSup 𝓑 n (x, e) ∂(rademacherMeasure n)
          ≤ ∫⁻ _e, ENNReal.ofReal M ∂(rademacherMeasure n) :=
            lintegral_mono fun e => symmetrizedSup_le_of_abs_le hn0
              (fun f hf i => h𝓑M f hf (x i)) e
        _ = ENNReal.ofReal M := by rw [lintegral_const, measure_univ, mul_one]
    · refine le_add_right ?_
      rw [hBdef] at hx
      have hD := le_floor_of_not_lt_ofReal (Real.exp_pos _).le hx
      refine (lintegral_symmetrizedSup_le_of_lpPackingNumber_le hn0 x h𝓑m hM
        (fun f hf i => h𝓑M f hf (x i)) hε.le hD).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hcdef]
      gcongr
      exact log_two_mul_floor_exp_le hδ.le n
  calc ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓑 n (x, e) ∂(rademacherMeasure n)
        ∂(Measure.pi fun _ : Fin n => P)
      ≤ ∫⁻ x, (ENNReal.ofReal c + (toMeasurable (Measure.pi fun _ : Fin n => P) B).indicator
          (fun _ => ENNReal.ofReal M) x) ∂(Measure.pi fun _ : Fin n => P) := lintegral_mono hpt
    _ = ENNReal.ofReal c + ENNReal.ofReal M * Measure.pi (fun _ : Fin n => P) B := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const (measurableSet_toMeasurable _ B), measure_toMeasurable]
    _ ≤ ENNReal.ofReal (ε + ε) + ENNReal.ofReal ε := by
        gcongr
        rw [hcdef]; linarith
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) hε.le, hεdef]
        congr 1
        ring
    _ ≤ η := hrη.le

/-- Symmetrization (Lemma 2.3.1, p. 172) and Fubini for a countable class of measurable,
integrable functions: `E ‖ℙₙ − P‖_𝓑 ≤ 2 E_X E_ε ‖n⁻¹ ∑ εᵢ f(Xᵢ)‖_𝓑`. -/
theorem lintegral_empiricalSup_le_two_mul (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓑 : Set (𝒳 → ℝ)} (h𝓑c : 𝓑.Countable) (h𝓑m : ∀ f ∈ 𝓑, Measurable f)
    (h𝓑i : ∀ f ∈ 𝓑, Integrable f P) (n : ℕ) :
    ∫⁻ y, empiricalSup P 𝓑 n y ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓑 n (x, e) ∂(rademacherMeasure n)
        ∂(Measure.pi fun _ : Fin n => P) := by
  have hSm := measurable_symmetrizedSup h𝓑c h𝓑m n
  calc ∫⁻ y, empiricalSup P 𝓑 n y ∂(Measure.pi fun _ : Fin n => P)
      ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓑 n) :=
        lintegral_le_outerLIntegral _ _
    _ ≤ 2 * outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
          (symmetrizedSup 𝓑 n) := outerLIntegral_empiricalSup_le P h𝓑m h𝓑i n
    _ = _ := by rw [outerLIntegral_of_measurable hSm, lintegral_prod _ hSm.aemeasurable]

/-- **Theorem 2.4.3, sufficiency, in mean, for a bounded class**: a countable class of
measurable functions bounded by `M` that satisfies the random `L₁` entropy condition has
`E ‖ℙₙ − P‖_𝓑 → 0`. -/
theorem tendsto_lintegral_empiricalSup_of_bounded (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓑 : Set (𝒳 → ℝ)} (h𝓑c : 𝓑.Countable) (h𝓑m : ∀ f ∈ 𝓑, Measurable f) {M : ℝ}
    (hM : 0 < M) (h𝓑M : ∀ f ∈ 𝓑, ∀ z, |f z| ≤ M) (hent : HasRandomL1Entropy P 𝓑) :
    Tendsto (fun n => ∫⁻ y, empiricalSup P 𝓑 n y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0) := by
  have h𝓑i : ∀ f ∈ 𝓑, Integrable f P := fun f hf =>
    Integrable.of_bound (h𝓑m f hf).aestronglyMeasurable M
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h𝓑M f hf z)
  have h := ENNReal.Tendsto.const_mul (a := 2)
    (tendsto_lintegral_symmetrizedSup_of_hasRandomL1Entropy P h𝓑m hM h𝓑M hent)
    (Or.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => lintegral_empiricalSup_le_two_mul P h𝓑c h𝓑m h𝓑i n

/-! ### Almost sure convergence for a uniformly bounded class -/

/-- `⨆ᵢ ofReal (uᵢ) = ofReal (⨆ᵢ uᵢ)` for a family of reals bounded above. -/
private theorem iSup_ofReal_eq_ofReal_iSup {ι : Type*} (u : ι → ℝ)
    (hb : BddAbove (range u)) : ⨆ i, ENNReal.ofReal (u i) = ENNReal.ofReal (⨆ i, u i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact (Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
      (fun _ _ h => ENNReal.ofReal_le_ofReal h) hb).symm

/-- For `n > 0` and a class bounded by `M`, `‖ℙₙ − P‖_𝓑 = n^{-1/2} sup_{f ∈ 𝓑} |𝔾ₙ f|`. -/
theorem empiricalSup_eq_ofReal (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓑 : Set (𝒳 → ℝ)}
    (h𝓑m : ∀ f ∈ 𝓑, Measurable f) {M : ℝ} (h𝓑M : ∀ f ∈ 𝓑, ∀ z, |f z| ≤ M) {n : ℕ}
    (hn : 0 < n) (y : Fin n → 𝒳) :
    empiricalSup P 𝓑 n y =
      ENNReal.ofReal ((√n)⁻¹ * ⨆ g : 𝓑, |empProc P (g : 𝒳 → ℝ) y|) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : ∀ f ∈ 𝓑, ∀ x x', f x - f x' ≤ 2 * M := fun f hf x x' => by
    have h1 := abs_le.1 (h𝓑M f hf x)
    have h2 := abs_le.1 (h𝓑M f hf x')
    linarith
  have hbdd : BddAbove (range fun g : 𝓑 => (√n)⁻¹ * |empProc P (g : 𝒳 → ℝ) y|) :=
    ⟨(√n)⁻¹ * (√n * (2 * M)), by
      rintro _ ⟨g, rfl⟩
      exact mul_le_mul_of_nonneg_left
        (BoundedDifference.abs_empProc_le (h𝓑m g g.2) (hr g g.2) y) (by positivity)⟩
  have hterm : ∀ f : 𝒳 → ℝ, ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ =
      ENNReal.ofReal ((√n)⁻¹ * |empProc P f y|) := fun f => by
    rw [Real.eNorm_eq_ofReal_abs]
    congr 1
    rw [empProc, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)),
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hnR.le]
  unfold empiricalSup
  simp only [hterm]
  rw [← iSup_subtype'' 𝓑 fun f => ENNReal.ofReal ((√n)⁻¹ * |empProc P f y|),
    iSup_ofReal_eq_ofReal_iSup _ hbdd,
    Real.mul_iSup_of_nonneg (by positivity)]

/-- **Almost sure convergence for a bounded class** (the last step of the sufficiency proof of
Theorem 2.4.3, p. 187). For a countable class of measurable functions bounded by `M`, convergence
in mean `E ‖ℙₙ − P‖_𝓑 → 0` implies `‖ℙₙ − P‖_𝓑 → 0` almost surely on `(𝒳^∞, P^∞)`.
The book derives this from the reverse submartingale property of Lemma 2.4.6; here it follows
from the bounded difference inequality (Theorem 2.15.1, pp. 364–365):
`Pⁿ(|‖𝔾ₙ‖_𝓑 − E‖𝔾ₙ‖_𝓑| ≥ t√n) ≤ 2 exp(−n t²/(2M²))` is summable in `n`, and the Borel–Cantelli
lemma concludes. -/
theorem ae_tendsto_empiricalSup_of_bounded (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓑 : Set (𝒳 → ℝ)} (h𝓑c : 𝓑.Countable) (h𝓑m : ∀ f ∈ 𝓑, Measurable f) {M : ℝ}
    (hM : 0 < M) (h𝓑M : ∀ f ∈ 𝓑, ∀ z, |f z| ≤ M)
    (hmean : Tendsto (fun n => ∫⁻ y, empiricalSup P 𝓑 n y ∂(Measure.pi fun _ : Fin n => P))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => empiricalSup P 𝓑 n (fun i : Fin n => ω i)) atTop
      (𝓝 0) := by
  have hcount : Countable 𝓑 := h𝓑c.to_subtype
  have hr : ∀ f ∈ 𝓑, ∀ x x', f x - f x' ≤ 2 * M := fun f hf x x' => by
    have h1 := abs_le.1 (h𝓑M f hf x)
    have h2 := abs_le.1 (h𝓑M f hf x')
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ∀ n : ℕ, (Fin n → 𝒳) → ℝ,
      T = fun n y => ⨆ g : 𝓑, |empProc P (g : 𝒳 → ℝ) y| := ⟨_, rfl⟩
  have hTm : ∀ n, Measurable (T n) := fun n => by
    rw [hT]
    refine Measurable.iSup fun g => continuous_abs.measurable.comp ?_
    unfold empProc
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      ((h𝓑m g g.2).comp (measurable_pi_apply i)).sub measurable_const)
  have hT0 : ∀ n y, 0 ≤ T n y := fun n y => by
    rw [hT]; exact Real.iSup_nonneg fun g => abs_nonneg _
  have hTb : ∀ n y, T n y ≤ √n * (2 * M) := fun n y => by
    rw [hT]
    exact Real.iSup_le (fun g => BoundedDifference.abs_empProc_le (h𝓑m g g.2) (hr g g.2) y)
      (by positivity)
  have hTi : ∀ n, Integrable (T n) (Measure.pi fun _ : Fin n => P) := fun n =>
    Integrable.of_bound (hTm n).aestronglyMeasurable (√n * (2 * M))
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hT0 n y)]; exact hTb n y)
  have hE : ∀ n, 0 < n → ∀ y, empiricalSup P 𝓑 n y = ENNReal.ofReal ((√n)⁻¹ * T n y) :=
    fun n hn y => by rw [hT]; exact empiricalSup_eq_ofReal P h𝓑m h𝓑M hn y
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ → ℝ, m = fun n => ∫ y, T n y ∂(Measure.pi fun _ : Fin n => P) :=
    ⟨_, rfl⟩
  -- the means `n^{-1/2} E‖𝔾ₙ‖ = E‖ℙₙ − P‖` tend to zero
  have hmean' : Tendsto (fun n : ℕ => (√n)⁻¹ * m n) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmean
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    rw [lintegral_congr fun y => hE n hn y, ← ofReal_integral_eq_lintegral_ofReal
      ((hTi n).const_mul _) (Eventually.of_forall fun y => by
        have := hT0 n y; positivity), integral_const_mul, ENNReal.toReal_ofReal]
    · rw [hmdef]
    · rw [← integral_const_mul]
      exact integral_nonneg fun y => by have := hT0 n y; positivity
  -- the bounded difference inequality and the Borel–Cantelli lemma
  have hBC : ∀ k : ℕ, ∀ᵐ ω ∂canonLaw P, ∀ᶠ n : ℕ in atTop,
      ω ∉ {ω : ℕ → 𝒳 | 1 / ((k : ℝ) + 1) * √(n : ℝ) ≤ |T n (fun i : Fin n => ω i) - m n|} := by
    intro k
    set t : ℝ := 1 / ((k : ℝ) + 1) with htdef
    have ht : 0 < t := by positivity
    set κ : ℝ := t ^ 2 / (2 * M ^ 2) with hκdef
    have hκ : 0 < κ := by positivity
    refine ae_eventually_notMem (ne_top_of_le_ne_top (b := ∑' n : ℕ,
      ENNReal.ofReal (2 * Real.exp (n * -κ))) ?_ (ENNReal.tsum_le_tsum fun n => ?_))
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hκ)).mul_left 2)]
      exact ENNReal.ofReal_ne_top
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine prob_le_one.trans ?_
      rw [ENNReal.one_le_ofReal]
      simp
    have hsub := measure_sample_preimage_le (canonLaw P) canonSample measurable_canonSample
      (iIndepFun_canonSample P) (identDistrib_canonSample P) n
      {y | t * √n ≤ |T n y - m n|}
    rw [map_canonSample P 0] at hsub
    refine hsub.trans ?_
    have hmd := BoundedDifference.measureReal_abs_iSup_abs_empProc_sub_ge_le (P := P) h𝓑c h𝓑m
      (by positivity : (0 : ℝ) < 2 * M) hr hn (by positivity : (0 : ℝ) ≤ t * √n)
    have hset : {y : Fin n → 𝒳 | t * √n ≤ |T n y - m n|} =
        {y | t * √n ≤ |(⨆ g : 𝓑, |empProc P (g : 𝒳 → ℝ) y|) -
          ∫ y', (⨆ g : 𝓑, |empProc P (g : 𝒳 → ℝ) y'|) ∂Measure.pi fun _ : Fin n => P|} := by
      rw [hmdef, hT]
    rw [hset, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (hmd.trans (le_of_eq ?_))
    congr 1
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hκdef]
    field_simp
  rw [← ae_all_iff] at hBC
  filter_upwards [hBC] with ω hω
  have hreal : Tendsto (fun n : ℕ => (√n)⁻¹ * T n (fun i : Fin n => ω i)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ?_, fun a ha => ?_⟩
    · have := hT0 n (fun i : Fin n => ω i); exact ha.trans_le (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos ha)
    filter_upwards [hω k, hmean'.eventually (gt_mem_nhds (half_pos ha)),
      eventually_gt_atTop 0] with n hn1 hn2 hn0
    simp only [not_le] at hn1
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    have h3 : T n (fun i : Fin n => ω i) < m n + 1 / ((k : ℝ) + 1) * √n :=
      by linarith [le_abs_self (T n (fun i : Fin n => ω i) - m n)]
    calc (√n)⁻¹ * T n (fun i : Fin n => ω i) < (√n)⁻¹ * (m n + 1 / ((k : ℝ) + 1) * √n) :=
          mul_lt_mul_of_pos_left h3 (inv_pos.2 hs)
      _ = (√n)⁻¹ * m n + 1 / ((k : ℝ) + 1) := by field_simp
      _ < a / 2 + a / 2 := add_lt_add hn2 hk
      _ = a := add_halves a
  have h := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hE n hn _).symm

/-! ### Truncation -/

/-- **The truncation step** (proof of Theorem 2.4.3, p. 186, and of Theorem 2.10.5, p. 282):
for integrable members bounded by an integrable `H` and a measurable set `A`,
`‖ℙₙ − P‖_𝓕 ≤ ‖ℙₙ − P‖_{𝓕 1_A} + ℙₙ(H 1_{Aᶜ}) + P(H 1_{Aᶜ})`. -/
theorem empiricalSup_le_indicator_add (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) {A : Set 𝒳} (hA : MeasurableSet A) (n : ℕ)
    (y : Fin n → 𝒳) :
    empiricalSup P 𝓕 n y ≤ empiricalSup P ((fun f => A.indicator f) '' 𝓕) n y +
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, Aᶜ.indicator H (y i) + ∫ z, Aᶜ.indicator H z ∂P) := by
  refine iSup₂_le fun f hf => ?_
  have hfA : Integrable (A.indicator f) P := (h𝓕i f hf).indicator hA
  have hfAc : Integrable (Aᶜ.indicator f) P := (h𝓕i f hf).indicator hA.compl
  have hsplit : ∀ z, f z = A.indicator f z + Aᶜ.indicator f z := fun z => by
    rw [← Pi.add_apply, indicator_self_add_compl]
  have hint : ∫ z, f z ∂P = ∫ z, A.indicator f z ∂P + ∫ z, Aᶜ.indicator f z ∂P := by
    rw [← integral_add hfA hfAc]
    exact integral_congr_ae (Eventually.of_forall hsplit)
  have hbd : ∀ z, |Aᶜ.indicator f z| ≤ Aᶜ.indicator H z := fun z => by
    by_cases hz : z ∈ Aᶜ
    · rw [indicator_of_mem hz, indicator_of_mem hz]; exact hH f hf z
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, abs_zero]
  have hPbd : |∫ z, Aᶜ.indicator f z ∂P| ≤ ∫ z, Aᶜ.indicator H z ∂P := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hHi.indicator hA.compl)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hbd z)
  have hdecomp : (n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P) =
      (n : ℝ)⁻¹ * ∑ i, (A.indicator f (y i) - ∫ z, A.indicator f z ∂P) +
      (n : ℝ)⁻¹ * ∑ i, (Aᶜ.indicator f (y i) - ∫ z, Aᶜ.indicator f z ∂P) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hint, hsplit (y i)]
    ring
  have hrest : |(n : ℝ)⁻¹ * ∑ i, (Aᶜ.indicator f (y i) - ∫ z, Aᶜ.indicator f z ∂P)| ≤
      (n : ℝ)⁻¹ * ∑ i, Aᶜ.indicator H (y i) + ∫ z, Aᶜ.indicator H z ∂P := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, abs_zero, zero_add]
      exact (abs_nonneg _).trans hPbd
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ hPbd)
    rw [abs_mul, abs_of_pos (inv_pos.2 hnR)]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hbd (y i))
  rw [hdecomp]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_iSup₂_of_le (f := fun g (_ : g ∈ (fun f => A.indicator f) '' 𝓕) =>
      ‖(n : ℝ)⁻¹ * ∑ i, (g (y i) - ∫ z, g z ∂P)‖ₑ) (A.indicator f) (mem_image_of_mem _ hf)
      le_rfl
  · rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hrest

/-- A sequence dominated, for every `k`, by `vₖ + wₖ` with `vₖ → 0` and `wₖ → cₖ`, `cₖ → 0`,
tends to zero. -/
private theorem tendsto_zero_of_le_add_of_tendsto {u : ℕ → ℝ≥0∞} {v w : ℕ → ℕ → ℝ≥0∞}
    {c : ℕ → ℝ≥0∞} (h : ∀ k, ∀ᶠ n in atTop, u n ≤ v k n + w k n)
    (hv : ∀ k, Tendsto (v k) atTop (𝓝 0)) (hw : ∀ k, Tendsto (w k) atTop (𝓝 (c k)))
    (hc : Tendsto c atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  have hr3 : (0 : ℝ≥0∞) < ENNReal.ofReal (r / 3) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨k, hk⟩ := (hc.eventually (gt_mem_nhds hr3)).exists
  filter_upwards [h k, ENNReal.tendsto_nhds_zero.1 (hv k) _ hr3,
    (hw k).eventually (gt_mem_nhds hk)] with n h1 h2 h3
  calc u n ≤ v k n + w k n := h1
    _ ≤ ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) := add_le_add h2 h3.le
    _ = ENNReal.ofReal (r / 3 + r / 3) := (ENNReal.ofReal_add (by positivity)
        (by positivity)).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ η := hrη.le

/-- The truncation reduction in mean: if `E ‖ℙₙ − P‖_{𝓕 1_{A_k}} → 0` for every `k` and
`P(H 1_{A_kᶜ}) → 0`, then `E ‖ℙₙ − P‖_𝓕 → 0` (proof of Theorem 2.4.3, p. 186). -/
theorem tendsto_lintegral_empiricalSup_of_indicator (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hHi : Integrable H P) (hH0 : ∀ z, 0 ≤ H z) (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z)
    {A : ℕ → Set 𝒳} (hA : ∀ k, MeasurableSet (A k))
    (hAt : Tendsto (fun k => ∫ z, (A k)ᶜ.indicator H z ∂P) atTop (𝓝 0))
    (hk : ∀ k, Tendsto (fun n => ∫⁻ y, empiricalSup P ((fun f => (A k).indicator f) '' 𝓕) n y
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ y, empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0) := by
  have hc : Tendsto (fun k => 2 * ENNReal.ofReal (∫ z, (A k)ᶜ.indicator H z ∂P)) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_ofReal hAt)
      (Or.inr ENNReal.ofNat_ne_top)
    rwa [ENNReal.ofReal_zero, mul_zero] at this
  refine tendsto_zero_of_le_add_of_tendsto (fun k => ?_) hk (fun k => tendsto_const_nhds) hc
  filter_upwards [eventually_gt_atTop 0] with n hn
  set G : 𝒳 → ℝ := (A k)ᶜ.indicator H with hGdef
  have hG0 : ∀ z, 0 ≤ G z := fun z => indicator_nonneg (fun z _ => hH0 z) z
  have hGm : Measurable G := hHm.indicator (hA k).compl
  have hGi : Integrable G P := hHi.indicator (hA k).compl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hofReal : ∀ y : Fin n → 𝒳, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, G (y i) + ∫ z, G z ∂P) =
      (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (G (y i)) + ENNReal.ofReal (∫ z, G z ∂P) := by
    intro y
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hG0 (y i)))
      (integral_nonneg hG0), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun i _ => hG0 (y i)]
  have hmeas : Measurable fun y : Fin n → 𝒳 =>
      (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (G (y i)) + ENNReal.ofReal (∫ z, G z ∂P) :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ENNReal.measurable_ofReal.comp (hGm.comp (measurable_pi_apply i)))).add measurable_const
  calc ∫⁻ y, empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P)
      ≤ ∫⁻ y, (empiricalSup P ((fun f => (A k).indicator f) '' 𝓕) n y +
          ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (G (y i)) + ENNReal.ofReal (∫ z, G z ∂P)))
          ∂(Measure.pi fun _ : Fin n => P) := lintegral_mono fun y => by
        rw [← hofReal]
        exact empiricalSup_le_indicator_add P h𝓕i hHi hH (hA k) n y
    _ = ∫⁻ y, empiricalSup P ((fun f => (A k).indicator f) '' 𝓕) n y
          ∂(Measure.pi fun _ : Fin n => P) + 2 * ENNReal.ofReal (∫ z, G z ∂P) := by
        rw [lintegral_add_right _ hmeas, lintegral_add_right _ measurable_const,
          lintegral_pi_mean P (q := fun z => ENNReal.ofReal (G z))
            (ENNReal.measurable_ofReal.comp hGm) hn, lintegral_const,
          measure_univ, mul_one, ← ofReal_integral_eq_lintegral_ofReal hGi
            (Eventually.of_forall hG0), two_mul]

/-- The truncation reduction almost surely: if `‖ℙₙ − P‖_{𝓕 1_{A_k}} → 0` almost surely for
every `k` and `P(H 1_{A_kᶜ}) → 0`, then `‖ℙₙ − P‖_𝓕 → 0` almost surely on `(𝒳^∞, P^∞)`
(proof of Theorem 2.10.5, p. 282, with the strong law of large numbers for `ℙₙ(H 1_{A_kᶜ})`). -/
theorem ae_tendsto_empiricalSup_of_indicator (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hHi : Integrable H P) (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z)
    {A : ℕ → Set 𝒳} (hA : ∀ k, MeasurableSet (A k))
    (hAt : Tendsto (fun k => ∫ z, (A k)ᶜ.indicator H z ∂P) atTop (𝓝 0))
    (hk : ∀ k, ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => empiricalSup P
      ((fun f => (A k).indicator f) '' 𝓕) n (fun i : Fin n => ω i)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => empiricalSup P 𝓕 n (fun i : Fin n => ω i)) atTop
      (𝓝 0) := by
  have hS : ∀ k, ∀ᵐ ω ∂canonLaw P,
      Tendsto (fun n => empDev P canonSample n ((A k)ᶜ.indicator H) ω) atTop (𝓝 0) := by
    intro k
    have h := ae_tendsto_empDev (μ := canonLaw P) measurable_canonSample
      (fun i j hij => (iIndepFun_canonSample P).indepFun hij) (identDistrib_canonSample P)
      (hHm.indicator (hA k).compl) (by rw [map_canonSample]; exact hHi.indicator (hA k).compl)
    rwa [map_canonSample] at h
  rw [← ae_all_iff] at hk hS
  filter_upwards [hk, hS] with ω h1 h2
  have hc : Tendsto (fun k => ENNReal.ofReal (2 * ∫ z, (A k)ᶜ.indicator H z ∂P)) atTop
      (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hAt.const_mul 2)
    rwa [mul_zero, ENNReal.ofReal_zero] at this
  refine tendsto_zero_of_le_add_of_tendsto (fun k => Eventually.of_forall fun n =>
    empiricalSup_le_indicator_add P h𝓕i hHi hH (hA k) n _) h1 (fun k => ?_) hc
  have hrw : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i : Fin n, (A k)ᶜ.indicator H (ω i) +
      ∫ z, (A k)ᶜ.indicator H z ∂P =
      empDev P canonSample n ((A k)ᶜ.indicator H) ω + 2 * ∫ z, (A k)ᶜ.indicator H z ∂P := by
    intro n
    unfold empDev canonSample
    rw [Fin.sum_univ_eq_sum_range (fun i => (A k)ᶜ.indicator H (ω i)) n]
    ring
  simp only [hrw]
  have := ENNReal.tendsto_ofReal ((h2 k).add_const (2 * ∫ z, (A k)ᶜ.indicator H z ∂P))
  rwa [zero_add] at this

/-! ### Theorem 2.4.3, sufficiency -/

/-- The truncation levels `{F ≤ k + 1}`: `P(H 1{F > k + 1}) → 0` for integrable `H`. -/
theorem tendsto_integral_indicator_compl_le (P : Measure 𝒳) {F H : 𝒳 → ℝ}
    (hFm : Measurable F) (hHm : Measurable H) (hHi : Integrable H P) :
    Tendsto (fun k : ℕ => ∫ z, {z | F z ≤ (k : ℝ) + 1}ᶜ.indicator H z ∂P) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (fun z => |H z|)
    (F := fun k : ℕ => {z | F z ≤ (k : ℝ) + 1}ᶜ.indicator H) (f := fun _ => 0)
    (fun k => (hHm.indicator (measurableSet_le hFm measurable_const).compl).aestronglyMeasurable)
    hHi.abs (fun k => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      by_cases hz : z ∈ {z | F z ≤ (k : ℝ) + 1}ᶜ
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, abs_zero]; exact abs_nonneg _)
    (Eventually.of_forall fun z => by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨k₀, hk₀⟩ := exists_nat_ge (F z)
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have : F z ≤ (k : ℝ) + 1 := by
        have : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      rw [indicator_of_notMem (by simpa using this)])
  simpa using h

omit [MeasurableSpace 𝒳] in
/-- Members of the truncated class are bounded by the level. -/
theorem abs_le_of_mem_truncClass {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {M : ℝ} (hM : 0 ≤ M) :
    ∀ h ∈ truncClass 𝓕 F M, ∀ z, |h z| ≤ M := by
  rintro _ ⟨f, hf, rfl⟩ z
  simp only
  by_cases hz : z ∈ {z | F z ≤ M}
  · rw [indicator_of_mem hz]; exact (hF f hf z).trans hz
  · rw [indicator_of_notMem hz, abs_zero]; exact hM

/-- **Theorem 2.4.3, sufficiency, for a countable class** (p. 186): mean and almost sure
convergence. -/
theorem tendsto_lintegral_and_ae_tendsto_empiricalSup_of_countable (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P)
    (hF : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ F z)
    (hent : ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓖 F M)) :
    Tendsto (fun n => ∫⁻ y, empiricalSup P 𝓖 n y ∂(Measure.pi fun _ : Fin n => P)) atTop
        (𝓝 0) ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => empiricalSup P 𝓖 n (fun i : Fin n => ω i)) atTop
        (𝓝 0) := by
  set H : 𝒳 → ℝ := fun z => max (F z) 0 with hHdef
  have hHm : Measurable H := hFm.max measurable_const
  have hHi : Integrable H P := hFi.sup (integrable_const 0)
  have hH0 : ∀ z, 0 ≤ H z := fun z => le_max_right _ _
  have hH : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ H z := fun g hg z => (hF g hg z).trans (le_max_left _ _)
  have h𝓖i : ∀ g ∈ 𝓖, Integrable g P := fun g hg =>
    hHi.mono' (h𝓖m g hg).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hH g hg z)
  set A : ℕ → Set 𝒳 := fun k => {z | F z ≤ (k : ℝ) + 1} with hAdef
  have hA : ∀ k, MeasurableSet (A k) := fun k => measurableSet_le hFm measurable_const
  have hAt := tendsto_integral_indicator_compl_le P hFm hHm hHi
  have hk1 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have hcount : ∀ k, ((fun f => (A k).indicator f) '' 𝓖).Countable := fun k => h𝓖c.image _
  have hmeas : ∀ k, ∀ h ∈ (fun f => (A k).indicator f) '' 𝓖, Measurable h := by
    rintro k _ ⟨g, hg, rfl⟩
    exact (h𝓖m g hg).indicator (hA k)
  have hbd : ∀ k, ∀ h ∈ (fun f => (A k).indicator f) '' 𝓖, ∀ z, |h z| ≤ (k : ℝ) + 1 :=
    fun k => abs_le_of_mem_truncClass hF (hk1 k).le
  have hmean_k : ∀ k, Tendsto (fun n => ∫⁻ y, empiricalSup P
      ((fun f => (A k).indicator f) '' 𝓖) n y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0) := fun k =>
    tendsto_lintegral_empiricalSup_of_bounded P (hcount k) (hmeas k) (hk1 k) (hbd k)
      (hent _ (hk1 k))
  refine ⟨tendsto_lintegral_empiricalSup_of_indicator P h𝓖i hHm hHi hH0 hH hA hAt hmean_k,
    ae_tendsto_empiricalSup_of_indicator P h𝓖i hHm hHi hH hA hAt fun k =>
      ae_tendsto_empiricalSup_of_bounded P (hcount k) (hmeas k) (hk1 k) (hbd k) (hmean_k k)⟩

/-! ### Pointwise measurable classes -/

/-- If `gₘ → f` pointwise and `P gₘ → P f`, with `gₘ ∈ 𝓖`, then
`|(ℙₙ − P) f| ≤ ‖ℙₙ − P‖_𝓖` at every sample. -/
theorem enorm_mean_le_empiricalSup_of_tendsto (P : Measure 𝒳) {𝓖 : Set (𝒳 → ℝ)}
    {f : 𝒳 → ℝ} {g : ℕ → 𝒳 → ℝ} (hg : ∀ m, g m ∈ 𝓖)
    (hpt : ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    (hint : Tendsto (fun m => ∫ z, g m z ∂P) atTop (𝓝 (∫ z, f z ∂P))) (n : ℕ)
    (y : Fin n → 𝒳) :
    ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ ≤ empiricalSup P 𝓖 n y := by
  have ht : Tendsto (fun m => ‖(n : ℝ)⁻¹ * ∑ i, (g m (y i) - ∫ z, g m z ∂P)‖ₑ) atTop
      (𝓝 ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ) :=
    (continuous_eNorm.tendsto _).comp (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun i _ => (hpt (y i)).sub hint))
  exact le_of_tendsto' ht fun m => le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓖) =>
    ‖(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P)‖ₑ) (g m) (hg m) le_rfl

/-- The same bound along the canonical sequence, for `empDev`. -/
theorem ofReal_abs_empDev_le_of_tendsto (P : Measure 𝒳) {𝓖 : Set (𝒳 → ℝ)}
    {f : 𝒳 → ℝ} {g : ℕ → 𝒳 → ℝ} (hg : ∀ m, g m ∈ 𝓖)
    (hpt : ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    (hint : Tendsto (fun m => ∫ z, g m z ∂P) atTop (𝓝 (∫ z, f z ∂P))) (n : ℕ)
    (ω : ℕ → 𝒳) :
    ENNReal.ofReal |empDev P canonSample n f ω| ≤
      ⨆ h ∈ 𝓖, ENNReal.ofReal |empDev P canonSample n h ω| := by
  have ht : Tendsto (fun m => ENNReal.ofReal |empDev P canonSample n (g m) ω|) atTop
      (𝓝 (ENNReal.ofReal |empDev P canonSample n f ω|)) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_abs.tendsto _).comp ?_)
    unfold empDev
    exact (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => hpt _)).sub hint
  exact le_of_tendsto' ht fun m => le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓖) =>
    ENNReal.ofReal |empDev P canonSample n h ω|) (g m) (hg m) le_rfl

/-- `|(ℙₙ − P) f|` along the canonical sequence, as in `empiricalSup`, for `n > 0`. -/
theorem ofReal_abs_empDev_eq (P : Measure 𝒳) {n : ℕ} (hn : 0 < n) (f : 𝒳 → ℝ)
    (ω : ℕ → 𝒳) :
    ENNReal.ofReal |empDev P canonSample n f ω| =
      ‖(n : ℝ)⁻¹ * ∑ i : Fin n, (f (ω i) - ∫ z, f z ∂P)‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs]
  congr 2
  unfold empDev canonSample
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul,
    Fin.sum_univ_eq_sum_range (fun i => f (ω i)) n]

/-- Pointwise approximation by a countable subclass, with an integrable envelope, gives
approximation of the means (dominated convergence). -/
theorem exists_approx_of_pointwise (P : Measure 𝒳) {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    ∀ f ∈ 𝓕, Measurable f ∧ Integrable f P ∧ ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      (∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z))) ∧
      Tendsto (fun m => ∫ z, g m z ∂P) atTop (𝓝 (∫ z, f z ∂P)) := by
  intro f hf
  obtain ⟨g, hg, hpt⟩ := happrox f hf
  have hfm : Measurable f :=
    measurable_of_tendsto_metrizable (fun m => h𝓖m _ (hg m)) (tendsto_pi_nhds.2 hpt)
  refine ⟨hfm, hFi.mono' hfm.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hF f hf z), g, hg, hpt, ?_⟩
  exact tendsto_integral_of_dominated_convergence F
    (fun m => (h𝓖m _ (hg m)).aestronglyMeasurable) hFi
    (fun m => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hF _ (h𝓖 (hg m)) z)
    (Eventually.of_forall hpt)

/-- For a class approximated pointwise by a countable subclass with an integrable envelope,
`‖ℙₙ − P‖_𝓕 = ‖ℙₙ − P‖_𝓖` at every sample. -/
theorem empiricalSup_eq_of_pointwise (P : Measure 𝒳) {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (n : ℕ)
    (y : Fin n → 𝒳) : empiricalSup P 𝓕 n y = empiricalSup P 𝓖 n y := by
  have h := exists_approx_of_pointwise P h𝓖 h𝓖m happrox hFi hF
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun g hg => ?_)
  · obtain ⟨-, -, g, hg, hpt, hint⟩ := h f hf
    exact enorm_mean_le_empiricalSup_of_tendsto P hg hpt hint n y
  · exact le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓕) =>
      ‖(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P)‖ₑ) g (h𝓖 hg) le_rfl

/-- **Theorem 2.4.3, sufficiency, in mean and almost surely** (p. 186). Let `𝓕` have a
measurable envelope `F` with `P F < ∞`, and let `𝓖 ⊆ 𝓕` be a countable class of measurable
functions such that every `f ∈ 𝓕` is a pointwise limit of a sequence in `𝓖` (the pointwise
measurable classes of Example 2.3.4, p. 174). If the truncated classes
`𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}` satisfy the random `L₁` entropy condition
`n⁻¹ log D(ε, 𝓕_M, L₁(ℙₙ)) → 0` in outer probability for every `ε, M > 0`, then
`E ‖ℙₙ − P‖_𝓕 → 0` and `‖ℙₙ − P‖_𝓕 → 0` almost surely on `(𝒳^∞, P^∞)`.

Deviations from the book: the book assumes `𝓕` is `P`-measurable (Definition 2.3.3, p. 173)
with an envelope satisfying `P* F < ∞`; here the measurability is pointwise separability as
above, and the envelope is measurable (so that `{F ≤ M}` is measurable). Packing numbers
replace covering numbers (equivalent for every `ε`). The almost sure convergence is proved with
the bounded difference inequality and the Borel–Cantelli lemma on the truncated classes,
together with the strong law of large numbers for `ℙₙ F 1{F > M}`, in place of the reverse
submartingale of Lemma 2.4.6. -/
theorem tendsto_lintegral_and_ae_tendsto_empiricalSup_of_hasRandomL1Entropy
    (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hent : ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M)) :
    Tendsto (fun n => ∫⁻ y, empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P)) atTop
        (𝓝 0) ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => empiricalSup P 𝓕 n (fun i : Fin n => ω i)) atTop
        (𝓝 0) := by
  have hcore := tendsto_lintegral_and_ae_tendsto_empiricalSup_of_countable P h𝓖c h𝓖m hFm hFi
    (fun g hg => hF g (h𝓖 hg)) fun M hM => (hent M hM).mono (image_mono h𝓖)
  have hsup := empiricalSup_eq_of_pointwise P h𝓖 h𝓖m happrox hFi hF
  simp only [hsup]
  exact hcore

/-- A class approximated pointwise by a countable subclass `𝓖` of measurable functions, with an
integrable envelope, is `P`-Glivenko–Cantelli as soon as `‖ℙₙ − P‖_𝓖 → 0` almost surely. -/
theorem isGlivenkoCantelli_of_pointwise_of_ae_tendsto (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hae : ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => empiricalSup P 𝓖 n (fun i : Fin n => ω i))
      atTop (𝓝 0)) :
    IsGlivenkoCantelli P 𝓕 := by
  have happ := exists_approx_of_pointwise P h𝓖 h𝓖m happrox hFi hF
  refine ⟨fun f hf => (happ f hf).2.1, fun n ω => ⨆ h ∈ 𝓖,
    ENNReal.ofReal |empDev P canonSample n h ω|, fun n => ?_, fun n ω => ?_, ?_⟩
  · exact Measurable.biSup _ h𝓖c fun h hh => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_empDev P measurable_canonSample n (h𝓖m h hh)))
  · refine iSup₂_le fun f hf => ?_
    obtain ⟨-, -, g, hg, hpt, hint⟩ := happ f hf
    exact ofReal_abs_empDev_le_of_tendsto P hg hpt hint n ω
  · filter_upwards [hae] with ω hω
    refine hω.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [ofReal_abs_empDev_eq P hn]
    rfl

/-- **Theorem 2.4.3, sufficiency** (p. 186): under the hypotheses of
`tendsto_lintegral_and_ae_tendsto_empiricalSup_of_hasRandomL1Entropy` (a pointwise measurable
class with a measurable integrable envelope `F` whose truncations `𝓕_M` satisfy the random `L₁`
entropy condition), `𝓕` is `P`-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_of_hasRandomL1Entropy (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hent : ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M)) :
    IsGlivenkoCantelli P 𝓕 :=
  isGlivenkoCantelli_of_pointwise_of_ae_tendsto P h𝓖 h𝓖c h𝓖m happrox hFi hF
    (tendsto_lintegral_and_ae_tendsto_empiricalSup_of_countable P h𝓖c h𝓖m hFm hFi
      (fun g hg => hF g (h𝓖 hg)) fun M hM => (hent M hM).mono (image_mono h𝓖)).2

/-- **Theorem 2.4.3, sufficiency, for a countable class** (p. 186): a countable class of
measurable functions with a measurable integrable envelope `F` whose truncations `𝓕_M` satisfy
the random `L₁` entropy condition is `P`-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_of_hasRandomL1Entropy_of_countable (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hent : ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M)) :
    IsGlivenkoCantelli P 𝓕 :=
  isGlivenkoCantelli_of_hasRandomL1Entropy P subset_rfl h𝓕c h𝓕m
    (fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩) hFm hFi hF hent

/-! ### The untruncated entropy condition -/

/-- Truncation does not increase packing numbers (Problem 2.4.2, p. 189):
`D(ε, 𝓕_M, L_r(Q)) ≤ D(ε, 𝓕, L_r(Q))`. -/
theorem lpPackingNumber_truncClass_le (r : ℝ≥0∞) (Q : Measure 𝒳) (ε : ℝ≥0∞)
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (M : ℝ) : lpPackingNumber r Q ε (truncClass 𝓕 F M) ≤ lpPackingNumber r Q ε 𝓕 := by
  classical
  have hA : MeasurableSet {z | F z ≤ M} := measurableSet_le hFm measurable_const
  let φ : (𝒳 → ℝ) → (𝒳 → ℝ) := fun h =>
    if hh : h ∈ truncClass 𝓕 F M then hh.choose else h
  have hφ : ∀ h ∈ truncClass 𝓕 F M, φ h ∈ 𝓕 ∧ {z | F z ≤ M}.indicator (φ h) = h :=
    fun h hh => by
      simp only [φ, hh, ↓reduceDIte]
      exact hh.choose_spec
  refine lpPackingNumber_le_of_mapsTo φ (fun h hh => (hφ h hh).1) fun h hh h' hh' hlt => ?_
  obtain ⟨ha𝓕, ha⟩ := hφ h hh
  obtain ⟨hb𝓕, hb⟩ := hφ h' hh'
  generalize φ h = a at ha𝓕 ha ⊢
  generalize φ h' = b at hb𝓕 hb ⊢
  subst ha hb
  refine hlt.trans_le (eLpNorm_mono
    (((h𝓕m a ha𝓕).indicator hA).sub ((h𝓕m b hb𝓕).indicator hA)).aestronglyMeasurable
    fun z => ?_)
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hz : z ∈ {z | F z ≤ M}
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, sub_zero, abs_zero]
    exact abs_nonneg _

/-- The random `L₁` entropy condition passes to the truncated classes. -/
theorem HasRandomL1Entropy.truncate {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (h : HasRandomL1Entropy P 𝓕) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (M : ℝ) : HasRandomL1Entropy P (truncClass 𝓕 F M) := by
  intro ε hε δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε δ hδ)
    (fun _ => zero_le) fun n => measure_mono fun x hx => ?_
  simp only [mem_ofPred_eq] at hx ⊢
  exact hx.trans_le (ENat.toENNReal_le.2 (lpPackingNumber_truncClass_le _ _ _ h𝓕m hFm M))

/-- **Theorem 2.4.3, last assertion** (p. 186): a pointwise measurable class with a measurable
integrable envelope is `P`-Glivenko–Cantelli if `log D(ε, 𝓕, L₁(ℙₙ)) = o_P(n)` for every
`ε > 0`. -/
theorem isGlivenkoCantelli_of_hasRandomL1Entropy_self (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hent : HasRandomL1Entropy P 𝓕) : IsGlivenkoCantelli P 𝓕 :=
  isGlivenkoCantelli_of_hasRandomL1Entropy P h𝓖 h𝓖c h𝓖m happrox hFm hFi hF fun M _ =>
    hent.truncate (fun f hf => (exists_approx_of_pointwise P h𝓖 h𝓖m happrox hFi hF f hf).1)
      hFm M

/-! ### Non-vacuity -/

/-- Packing numbers bounded uniformly in the sample give the random `L₁` entropy condition. -/
theorem hasRandomL1Entropy_of_forall_lpPackingNumber_le (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n (x : Fin n → 𝒳),
      lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓕 ≤ K) :
    HasRandomL1Entropy P 𝓕 := by
  intro ε hε δ hδ
  obtain ⟨K, hK⟩ := h ε hε
  have hev : ∀ᶠ n : ℕ in atTop, (K : ℝ) ≤ Real.exp (δ * n) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((K : ℝ) / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (K : ℝ) ≤ δ * n := by
      rw [div_le_iff₀ hδ] at hN
      nlinarith
    linarith [Real.add_one_le_exp (δ * n)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  symm
  refine Eq.trans ?_ (measure_empty (μ := Measure.pi fun _ : Fin n => P))
  apply congrArg (fun s => (Measure.pi fun _ : Fin n => P) s)
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  calc (lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓕 : ℝ≥0∞)
      ≤ (K : ℝ≥0∞) := by exact_mod_cast hK n x
    _ = ENNReal.ofReal K := (ENNReal.ofReal_natCast K).symm
    _ ≤ ENNReal.ofReal (Real.exp (δ * n)) := ENNReal.ofReal_le_ofReal hn

/-- The packing numbers of a finite class are bounded by its cardinality. -/
theorem lpPackingNumber_le_card_of_finite {r : ℝ≥0∞} {Q : Measure α} {ε : ℝ≥0∞}
    {𝓕 : Set (α → ℝ)} (h : 𝓕.Finite) : lpPackingNumber r Q ε 𝓕 ≤ h.toFinset.card :=
  iSup_le fun _ => iSup_le fun hS => iSup_le fun _ => by
    rw [← h.encard_eq_coe_toFinset_card]
    exact encard_le_encard hS

/-- **Non-vacuity of Theorem 2.4.3**: every finite class of measurable functions with a
measurable integrable envelope satisfies the hypotheses of
`isGlivenkoCantelli_of_hasRandomL1Entropy_of_countable` (the packing numbers of the truncated
classes are bounded by the cardinality of the class), so it is `P`-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_of_finite (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : 𝓕.Finite) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsGlivenkoCantelli P 𝓕 :=
  isGlivenkoCantelli_of_hasRandomL1Entropy_of_countable P h𝓕.countable h𝓕m hFm hFi hF
    fun _ _ => hasRandomL1Entropy_of_forall_lpPackingNumber_le P fun _ _ =>
      ⟨_, fun _ _ => lpPackingNumber_le_card_of_finite (h𝓕.image _)⟩

/-- Packing numbers for the zero measure (the empirical measure of the empty sample): every
separated set has at most one element. -/
theorem lpPackingNumber_zero_le_one {r : ℝ≥0∞} {ε : ℝ≥0∞} {𝓕 : Set (α → ℝ)} :
    lpPackingNumber r (0 : Measure α) ε 𝓕 ≤ (1 : ℕ) := by
  refine lpPackingNumber_le_of_forall_finset fun S _ hsep => Finset.card_le_one.2 fun a ha b hb =>
    by_contra fun hne => ?_
  have := hsep ha hb hne
  simp at this

/-- The `L₁` packing numbers of the half-lines `{1_{(−∞, t]} : t ∈ ℝ}` are bounded uniformly in
the sample: `D(ε, 𝓕, L₁(ℙₙ)) ≤ ⌈8e / min(ε, 1/2)⌉` (Theorem 2.6.4 with `V = 1`, `r = 1`, and
`vcDim_Iic_le_one`). -/
theorem lpPackingNumber_Iic_le {ε : ℝ} (hε : 0 < ε) {n : ℕ} (x : Fin n → ℝ) :
    lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε)
        (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) ≤
      (max ⌈2 * (4 * Real.exp 1) * (1 / min ε (1 / 2))⌉₊ 1 : ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empiricalMeasure_zero]
    exact lpPackingNumber_zero_le_one.trans (by exact_mod_cast le_max_right _ _)
  have := isProbabilityMeasure_empiricalMeasure x hn
  set ε' : ℝ := min ε (1 / 2) with hε'def
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hV : ∀ s : Finset ℝ, Shatters (range (Iic : ℝ → Set ℝ)) s → s.card ≤ 1 := fun s hs => by
    have h1 := (card_le_vcDim hs).trans (vcDim_Iic_le_one (α := ℝ))
    exact_mod_cast h1
  have hmeas : ∀ C ∈ range (Iic : ℝ → Set ℝ), MeasurableSet C := by
    rintro _ ⟨t, rfl⟩
    exact measurableSet_Iic
  have h := setPackingNumber_le_haussler (empiricalMeasure x) _ hmeas hV (r := 1) le_rfl
    hε'0 hε'1
  have himg : (fun C : Set ℝ => C.indicator (1 : ℝ → ℝ)) '' range (Iic : ℝ → Set ℝ) =
      range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ) := by
    rw [← range_comp]; rfl
  rw [setPackingNumber, ENNReal.ofReal_one, himg] at h
  simp only [Nat.cast_one, one_mul, pow_one, Real.rpow_one] at h
  have hanti := lpPackingNumber_anti (r := 1) (Q := empiricalMeasure x)
    (𝓕 := range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ))
    (ENNReal.ofReal_le_ofReal (min_le_left ε (1 / 2)))
  refine hanti.trans (ENat.toENNReal_le.1 ?_)
  refine h.trans (le_trans ?_ (ENat.toENNReal_le.2 (Nat.cast_le.2 (le_max_left _ 1))))
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by simpa [mul_assoc] using Nat.le_ceil _)

/-- **Example: the classical Glivenko–Cantelli theorem** through Theorem 2.4.3 (pp. 185–186,
Example 2.4.2 and the remark after Theorem 2.4.3): for every probability measure `P` on `ℝ`, the
half-lines `{1_{(−∞, t]} : t ∈ ℝ}` form a `P`-Glivenko–Cantelli class. The hypotheses of
`isGlivenkoCantelli_of_hasRandomL1Entropy_self` hold with `𝓖` the rational half-lines (right
limits give pointwise approximation) and `F = 1`; the random entropy condition follows from the
sample-uniform VC bound `lpPackingNumber_Iic_le`. -/
theorem isGlivenkoCantelli_Iic (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsGlivenkoCantelli P (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) := by
  refine isGlivenkoCantelli_of_hasRandomL1Entropy_self P (𝓖 := range fun q : ℚ =>
    (Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) ?_ (countable_range _) ?_ ?_ (F := fun _ => 1)
    measurable_const (integrable_const 1) ?_ ?_
  · rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩
  · rintro _ ⟨q, rfl⟩; exact measurable_const.indicator measurableSet_Iic
  · rintro _ ⟨t, rfl⟩
    have hq : ∀ m : ℕ, ∃ q : ℚ, t < q ∧ (q : ℝ) < t + 1 / ((m : ℝ) + 1) := fun m =>
      exists_rat_btwn (lt_add_of_pos_right t (by positivity))
    choose q hq1 hq2 using hq
    refine ⟨fun m => (Iic (q m : ℝ)).indicator 1, fun m => ⟨q m, rfl⟩, fun z => ?_⟩
    show Tendsto (fun m => (Iic (q m : ℝ)).indicator (1 : ℝ → ℝ) z) atTop
      (𝓝 ((Iic t).indicator (1 : ℝ → ℝ) z))
    by_cases hz : z ≤ t
    · have : ∀ m, (Iic (q m : ℝ)).indicator (1 : ℝ → ℝ) z = 1 := fun m =>
        indicator_of_mem (show z ∈ Iic (q m : ℝ) from hz.trans (hq1 m).le) _
      simp only [this, indicator_of_mem (show z ∈ Iic t from hz), Pi.one_apply]
      exact tendsto_const_nhds
    · push Not at hz
      rw [indicator_of_notMem (show z ∉ Iic t from not_le.2 hz)]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) := by
        gcongr
      have : (q m : ℝ) < z := by linarith [hq2 m]
      rw [indicator_of_notMem (show z ∉ Iic (q m : ℝ) from not_le.2 this)]
  · rintro _ ⟨t, rfl⟩ z
    by_cases hz : z ∈ Iic t
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  · exact hasRandomL1Entropy_of_forall_lpPackingNumber_le P fun ε hε =>
      ⟨_, fun n x => lpPackingNumber_Iic_le hε x⟩

end EmpiricalProcess
