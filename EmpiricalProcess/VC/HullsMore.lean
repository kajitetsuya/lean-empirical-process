/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.HullEntropy
import EmpiricalProcess.Entropy.Haussler

/-!
# Entropy of symmetric convex hulls and of VC-hull classes

van der Vaart and Wellner (2023), §2.6.3 (pp. 207–210): the extension of Theorem 2.6.9 to the
symmetric convex hull (p. 209, after the proof of Theorem 2.6.9) and Corollary 2.6.12 (p. 210),
both in `L₂(Q)`.

## Main results

* Packing numbers of unions, reflections and singletons (`lpPackingNumber_union_le`,
  `lpPackingNumber_neg_le`, `lpPackingNumber_le_one_of_subsingleton`), and of a class that is
  approximated by another one (`lpPackingNumber_add_two_mul_le`).
* `sconv_lpPackingNumber_le_of_envelope`: **Theorem 2.6.9, `r = 2`, for `sconv 𝓕`** (p. 209). If
  `D(ε‖F‖_{Q,2}, 𝓕, L₂(Q)) ≤ C (1/ε)^V`, then
  `log D(ε‖F‖_{Q,2}, sconv 𝓕, L₂(Q)) ≤ K (1/ε)^{2V/(V+2)}` with `K` depending on `C` and `V`.
* `lpPackingNumber_le_of_tendsto_sconv`: **Corollary 2.6.12** (p. 210). If every `f ∈ 𝓕` is a
  pointwise limit of a sequence in `sconv 𝓖`, `𝓖` a VC-subgraph class of measurable functions
  whose subgraphs shatter no set of more than `V ≥ 1` points, with measurable envelope `G ≥ 0`,
  `G ∈ L₂(Q)`, then for every probability measure `Q` and `0 < ε ≤ 1`,
  `log D(ε‖G‖_{Q,2}, 𝓕, L₂(Q)) ≤ K(V) (1/ε)^{2V/(V+1)}`.

## Deviations from the book

* As elsewhere in the library, bounds are for packing numbers, which bound covering numbers.
  In particular the hypothesis of Theorem 2.6.9 is a packing hypothesis, which is stronger than
  the book's covering hypothesis; the two agree up to a constant, since `D(ε) ≤ N(ε/2)` turns the
  book's constant `C` into `C·2^V`.
* **Exponent of Corollary 2.6.12 (book error).** The book prints the exponent `2V/(2V + 1)`,
  with `V` the VC-dimension of `𝓖`. This is false. For `V = 1`, the class
  `sconv{1_{(−∞,t]} : t ∈ ℝ}` under the uniform law on `[0, 1]` contains the monotone step
  functions, whose `L₂`-entropy is of order `1/ε` (a Varshamov–Gilbert argument), while
  `2V/(2V + 1) = 2/3 < 1`. The route the book indicates (Theorem 2.6.7 gives polynomial exponent
  `2V` in `L₂(Q)`, and Theorem 2.6.9 turns exponent `W` into `2W/(W + 2)`) gives
  `2·2V/(2V + 2) = 2V/(V + 1)`, the exponent here; by the same example it is sharp for `V = 1`.
* In Corollary 2.6.12 the constant depends only on `V` (as in the book). The case
  `‖G‖_{Q,2} = 0` is included.
* The book's "covering numbers of `𝓕 ∪ −𝓕 ∪ {0}` are at most twice those of `𝓕` plus 1"
  is used in the packing form; with the library's encoding of the hypothesis the constant `C`
  becomes `5C`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Pointwise

variable {α : Type*} [MeasurableSpace α] {Q : Measure α}

/-! ### Packing numbers of unions, reflections and approximated classes -/

section Packing

variable {r : ℝ≥0∞} {ε : ℝ≥0∞}

/-- A finite separated subset of `𝓕` has at most `D(ε, 𝓕, L_r(Q))` members. -/
theorem card_le_lpPackingNumber_of_pairwise {𝓕 : Set (α → ℝ)} (S : Finset (α → ℝ))
    (hS : (S : Set (α → ℝ)) ⊆ 𝓕)
    (hsep : (S : Set (α → ℝ)).Pairwise fun f g => ε < eLpNorm (f - g) r Q) :
    (S.card : ℕ∞) ≤ lpPackingNumber r Q ε 𝓕 := by
  rw [← Set.encard_coe_eq_coe_finsetCard]
  exact le_iSup₂_of_le (S : Set (α → ℝ)) hS (le_iSup_of_le hsep le_rfl)

/-- Packing numbers are subadditive under unions: `D(ε, A ∪ B) ≤ D(ε, A) + D(ε, B)`. -/
theorem lpPackingNumber_union_le {A B : Set (α → ℝ)} {a b : ℕ}
    (hA : lpPackingNumber r Q ε A ≤ a) (hB : lpPackingNumber r Q ε B ≤ b) :
    lpPackingNumber r Q ε (A ∪ B) ≤ (a + b : ℕ) := by
  classical
  refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
  have h1 : (S.filter (· ∈ A)).card ≤ a := by
    have := card_le_lpPackingNumber_of_pairwise (𝓕 := A) (S.filter (· ∈ A))
      (fun f hf => (Finset.mem_filter.1 hf).2)
      (hsep.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    exact_mod_cast this.trans hA
  have h2 : (S.filter (· ∉ A)).card ≤ b := by
    have := card_le_lpPackingNumber_of_pairwise (𝓕 := B) (S.filter (· ∉ A))
      (fun f hf => by
        obtain ⟨hfS, hfA⟩ := Finset.mem_filter.1 hf
        exact (hS hfS).resolve_left hfA)
      (hsep.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    exact_mod_cast this.trans hB
  have := Finset.card_filter_add_card_filter_not (s := S) (fun f => f ∈ A)
  omega

/-- Reflection `f ↦ −f` preserves packing numbers. -/
theorem lpPackingNumber_neg_le {A : Set (α → ℝ)} {a : ℕ} (hA : lpPackingNumber r Q ε A ≤ a) :
    lpPackingNumber r Q ε (-A) ≤ a := by
  classical
  refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
  have := card_le_lpPackingNumber_of_pairwise (r := r) (Q := Q) (ε := ε) (𝓕 := A)
    (S.image fun f => -f) ?_ ?_
  · rw [Finset.card_image_of_injective _ neg_injective] at this
    exact_mod_cast this.trans hA
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    exact Set.mem_neg.1 (hS hg)
  · intro f hf g hg hfg
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
    have := hsep hf' hg' (fun h => hfg (by rw [h]))
    rwa [show -f' - -g' = -(f' - g') by abel, eLpNorm_neg]

/-- A class with at most one member has packing number at most `1`. -/
theorem lpPackingNumber_le_one_of_subsingleton {A : Set (α → ℝ)} (hA : A.Subsingleton) :
    lpPackingNumber r Q ε A ≤ (1 : ℕ) :=
  lpPackingNumber_le_of_forall_finset fun _ hS _ =>
    Finset.card_le_one.2 fun _ hf _ hg => hA (hS hf) (hS hg)

/-- **Packing numbers of an approximated class.** If every member of `A` is within `δ` of a
member of `B` in `L_r(Q)`, `r ≥ 1`, then `D(ε + 2δ, A) ≤ D(ε, B)`. In particular this applies
when `A` lies in the `L_r(Q)`-closure of `B` (used for Corollary 2.6.12, p. 210). -/
theorem lpPackingNumber_add_two_mul_le (hr : 1 ≤ r) {A B : Set (α → ℝ)} {δ : ℝ≥0∞}
    (h : ∀ f ∈ A, ∃ g ∈ B, eLpNorm (f - g) r Q ≤ δ) {M : ℕ}
    (hB : lpPackingNumber r Q ε B ≤ M) : lpPackingNumber r Q (ε + 2 * δ) A ≤ M := by
  classical
  refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
  choose! g hgB hgd using h
  have key : ∀ f ∈ S, ∀ f' ∈ S, f ≠ f' → ε < eLpNorm (g f - g f') r Q := by
    intro f hf f' hf' hne
    have h1 := hsep hf hf' hne
    by_contra hle
    push Not at hle
    have hfA := hS hf
    have hf'A := hS hf'
    have htri : eLpNorm (f - f') r Q ≤ eLpNorm (f - g f) r Q + eLpNorm (g f - g f') r Q +
        eLpNorm (g f' - f') r Q := by
      have e : f - f' = (f - g f) + (g f - g f') + (g f' - f') := by abel
      rw [e]
      exact (eLpNorm_add_le hr).trans (add_le_add (eLpNorm_add_le hr) le_rfl)
    have : eLpNorm (f - f') r Q ≤ ε + 2 * δ := by
      calc eLpNorm (f - f') r Q ≤ _ := htri
        _ ≤ δ + ε + δ := by
            refine add_le_add (add_le_add (hgd f hfA) hle) ?_
            rw [eLpNorm_sub_comm]
            exact hgd f' hf'A
        _ = ε + 2 * δ := by ring
    exact absurd h1 (not_lt.2 this)
  have hinj : Set.InjOn g S := by
    intro f hf f' hf' heq
    by_contra hne
    have := key f hf f' hf' hne
    rw [heq, sub_self, eLpNorm_zero] at this
    exact ENNReal.not_lt_zero this
  have hcard := card_le_lpPackingNumber_of_pairwise (r := r) (Q := Q) (ε := ε) (𝓕 := B)
    (S.image g) ?_ ?_
  · rw [Finset.card_image_of_injOn hinj] at hcard
    exact_mod_cast hcard.trans hB
  · intro b hb
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hb
    exact hgB f (hS hf)
  · intro b hb b' hb' hne
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hb'
    exact key f hf f' hf' (fun h => hne (by rw [h]))

end Packing

/-! ### Theorem 2.6.9 for the symmetric convex hull -/

/-- **Theorem 2.6.9, `r = 2`, for the symmetric convex hull** (van der Vaart and Wellner 2023,
p. 209, the paragraph after the proof of Theorem 2.6.9). Let `𝓕` be a class of a.e.-measurable
functions with envelope `F ∈ L₂(Q)` (`|f| ≤ F`; `Q` any measure) such that, for `0 < ε < 1`,
`D(ε‖F‖_{Q,2}, 𝓕, L₂(Q))` is at most every natural number `≥ C ε^{-V}` (`C ≥ 1`, `V > 0`).
This packing hypothesis (`hpack`) is stronger than the book's covering hypothesis; they agree up
to a constant, since `D(ε) ≤ N(ε/2)` turns the book's `C` into `C·2^V`. Then for `0 < ε ≤ 1`,
`log D(ε‖F‖_{Q,2}, sconv 𝓕, L₂(Q)) ≤ K (1/ε)^{2V/(V+2)}`, with
`K = hullEntropyConst V · (2 (5C)^{1/V})^{2V/(V+2)}` (library's constant).

As in the book, the proof applies Theorem 2.6.9 (`convexHull_lpPackingNumber_le_of_envelope`) to
`𝓕 ∪ −𝓕 ∪ {0}`, whose packing numbers are at most `2 D + 1 ≤ 5 C ε^{-V}`, with envelope `|F|`,
and uses `sconv 𝓕 ⊆ conv(𝓕 ∪ −𝓕 ∪ {0})` (`sconv_subset_convexHull`). -/
theorem sconv_lpPackingNumber_le_of_envelope {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ} (hF : MemLp F 2 Q)
    (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ} (hC : 1 ≤ C) (hV : 0 < V)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, C * ε ^ (-V) ≤ N →
      lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) 𝓕 ≤ N)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) (sconv 𝓕) ≤ M ∧
      log M ≤ hullEntropyConst V * (2 * (5 * C) ^ (1 / V)) ^ (2 * V / (V + 2)) *
        (1 / ε) ^ (2 * V / (V + 2)) := by
  classical
  have hFn : MemLp (fun x => ‖F x‖) 2 Q := hF.norm
  have hnorm : eLpNorm (fun x => ‖F x‖) 2 Q = eLpNorm F 2 Q :=
    eLpNorm_norm F hF.aestronglyMeasurable
  have hm' : ∀ f ∈ 𝓕 ∪ -𝓕 ∪ {0}, AEMeasurable f Q := by
    rintro f ((hf | hf) | hf)
    · exact hm f hf
    · have := (hm _ (Set.mem_neg.1 hf)).neg
      simpa using this
    · rw [Set.mem_singleton_iff.1 hf]; exact aemeasurable_const
  have henv' : ∀ f ∈ 𝓕 ∪ -𝓕 ∪ {0}, ∀ x, |f x| ≤ ‖F x‖ := by
    rintro f ((hf | hf) | hf) x
    · exact (henv f hf x).trans (Real.le_norm_self _)
    · have := henv _ (Set.mem_neg.1 hf) x
      rw [Pi.neg_apply, abs_neg] at this
      exact this.trans (Real.le_norm_self _)
    · rw [Set.mem_singleton_iff.1 hf]; simp
  have hpack' : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, 5 * C * ε ^ (-V) ≤ N →
      lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm (fun x => ‖F x‖) 2 Q).toReal))
        (𝓕 ∪ -𝓕 ∪ {0}) ≤ N := by
    intro ε' hε' hε'1 N hN
    rw [hnorm]
    have hx1 : 1 ≤ C * ε' ^ (-V) := by
      have : 1 ≤ ε' ^ (-V) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε' hε'1.le (by linarith)
      nlinarith
    have hA := hpack ε' hε' hε'1 ⌈C * ε' ^ (-V)⌉₊ (Nat.le_ceil _)
    have hU := lpPackingNumber_union_le (lpPackingNumber_union_le hA (lpPackingNumber_neg_le hA))
      (lpPackingNumber_le_one_of_subsingleton (A := ({0} : Set (α → ℝ)))
        Set.subsingleton_singleton)
    refine hU.trans ?_
    have hc : (⌈C * ε' ^ (-V)⌉₊ : ℝ) < C * ε' ^ (-V) + 1 := Nat.ceil_lt_add_one (by linarith)
    have h5 : 5 * C * ε' ^ (-V) = 5 * (C * ε' ^ (-V)) := by ring
    have : ((⌈C * ε' ^ (-V)⌉₊ + ⌈C * ε' ^ (-V)⌉₊ + 1 : ℕ) : ℝ) ≤ N := by
      push_cast; linarith
    exact Nat.cast_le.2 (by exact_mod_cast this)
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le_of_envelope hm' hFn henv'
    (by linarith : 1 ≤ 5 * C) hV hpack' hε hε1
  rw [hnorm] at hM
  exact ⟨M, (lpPackingNumber_mono (sconv_subset_convexHull 𝓕)).trans hM, hlog⟩

/-! ### Corollary 2.6.12 -/

omit [MeasurableSpace α] in
/-- Members of `sconv 𝓖` are bounded by a nonnegative envelope of `𝓖`. -/
theorem abs_le_of_mem_sconv {𝓖 : Set (α → ℝ)} {G : α → ℝ} (hG0 : ∀ x, 0 ≤ G x)
    (h𝓖G : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ G x) {h : α → ℝ} (hh : h ∈ sconv 𝓖) (x : α) :
    |h x| ≤ G x := by
  obtain ⟨m, a, f, hf, ha, rfl⟩ := hh
  rw [Finset.sum_apply]
  calc |∑ i, (a i • f i) x| ≤ ∑ i, |(a i • f i) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |a i| * G x := Finset.sum_le_sum fun i _ => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h𝓖G _ (hf i) x) (abs_nonneg _)
    _ = (∑ i, |a i|) * G x := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * G x := mul_le_mul_of_nonneg_right ha (hG0 x)
    _ = G x := one_mul _

/-- Members of `sconv 𝓖` are measurable when those of `𝓖` are. -/
theorem measurable_of_mem_sconv {𝓖 : Set (α → ℝ)} (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    {h : α → ℝ} (hh : h ∈ sconv 𝓖) : Measurable h := by
  obtain ⟨m, a, f, hf, ha, rfl⟩ := hh
  convert Finset.measurable_sum Finset.univ fun i _ => (h𝓖m _ (hf i)).const_smul (a i) using 1
  ext x
  simp [Finset.sum_apply]

/-- Dominated convergence in `L₂(Q)`: pointwise convergence with a square-integrable bound on the
differences gives convergence in `L₂(Q)`. -/
theorem tendsto_eLpNorm_two_sub_of_abs_le {H : α → ℝ} (hH : MemLp H 2 Q) {a : ℕ → α → ℝ}
    {f : α → ℝ} (ham : ∀ m, Measurable (a m)) (hfm : Measurable f)
    (hb : ∀ m x, |a m x - f x| ≤ H x) (hlim : ∀ x, Tendsto (fun m => a m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => eLpNorm (a m - f) 2 Q) atTop (𝓝 0) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have he : ∀ m, eLpNorm (a m - f) 2 Q = (∫⁻ x, ‖(a m - f) x‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / (2 : ℝ)) :=
    fun m => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((ham m).sub hfm).aestronglyMeasurable, h2]
  simp_rw [he]
  have hlint : Tendsto (fun m => ∫⁻ x, ‖(a m - f) x‖ₑ ^ (2 : ℝ) ∂Q) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := Q)
      (F := fun m x => ‖(a m - f) x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun x => ‖H x‖ₑ ^ (2 : ℝ))
      (fun m => (((ham m).sub hfm).enorm.pow_const _).aemeasurable)
      (fun m => Eventually.of_forall fun x => by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hb m x).trans (le_abs_self _)))
      (by
        have := lintegral_rpow_eNorm_lt_top_of_eLpNorm'_lt_top (q := 2) (by norm_num)
          (f := H) (μ := Q) (by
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

/-- The polynomial constant `2 (8e)^V 2^{2V}` of Theorem 2.6.7 in `L₂(Q)`
(`lpPackingNumber_le_of_vcSubgraph_haussler` with `r = 2`, written as `C (1/ε)^{2V}`). -/
noncomputable def vcSubgraphPackingConst (V : ℕ) : ℝ :=
  2 * (8 * Real.exp 1) ^ V * (2 : ℝ) ^ (2 * (V : ℝ))

/-- The constant `K(V)` of Corollary 2.6.12 (`lpPackingNumber_le_of_tendsto_sconv`; library's). -/
noncomputable def vcHullEntropyConst (V : ℕ) : ℝ :=
  hullEntropyConst (2 * V) * (2 * (5 * vcSubgraphPackingConst V) ^ (1 / (2 * (V : ℝ)))) ^
      (2 * (2 * (V : ℝ)) / (2 * V + 2)) * 2 ^ (2 * (2 * (V : ℝ)) / (2 * V + 2))

theorem one_le_vcSubgraphPackingConst (V : ℕ) : 1 ≤ vcSubgraphPackingConst V := by
  unfold vcSubgraphPackingConst
  have h1 : 1 ≤ (8 * Real.exp 1) ^ V :=
    one_le_pow₀ (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  have h2 : 1 ≤ (2 : ℝ) ^ (2 * (V : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  nlinarith

theorem vcHullEntropyConst_nonneg {V : ℕ} (hV : 0 < V) : 0 ≤ vcHullEntropyConst V := by
  have hV' : (0 : ℝ) < 2 * V := by positivity
  unfold vcHullEntropyConst hullEntropyConst
  have := hullCost_nonneg hV'
  have := one_le_vcSubgraphPackingConst V
  have : 0 < hullScale (2 * V) := lt_trans one_pos (one_lt_hullScale hV')
  positivity

/-- **Corollary 2.6.12** (van der Vaart and Wellner 2023, p. 210), with exponent `2V/(V+1)`.
Let `Q` be a probability measure and `𝓖` a class of measurable functions whose subgraphs shatter
no set of more than `V ≥ 1` points, with measurable envelope `G ≥ 0` (`|g| ≤ G`), `G ∈ L₂(Q)`.
Let `𝓕` be a VC-hull class over `𝓖`: every `f ∈ 𝓕` is the pointwise limit of a sequence in
`sconv 𝓖` (p. 207). Then for `0 < ε ≤ 1`,
`log D(ε‖G‖_{Q,2}, 𝓕, L₂(Q)) ≤ K(V) (1/ε)^{2V/(V+1)}` with `K(V) = vcHullEntropyConst V`,
depending on `V` only.

Deviations. The book prints the exponent `2V/(2V+1)`, which is false: for `V = 1`,
`sconv{1_{(−∞,t]}}` under the uniform law on `[0, 1]` contains the monotone step functions, whose
`L₂`-entropy is of order `1/ε` (Varshamov–Gilbert). The argument indicated in the book
(Theorem 2.6.7 with exponent `2V` in `L₂`, then Theorem 2.6.9) gives `2V/(V+1)`, which is sharp
for `V = 1` by the same example. The hypotheses `MemLp G 2 Q`, measurability of `G` and `G ≥ 0`
are extra; they are harmless, since the bound is vacuous when `‖G‖_{Q,2} = ∞`.
`V ≥ 1` is no restriction: a class whose subgraphs shatter no set of more than `0` points also
shatters none of more than `1`.

Proof: Theorem 2.6.7 (`lpPackingNumber_le_of_vcSubgraph_haussler`, `r = 2`) gives the hypothesis
of Theorem 2.6.9 for `𝓖`; its symmetric-hull form (`sconv_lpPackingNumber_le_of_envelope`)
bounds `D(ε‖G‖/2, sconv 𝓖)`; members of `sconv 𝓖` are bounded by `G`, so by dominated
convergence each `f ∈ 𝓕` is an `L₂(Q)`-limit of members of `sconv 𝓖`, and
`lpPackingNumber_add_two_mul_le` passes to `𝓕`. -/
theorem lpPackingNumber_le_of_tendsto_sconv [IsProbabilityMeasure Q] {𝓕 𝓖 : Set (α → ℝ)}
    {G : α → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hG : MemLp G 2 Q)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (h𝓖G : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ G x) {V : ℕ} (hV0 : 0 < V)
    (hV : ∀ s : Finset (α × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V)
    (h𝓕 : ∀ f ∈ 𝓕, ∃ u : ℕ → α → ℝ, (∀ m, u m ∈ sconv 𝓖) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm G 2 Q).toReal)) 𝓕 ≤ M ∧
      log M ≤ vcHullEntropyConst V * (1 / ε) ^ (2 * V / (V + 1 : ℝ)) := by
  classical
  set L := (eLpNorm G 2 Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLeq : eLpNorm G 2 Q = ENNReal.ofReal L := (ENNReal.ofReal_toReal hG.eLpNorm_ne_top).symm
  have hKnn := vcHullEntropyConst_nonneg hV0
  -- facts about the members of `𝓕`
  have hfacts : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ G x) ∧
      ∀ η : ℝ≥0∞, 0 < η → ∃ g ∈ sconv 𝓖, eLpNorm (f - g) 2 Q ≤ η := by
    intro f hf
    obtain ⟨u, hu, hlim⟩ := h𝓕 f hf
    have hum : ∀ m, Measurable (u m) := fun m => measurable_of_mem_sconv h𝓖m (hu m)
    have hfm : Measurable f := measurable_of_tendsto_metrizable hum (tendsto_pi_nhds.2 hlim)
    have hfG : ∀ x, |f x| ≤ G x := fun x =>
      le_of_tendsto' ((continuous_abs.tendsto _).comp (hlim x)) fun m =>
        abs_le_of_mem_sconv hG0 h𝓖G (hu m) x
    refine ⟨hfm, hfG, fun η hη => ?_⟩
    have hT := tendsto_eLpNorm_two_sub_of_abs_le (H := fun x => 2 * G x) (hG.const_mul 2) hum hfm
      (fun m x => by
        have h1 := abs_le_of_mem_sconv hG0 h𝓖G (hu m) x
        have h2 := hfG x
        calc |u m x - f x| ≤ |u m x| + |f x| := abs_sub _ _
          _ ≤ 2 * G x := by linarith) hlim
    obtain ⟨m, hm⟩ := (hT.eventually (gt_mem_nhds hη)).exists
    exact ⟨u m, hu m, by rw [eLpNorm_sub_comm]; exact hm.le⟩
  rcases hL0.eq_or_lt with hL0' | hLpos
  · -- degenerate case `‖G‖_{Q,2} = 0`: all members of `𝓕` vanish in `L₂(Q)`
    refine ⟨1, ?_, by simp only [Nat.cast_one, log_one]; positivity⟩
    refine lpPackingNumber_le_of_forall_finset fun S hS hsep => Finset.card_le_one.2 ?_
    intro f hf g hg
    by_contra hne
    have h1 := hsep hf hg hne
    have hz : ∀ k ∈ 𝓕, eLpNorm k 2 Q = 0 := fun k hk => by
      refine le_antisymm ?_ zero_le
      calc eLpNorm k 2 Q ≤ eLpNorm G 2 Q :=
            eLpNorm_mono_real (hfacts k hk).1.aestronglyMeasurable fun x => by
              rw [Real.norm_eq_abs]; exact (hfacts k hk).2.1 x
        _ = 0 := by rw [hLeq, ← hL0', ENNReal.ofReal_zero]
    have h2 : eLpNorm (f - g) 2 Q ≤ 0 := by
      calc eLpNorm (f - g) 2 Q = eLpNorm (f + -g) 2 Q := by rw [sub_eq_add_neg]
        _ ≤ eLpNorm f 2 Q + eLpNorm (-g) 2 Q :=
            eLpNorm_add_le (by norm_num)
        _ = 0 := by rw [eLpNorm_neg, hz f (hS hf), hz g (hS hg), add_zero]
    exact absurd h1 (not_lt.2 (h2.trans zero_le))
  -- main case: the normalization of Theorem 2.6.7 equals `‖G‖_{Q,2}`
  have hint : Integrable (fun x => G x ^ (2 : ℝ)) Q := by
    have := hG.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa [Real.norm_of_nonneg (hG0 _)] using this
  have hLI : L = (∫ x, G x ^ (2 : ℝ) ∂Q) ^ (1 / (2 : ℝ)) := by
    rw [hL, hG.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    simp [Real.norm_of_nonneg (hG0 _), one_div]
  have hIpos : 0 < ∫ x, G x ^ (2 : ℝ) ∂Q := by
    rcases (integral_nonneg fun x => Real.rpow_nonneg (hG0 x) _ :
      0 ≤ ∫ x, G x ^ (2 : ℝ) ∂Q).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)] at hLI; linarith
    · exact h0
  have hVp0 : 0 < 2 * (V : ℝ) := by positivity
  set C := vcSubgraphPackingConst V with hC
  have hC1 : 1 ≤ C := one_le_vcSubgraphPackingConst V
  -- the hypothesis of Theorem 2.6.9 for `𝓖`
  have hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, C * ε ^ (-(2 * (V : ℝ))) ≤ N →
      lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm G 2 Q).toReal)) 𝓖 ≤ N := by
    intro ε' hε' hε'1 N hN
    have h1 := lpPackingNumber_le_of_vcSubgraph_haussler Q 𝓖 G hGm hG0 h𝓖m h𝓖G hV
      (r := 2) (by norm_num) hint hIpos hε' hε'1
    rw [ENNReal.ofReal_ofNat, ← hLI] at h1
    have heq : 2 * (8 * Real.exp 1) ^ V * (2 / ε') ^ ((2 : ℝ) * V) =
        C * ε' ^ (-(2 * (V : ℝ))) := by
      rw [hC, vcSubgraphPackingConst, Real.div_rpow (by norm_num) hε'.le, Real.rpow_neg hε'.le]
      ring
    have h2 : ENNReal.ofReal (2 * (8 * Real.exp 1) ^ V * (2 / ε') ^ ((2 : ℝ) * V)) ≤
        ((N : ℕ∞) : ℝ≥0∞) := by
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, heq]
      exact ENNReal.ofReal_le_ofReal hN
    exact ENat.toENNReal_le.1 (h1.trans h2)
  obtain ⟨M, hM, hlog⟩ := sconv_lpPackingNumber_le_of_envelope
    (fun g hg => (h𝓖m g hg).aemeasurable) hG h𝓖G hC1 hVp0 hpack
    (ε := ε / 2) (by positivity) (by linarith)
  -- pass from `sconv 𝓖` to `𝓕`
  have hδ : 0 < ENNReal.ofReal (ε / 4 * L) := ENNReal.ofReal_pos.2 (by positivity)
  have hclose := lpPackingNumber_add_two_mul_le (r := 2) (by norm_num) (A := 𝓕) (B := sconv 𝓖)
    (fun f hf => (hfacts f hf).2.2 _ hδ) hM
  have hrad : ENNReal.ofReal (ε / 2 * L) + 2 * ENNReal.ofReal (ε / 4 * L) =
      ENNReal.ofReal (ε * L) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hrad] at hclose
  have hexp : 2 * (2 * (V : ℝ)) / (2 * V + 2) = 2 * V / (V + 1 : ℝ) := by
    have h1 : (V : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (V : ℝ) + 2 ≠ 0 := by positivity
    rw [div_eq_div_iff h2 h1]; ring
  rw [hexp] at hlog
  refine ⟨M, hclose, hlog.trans (le_of_eq ?_)⟩
  rw [vcHullEntropyConst, ← hC, hexp, show 1 / (ε / 2) = 2 * (1 / ε) by field_simp,
    Real.mul_rpow (x := 2) (y := 1 / ε) (by norm_num) (by positivity)]
  ring

end EmpiricalProcess
