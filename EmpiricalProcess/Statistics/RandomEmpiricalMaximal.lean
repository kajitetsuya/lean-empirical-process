/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpirical
import EmpiricalProcess.Bracketing.MaximalEnvelope
import EmpiricalProcess.Bracketing.Monotone

/-!
# Random empirical processes: the bracketing maximal-inequality steps

van der Vaart and Wellner (2023), §3.13.1, Theorems 3.13.5 and 3.13.8 (pp. 570–572) and
Lemma 3.13.13 (p. 574). The companion file `EmpiricalProcess.Statistics.RandomEmpirical` proves
these results from a modulus hypothesis (`AsympL2NullModulus`, or its rate form) that the book
derives from maximal inequalities. Here that step is carried out for bracketing entropy, so the
theorems hold under the book's bracketing hypotheses.

## Main results

* `eventually_measure_exists_empProc_gt_le_of_l2Bracketing_envelope`: the bracketing step of
  Lemma 3.13.13 and of the proof of Theorem 3.13.5, on `(𝒳ⁿ, Pⁿ)`, by Theorem 2.14.16:
  `J̃_[](δₙ, 𝓓ₙ, L₂(P)) → 0` for every `δₙ → 0` and Lindeberg envelopes give an `L₂(P)` modulus
  of `𝔾ₙ` at `0` on the classes `𝓓ₙ`. Its i.i.d. form `asympL2NullModulus_of_l2Bracketing_envelope`.
* `tendsto_measure_sup_empProc_of_l2Bracketing_envelope`: **Lemma 3.13.13**, bracketing case,
  with the book's standardized entropy integral `J_[](δ, 𝓕ₙ | Fₙ, L₂(P))`.
* `tendsto_measure_sup_empProc_sub_of_l2Bracketing_envelope`: **Theorem 3.13.5**, bracketing
  case.
* `tendsto_measure_exists_empProc_gt_of_l2Bracketing_rate`: the bracketing step of
  Theorem 3.13.8 on `(𝒳ⁿ, Pⁿ)`, by the bracketing maximal inequality for bounded classes
  (Theorem 2.14.17′ with the root term explicit);
  `tendsto_measure_sup_empProc_sub_of_l2Bracketing_rate`: **Theorem 3.13.8**, bracketing case.
* Supporting: `bracketingIntegral_le_max_mul_std` (`J̃_[](δ) ≤ max(‖F‖, 1) J_[](δ | F)`, which
  replaces the book's reduction to envelopes `Fₙ ≥ 1`), `tendsto_l2BracketingIntegral_of_std`
  (the book's standardized condition implies the unstandardized one under `P Fₙ² = O(1)`),
  `tendsto_l2BracketingIntegral_of_subset` and `tendsto_lintegral_indicator_sq` (classes inside
  a fixed class of finite bracketing integral, and a fixed square-integrable envelope, satisfy
  the hypotheses).
* Non-vacuity: `tendsto_measure_sup_empProc_scaledIicIndicator` (Theorem 3.13.5) and
  `tendsto_measure_sup_empProc_scaledIicIndicator_of_rate` (Theorem 3.13.8, any rate `rₙ → 0`
  with `√n rₙ² ≥ c > 0`), for `f_{θ,η} = η 1{· ≤ θ}` on `ℝ`, `η₀ = 0`, an i.i.d. sample with any
  law, and estimators `η̂ₙ ∈ [0, 1]` that may depend on the sample; the difference classes lie in
  the monotone class of Theorem 2.7.9 (p. 239).

## Deviations from the book

* The entropy hypotheses of Theorems 3.13.5 and 3.13.8 are placed on the difference classes
  `{f_{θ,η} − f_{θ,η₀} : θ ∈ Θ, η ∈ Hₙ}`: the book reduces to `f_{θ,η₀} = 0` at the start of its
  proof (p. 570) and asserts that the differences have "similar entropy integrals". This needs
  the class `{f_{θ,η₀} : θ ∈ Θ}` to be controlled as well (e.g. `η₀ ∈ Hₙ`); then a pair of
  brackets gives `N_[](2ε, 𝓓ₙ) ≤ N_[](ε, 𝓕ₙ) · N_[](ε, {f_{θ,η₀}})`, so under the book's
  hypotheses the ones used here follow and the statement is not weaker, but that transfer is
  not formalized.
* Of the Lindeberg condition (p. 570) the step for Lemma 3.13.13 uses only the tail part, in the
  weaker strict form `P Fₙ² 1{Fₙ > ε √n} → 0`; `P Fₙ² = O(1)` enters only to pass from the
  book's standardized entropy integral to the unstandardized one. The envelopes need not be
  square integrable in the unstandardized form.
* "For every `δₙ ↓ 0`" (Lemma 3.13.13) is read as "for every sequence of positive numbers
  `δₙ → 0`", as in Theorem 3.13.5; the two readings are equivalent by monotonicity of `J_[]` in
  `δ` (not formalized).
* The book's `≲` in Theorem 3.13.8 is an explicit constant `C`, and the theorem is stated with a
  general radius sequence `rₙ` as in `tendsto_measure_sup_empProc_sub_of_rate`.
* All constants are the library's (`193` from Theorem 2.14.16, `109`, `8` from the bounded-class
  inequality).

## Elsewhere

The uniform-entropy cases of Lemma 3.13.13 and Theorems 3.13.5 and 3.13.8, and Lemma 3.13.14,
are in `EmpiricalProcess.Statistics.RandomEmpiricalUniform` (for countable classes).
-/

namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Standardized and unstandardized bracketing integrals -/

omit [MeasurableSpace 𝒳] in
/-- **Unstandardizing the bracketing integral**: for any `r` and `δ ≥ 0`,
`J̃_[](δ, 𝓕) ≤ max(r, 1) J_[](δ, 𝓕 | F)` with `r = ‖F‖`. The factor `max(r, 1)` plays the role of
the book's reduction to envelopes bounded below by `1` (p. 570). -/
theorem bracketingIntegral_le_max_mul_std {β : Type*} [Preorder β]
    (adm : (𝒳 → β) → (𝒳 → β) → Prop) (size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞) {r δ : ℝ}
    (hδ : 0 ≤ δ) (𝓕 : Set (𝒳 → β)) :
    bracketingIntegral adm size δ 𝓕 ≤
      ENNReal.ofReal (max r 1) * stdBracketingIntegral adm size r δ 𝓕 := by
  set R := max r 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR : 0 < R := by linarith
  have hδR : δ = R * (δ / R) := by field_simp
  rw [hδR, bracketingIntegral_mul_eq adm size hR, ← hδR]
  gcongr
  unfold stdBracketingIntegral
  calc ∫⁻ ε in Ioc 0 (δ / R), entropyIntegrand (bracketingNumber adm size
        (ENNReal.ofReal (ε * R)) 𝓕)
      ≤ ∫⁻ ε in Ioc 0 (δ / R), entropyIntegrand (bracketingNumber adm size
          (ENNReal.ofReal (ε * r)) 𝓕) := by
        refine setLIntegral_mono' measurableSet_Ioc fun ε hε => entropyIntegrand_mono
          (bracketingNumber_antitone_radius (ENNReal.ofReal_le_ofReal ?_))
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.1.le
    _ ≤ ∫⁻ ε in Ioc 0 δ, entropyIntegrand (bracketingNumber adm size
          (ENNReal.ofReal (ε * r)) 𝓕) := by
        refine lintegral_mono_set (Ioc_subset_Ioc_right ?_)
        exact div_le_self hδ hR1

/-! ### Lemma 3.13.13 and Theorem 3.13.5: the bracketing maximal-inequality step -/

/-- The truncated tail of Theorem 2.14.16 under a lower bound `δ² ≤ a` on the truncation level:
`√n P G 1{G > √n a} ≤ δ⁻² P G² 1{G > δ² √n}`. -/
theorem sqrt_mul_lintegral_indicator_le {P : Measure 𝒳} {G : 𝒳 → ℝ} {n : ℕ} {δ a : ℝ}
    (hδ : 0 < δ) (ha : δ ^ 2 ≤ a) :
    ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, {z | Real.sqrt n * a < G z}.indicator
        (fun z => ENNReal.ofReal (G z)) z ∂P ≤
      ENNReal.ofReal (1 / δ ^ 2) * ∫⁻ z, {z | δ ^ 2 * Real.sqrt n < G z}.indicator
        (fun z => ENNReal.ofReal (G z ^ 2)) z ∂P := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  by_cases hz : Real.sqrt n * a < G z
  · have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hz2 : δ ^ 2 * Real.sqrt n < G z := by nlinarith
    have hG : 0 < G z := lt_of_le_of_lt (by positivity) hz2
    rw [indicator_of_mem (show z ∈ {z | Real.sqrt n * a < G z} from hz),
      indicator_of_mem (show z ∈ {z | δ ^ 2 * Real.sqrt n < G z} from hz2),
      ← ENNReal.ofReal_mul hsn, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [indicator_of_notMem (show z ∉ {z | Real.sqrt n * a < G z} from hz), mul_zero]
    exact zero_le

/-- **The bracketing maximal-inequality step of Lemma 3.13.13** (p. 574) and of the proof of
Theorem 3.13.5 (pp. 570–571), on the product space `(𝒳ⁿ, Pⁿ)`: let the classes `𝓓ₙ` consist of
measurable functions with measurable envelopes `Gₙ` (`|f| ≤ Gₙ`) such that
`J̃_[](δₙ, 𝓓ₙ, L₂(P)) → 0` for every sequence `δₙ → 0` of positive numbers, and such that
`P Gₙ² 1{Gₙ > ε √n} → 0` for every `ε > 0`. Then `𝔾ₙ` has an `L₂(P)` modulus at `0` on the
`𝓓ₙ`: for every `x, η > 0` there is `δ > 0` with
`Pⁿ*(∃ f ∈ 𝓓ₙ, ‖f‖_{P,2} < δ, |𝔾ₙ f| > x) ≤ η` for all large `n`.

As in the book, the proof applies Theorem 2.14.16 (second inequality) to
`𝓓_{n,δ} = {f ∈ 𝓓ₙ : ‖f‖_{P,2} ≤ δ}` at a fixed small `δ`. The hypothesis on all `δₙ → 0`
gives `J̃_[](δ, 𝓓ₙ) ≤ ε` for all large `n` at some fixed `δ` (the book's Problem 3.13.3; see
`exists_eventually_setLIntegral_le_of_forall_tendsto`), which
bounds `log N_[](δ, 𝓓ₙ)` and hence keeps the truncation level `a_{n,δ}` of Theorem 2.14.16 above
`δ²`; the Lindeberg tail then makes the truncation term vanish.

Deviations: the entropy condition is on the unstandardized integral `J̃_[](δ, 𝓓ₙ, L₂(P))` (the
book: `J_[](δ, 𝓓ₙ | Gₙ, L₂(P))`; see `tendsto_measure_sup_empProc_of_l2Bracketing_envelope` for the
book's form); of the Lindeberg condition only the tail part is used, with a strict inequality,
and `P Gₙ² = O(1)` is not needed; the envelopes need not be square integrable. -/
theorem eventually_measure_exists_empProc_gt_le_of_l2Bracketing_envelope (P : Measure 𝒳)
    [IsProbabilityMeasure P] {D : ℕ → Set (𝒳 → ℝ)} {G : ℕ → 𝒳 → ℝ}
    (hGm : ∀ n, Measurable (G n)) (hD : ∀ n, ∀ f ∈ D n, Measurable f ∧ ∀ z, |f z| ≤ G n z)
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral P (δs n) (D n)) atTop (𝓝 0))
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < G n z}.indicator
      (fun z => ENNReal.ofReal (G n z ^ 2)) z ∂P) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal δ ∧ x < |empProc P f y|} ≤ η := by
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n => hηt ▸ le_top⟩
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηt
  set e := x * η.toReal / 2 with hedef
  have he : 0 < e := by positivity
  set β := min 1 (e / 193) with hβdef
  have hβ : 0 < β := lt_min one_pos (by positivity)
  -- a fixed `δ` with `J̃_[](δ, 𝓓ₙ) ≤ β` eventually
  obtain ⟨δ, hδ, hevJ⟩ := exists_pos_eventually_of_forall_tendsto_zero
    (Q := fun n δ => l2BracketingIntegral P δ (D n) ≤ ENNReal.ofReal β)
    fun δs hpos hlim => ENNReal.tendsto_nhds_zero.1 (hJ δs hpos hlim) _
      (ENNReal.ofReal_pos.2 hβ)
  refine ⟨δ, hδ, ?_⟩
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hevT := ENNReal.tendsto_nhds_zero.1 (hLind (δ ^ 2) hδ2) (ENNReal.ofReal (e * δ ^ 2 / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hevJ, hevT, eventually_gt_atTop 0] with n hnJ hnT hn
  set Dδ : Set (𝒳 → ℝ) := {f | f ∈ D n ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ} with hDδdef
  have hDδ : ∀ f ∈ Dδ, Measurable f ∧ (∀ z, |f z| ≤ G n z) ∧
      eLpNorm f 2 P ≤ ENNReal.ofReal δ := fun f hf => ⟨(hD n f hf.1).1, (hD n f hf.1).2, hf.2⟩
  have hmax := outerLIntegral_empProcSup_le_l2Bracketing_envelope_of_le P Dδ (hGm n) hn hδ hDδ
  set L := entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) Dδ).toNat with hLdef
  have hL1 : 1 ≤ L := one_le_entropyLog _
  have hsL : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have hJδ : l2BracketingIntegral P δ Dδ ≤ ENNReal.ofReal β :=
    (bracketingIntegral_mono_set (show Dδ ⊆ D n from fun _ hf => hf.1)).trans hnJ
  -- the truncation level is at least `δ²`
  have hδL : δ * √L ≤ 1 := by
    have h := (ofReal_mul_sqrt_entropyLog_le_l2BracketingIntegral P hδ Dδ).trans hJδ
    rw [ENNReal.ofReal_le_ofReal_iff hβ.le] at h
    exact h.trans (min_le_left _ _)
  have ha : δ ^ 2 ≤ δ / √L := by
    rw [le_div_iff₀ hsL]
    nlinarith
  have htail := sqrt_mul_lintegral_indicator_le (P := P) (G := G n) (n := n) hδ ha
  have hE : outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P Dδ) ≤
      ENNReal.ofReal (x * η.toReal) := by
    refine hmax.trans ?_
    have h1 : 193 * l2BracketingIntegral P δ Dδ ≤ ENNReal.ofReal e := by
      calc 193 * l2BracketingIntegral P δ Dδ ≤ 193 * ENNReal.ofReal β := by gcongr
        _ = ENNReal.ofReal (193 * β) := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
        _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal (by
            have := min_le_right 1 (e / 193); linarith)
    have h2 : 2 * ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, {z | Real.sqrt n * (δ / √L) <
        G n z}.indicator (fun z => ENNReal.ofReal (G n z)) z ∂P ≤ ENNReal.ofReal e := by
      rw [mul_assoc]
      calc 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, {z | Real.sqrt n * (δ / √L) <
            G n z}.indicator (fun z => ENNReal.ofReal (G n z)) z ∂P)
          ≤ 2 * (ENNReal.ofReal (1 / δ ^ 2) * ENNReal.ofReal (e * δ ^ 2 / 2)) := by
            exact mul_le_mul' le_rfl (htail.trans (mul_le_mul' le_rfl hnT))
        _ = ENNReal.ofReal e := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            field_simp
    calc 193 * l2BracketingIntegral P δ Dδ + 2 * ENNReal.ofReal (Real.sqrt n) *
          ∫⁻ z, {z | Real.sqrt n * (δ / √L) < G n z}.indicator
            (fun z => ENNReal.ofReal (G n z)) z ∂P
        ≤ ENNReal.ofReal e + ENNReal.ofReal e := add_le_add h1 h2
      _ = ENNReal.ofReal (x * η.toReal) := by
          rw [← ENNReal.ofReal_add he.le he.le, hedef]; congr 1; ring
  calc (Measure.pi fun _ : Fin n => P)
        {y | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal δ ∧ x < |empProc P f y|}
      ≤ (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal x < empProcSup P Dδ y} := by
        refine measure_mono fun y hy => ?_
        obtain ⟨f, hf, hfδ, hfx⟩ := hy
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hfx)).2 hfx)
          (le_iSup₂_of_le f ⟨hf, hfδ.le⟩ le_rfl)
    _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P Dδ) / ENNReal.ofReal x :=
        measure_lt_le_outerLIntegral_div _ _ (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (x * η.toReal) / ENNReal.ofReal x := by gcongr
    _ = η := by
        rw [← ENNReal.ofReal_div_of_pos hx, mul_div_cancel_left₀ _ hx.ne',
          ENNReal.ofReal_toReal hηt]

/-- **The book's standardized entropy condition implies the unstandardized one**: if
`‖Gₙ‖_{P,2} ≤ C` (the first half of the Lindeberg condition, `P Gₙ² = O(1)`) and
`J_[](δₙ, 𝓓ₙ | Gₙ, L₂(P)) → 0` for every sequence `δₙ → 0` of positive numbers (the hypothesis
of Lemma 3.13.13 and Theorem 3.13.5, p. 570), then `J̃_[](δₙ, 𝓓ₙ, L₂(P)) → 0` for every such
sequence. -/
theorem tendsto_l2BracketingIntegral_of_std {P : Measure 𝒳} {D : ℕ → Set (𝒳 → ℝ)}
    {G : ℕ → 𝒳 → ℝ} {C : ℝ} (hG2 : ∀ n, eLpNorm (G n) 2 P ≤ ENNReal.ofReal C)
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => stdBracketingIntegral (L2Admissible P) (l2BracketSize P)
        (eLpNorm (G n) 2 P).toReal (δs n) (D n)) atTop (𝓝 0))
    {δs : ℕ → ℝ} (hpos : ∀ n, 0 < δs n) (hlim : Tendsto δs atTop (𝓝 0)) :
    Tendsto (fun n => l2BracketingIntegral P (δs n) (D n)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (hJ δs hpos hlim)
    (Or.inr (ENNReal.ofReal_ne_top (r := max C 1)))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  refine (bracketingIntegral_le_max_mul_std (r := (eLpNorm (G n) 2 P).toReal) _ _ (hpos n).le
    _).trans ?_
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (max_le ?_ (le_max_right C 1))) le_rfl
  calc (eLpNorm (G n) 2 P).toReal ≤ (ENNReal.ofReal C).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hG2 n)
    _ = max C 0 := ENNReal.toReal_ofReal'
    _ ≤ max C 1 := max_le_max le_rfl zero_le_one

/-- **A fixed class satisfies the entropy condition**: if `𝓓ₙ ⊆ 𝓕` for every `n` and
`J̃_[](1, 𝓕, L₂(P)) < ∞`, then `J̃_[](δₙ, 𝓓ₙ, L₂(P)) → 0` for every `δₙ → 0` with `δₙ > 0`. -/
theorem tendsto_l2BracketingIntegral_of_subset {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    {D : ℕ → Set (𝒳 → ℝ)} (hD : ∀ n, D n ⊆ 𝓕) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    {δs : ℕ → ℝ} (hpos : ∀ n, 0 < δs n) (hlim : Tendsto δs atTop (𝓝 0)) :
    Tendsto (fun n => l2BracketingIntegral P (δs n) (D n)) atTop (𝓝 0) := by
  have h0 := tendsto_bracketingIntegral_zero (adm := L2Admissible P) (size := l2BracketSize P)
    hJ one_pos
  have h := h0.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hpos⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => bracketingIntegral_mono_set (hD n)

/-- **A fixed square-integrable envelope satisfies the Lindeberg condition**:
`P G² 1{G > ε √n} → 0` for every `ε > 0` when `P G² < ∞`. -/
theorem tendsto_lintegral_indicator_sq {P : Measure 𝒳} {G : 𝒳 → ℝ} (hGm : Measurable G)
    (hG2 : ∫⁻ z, ENNReal.ofReal (G z ^ 2) ∂P ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < G z}.indicator
      (fun z => ENNReal.ofReal (G z ^ 2)) z ∂P) atTop (𝓝 0) := by
  have hm : Measurable fun z => ENNReal.ofReal (G z ^ 2) :=
    ENNReal.measurable_ofReal.comp (hGm.pow_const 2)
  have h := tendsto_lintegral_of_dominated_convergence (μ := P) (f := fun _ => 0)
    (F := fun (n : ℕ) z => {z | ε * Real.sqrt n < G z}.indicator
      (fun z => ENNReal.ofReal (G z ^ 2)) z) (fun z => ENNReal.ofReal (G z ^ 2))
    (fun n => hm.indicator (measurableSet_lt measurable_const hGm))
    (fun n => Eventually.of_forall fun z => indicator_le_self _ _ z) hG2
    (Eventually.of_forall fun z => ?_)
  · simpa using h
  have hsq : Tendsto (fun n : ℕ => ε * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hsq.eventually_ge_atTop (G z)] with n hn
  rw [indicator_of_notMem (show z ∉ {z | ε * Real.sqrt n < G z} from not_lt.2 hn)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **The bracketing modulus of Lemma 3.13.13 for an i.i.d. sample**: the conclusion of
`eventually_measure_exists_empProc_gt_le_of_l2Bracketing_envelope` for `Xᵢ` i.i.d. with law
`P = μ ∘ X₀⁻¹` on a general probability space, in the library's form `AsympL2NullModulus`
(the hypothesis `hmod` of `tendsto_measure_sup_empProc_of_modulus_le` and
`tendsto_measure_sup_empProc_sub_of_modulus`). -/
theorem asympL2NullModulus_of_l2Bracketing_envelope [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {D : ℕ → Set (𝒳 → ℝ)}
    {G : ℕ → 𝒳 → ℝ} (hGm : ∀ n, Measurable (G n))
    (hD : ∀ n, ∀ f ∈ D n, Measurable f ∧ ∀ z, |f z| ≤ G n z)
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral (μ.map (X 0)) (δs n) (D n)) atTop (𝓝 0))
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < G n z}.indicator
      (fun z => ENNReal.ofReal (G n z ^ 2)) z ∂(μ.map (X 0))) atTop (𝓝 0)) :
    AsympL2NullModulus μ X (μ.map (X 0)) D := by
  intro x hx η hη
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  obtain ⟨δ, hδ, hev⟩ := eventually_measure_exists_empProc_gt_le_of_l2Bracketing_envelope
    (μ.map (X 0)) hGm hD hJ hLind hx hη
  exact ⟨δ, hδ, hev.mono fun n hn => (measure_sample_preimage_le μ X hX hind hid n _).trans hn⟩

/-- **Lemma 3.13.13** (p. 574), bracketing case, in the book's form, for an i.i.d. sample with
law `P = μ ∘ X₀⁻¹`: let `𝓕ₙ` be classes of measurable functions with measurable envelopes `Fₙ`
satisfying the Lindeberg condition (`P Fₙ² = O(1)`, here `‖Fₙ‖_{P,2} ≤ C`, and
`P Fₙ² 1{Fₙ > ε √n} → 0` for every `ε > 0`) and `J_[](δₙ, 𝓕ₙ | Fₙ, L₂(P)) → 0` for every
`δₙ ↓ 0`. If `sup_{f ∈ 𝓕ₙ} P f² → 0`, then `sup_{f ∈ 𝓕ₙ} |𝔾ₙ f| → 0` in outer probability.

Deviations: the book's Lindeberg tail has `Fₙ ≥ ε √n` (the strict form used here is weaker);
the entropy condition is required along every positive sequence `δₙ → 0`, not only along
decreasing ones (Theorem 3.13.5 is stated that way); the two are equivalent, since
`δₙ ≤ sup_{m ≥ n} δ_m ↓ 0` and `J_[]` is nondecreasing in `δ`, but that reduction is not
formalized. The uniform-entropy case of the lemma is in
`EmpiricalProcess.Statistics.RandomEmpiricalUniform`. -/
theorem tendsto_measure_sup_empProc_of_l2Bracketing_envelope [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {D : ℕ → Set (𝒳 → ℝ)}
    {G : ℕ → 𝒳 → ℝ} {C : ℝ} (hGm : ∀ n, Measurable (G n))
    (hD : ∀ n, ∀ f ∈ D n, Measurable f ∧ ∀ z, |f z| ≤ G n z)
    (hG2 : ∀ n, eLpNorm (G n) 2 (μ.map (X 0)) ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < G n z}.indicator
      (fun z => ENNReal.ofReal (G n z ^ 2)) z ∂(μ.map (X 0))) atTop (𝓝 0))
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => stdBracketingIntegral (L2Admissible (μ.map (X 0)))
        (l2BracketSize (μ.map (X 0))) (eLpNorm (G n) 2 (μ.map (X 0))).toReal (δs n) (D n))
        atTop (𝓝 0))
    (hL2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ D n,
      eLpNorm f 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ D n,
      x < |empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)|}) atTop (𝓝 0) :=
  tendsto_measure_sup_empProc_of_modulus_le
    (asympL2NullModulus_of_l2Bracketing_envelope hX hind hid hGm hD
      (fun _ hpos hlim => tendsto_l2BracketingIntegral_of_std hG2 hJ hpos hlim) hLind) hL2 hx

/-- **Theorem 3.13.5** (p. 570), bracketing case, for an i.i.d. sample with law
`P = μ ∘ X₀⁻¹`: if `P(η̂ₙ ∈ Hₙ) → 1`, (3.13.3) holds, and the classes
`𝓓ₙ = {f_{θ,η} − f_{θ,η₀} : θ ∈ Θ, η ∈ Hₙ}` consist of measurable functions with measurable
envelopes `Fₙ` satisfying the Lindeberg condition and `J_[](δₙ, 𝓓ₙ | Fₙ, L₂(P)) → 0` for every
`δₙ → 0`, then (3.13.2) holds: `sup_θ |𝔾ₙ(f_{θ,η̂ₙ} − f_{θ,η₀})| → 0` in outer probability.

The hypotheses are on the difference classes `𝓓ₙ`, which is the book's own reduction to
`f_{θ,η₀} = 0` at the start of its proof ("classes with similar entropy integrals relative to
the envelopes `2Fₙ`", p. 570). This needs the class `{f_{θ,η₀} : θ ∈ Θ}` to be controlled as
well (e.g. `η₀ ∈ Hₙ`); then a pair of brackets gives
`N_[](2ε, 𝓓ₙ) ≤ N_[](ε, 𝓕ₙ) · N_[](ε, {f_{θ,η₀}})`, so under the book's hypotheses the ones
used here follow and the statement is not weaker; that transfer is not formalized.
The other deviations are those of `tendsto_measure_sup_empProc_of_l2Bracketing_envelope`.
The index sets `Θ` and `H` are arbitrary. The uniform-entropy case of the theorem is in
`EmpiricalProcess.Statistics.RandomEmpiricalUniform`. -/
theorem tendsto_measure_sup_empProc_sub_of_l2Bracketing_envelope [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {T H : Type*}
    {f : T → H → 𝒳 → ℝ} {Hn : ℕ → Set H} {η₀ : H} {G : ℕ → 𝒳 → ℝ} {C : ℝ}
    (hGm : ∀ n, Measurable (G n))
    (hD : ∀ n, ∀ h ∈ paramDiffSet f (Hn n) η₀, Measurable h ∧ ∀ z, |h z| ≤ G n z)
    (hG2 : ∀ n, eLpNorm (G n) 2 (μ.map (X 0)) ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < G n z}.indicator
      (fun z => ENNReal.ofReal (G n z ^ 2)) z ∂(μ.map (X 0))) atTop (𝓝 0))
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => stdBracketingIntegral (L2Admissible (μ.map (X 0)))
        (l2BracketSize (μ.map (X 0))) (eLpNorm (G n) 2 (μ.map (X 0))).toReal (δs n)
        (paramDiffSet f (Hn n) η₀)) atTop (𝓝 0))
    {ηh : ℕ → Ω → H} (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ θ,
      ENNReal.ofReal ε ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 (μ.map (X 0))}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X 0)) (f θ (ηh n ω) - f θ η₀)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0) :=
  tendsto_measure_sup_empProc_sub_of_modulus
    (asympL2NullModulus_of_l2Bracketing_envelope hX hind hid hGm hD
      (fun _ hpos hlim => tendsto_l2BracketingIntegral_of_std hG2 hJ hpos hlim) hLind) hH hcons hx

/-! ### Theorem 3.13.8: the bracketing maximal-inequality step with a rate -/

/-- **The bracketing maximal-inequality step of Theorem 3.13.8** (p. 572), on the product space
`(𝒳ⁿ, Pⁿ)`: let the classes `𝓓ₙ` consist of measurable functions bounded by `K`, and let
`rₙ > 0` with `J̃_[](rₙ, 𝓓ₙ, L₂(P)) → 0` and `J̃_[](rₙ, 𝓓ₙ, L₂(P)) ≤ C √n rₙ²` for all large
`n`. Then for every fixed `M > 0` and `x > 0`,
`Pⁿ*(∃ f ∈ 𝓓ₙ, ‖f‖_{P,2} < M rₙ, |𝔾ₙ f| > x) → 0`, which is the hypothesis `hmod` of
`tendsto_measure_sup_empProc_sub_of_rate`.

As in the book, the proof applies the bracketing maximal inequality for bounded classes
(the library's `outerLIntegral_empProcSup_le_l2Bracketing_entropy`, which implies
Theorem 2.14.17′, p. 338) to `𝓓_{n,M rₙ} = {f ∈ 𝓓ₙ : ‖f‖_{P,2} ≤ M rₙ}`, and
`J̃_[](M δ) ≤ max(M, 1) J̃_[](δ)` (from `setLIntegral_Ioc_mul_le`) to pass from the radius
`rₙ` to `M rₙ`. With envelope `1` the book's `J_[](δ, 𝓕 | 1, L₂(P))` is `J̃_[](δ, 𝓕, L₂(P))`, so the
hypotheses are the book's with its `≲` made explicit. -/
theorem tendsto_measure_exists_empProc_gt_of_l2Bracketing_rate (P : Measure 𝒳)
    [IsProbabilityMeasure P] {D : ℕ → Set (𝒳 → ℝ)} {K : ℝ} (hK : 0 < K)
    (hD : ∀ n, ∀ f ∈ D n, Measurable f ∧ ∀ z, |f z| ≤ K) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hJ0 : Tendsto (fun n => l2BracketingIntegral P (r n) (D n)) atTop (𝓝 0)) {C : ℝ}
    (hJC : ∀ᶠ n in atTop,
      (l2BracketingIntegral P (r n) (D n)).toReal ≤ C * Real.sqrt n * r n ^ 2)
    {x : ℝ} (hx : 0 < x) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal (M * r n) ∧ x < |empProc P f y|})
      atTop (𝓝 0) := by
  set M' := max M 1 with hM'def
  have hM'1 : 1 ≤ M' := le_max_right _ _
  set C' := max C 0 with hC'def
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set c := (109 + 8 * K * M' * C' / M ^ 2) / x with hcdef
  have hjle : ∀ n, l2BracketingIntegral P (M * r n) (D n) ≤
      ENNReal.ofReal M' * l2BracketingIntegral P (r n) (D n) := fun n =>
    (bracketingIntegral_mono_radius _ (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hr n).le)).trans
      (setLIntegral_Ioc_mul_le (antitone_entropyIntegrand_bracketingNumber _) hM'1 _)
  have hj0 : Tendsto (fun n => l2BracketingIntegral P (M * r n) (D n)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hJ0 (Or.inr (ENNReal.ofReal_ne_top (r := M')))
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hjle
  have hjr : Tendsto (fun n => (l2BracketingIntegral P (M * r n) (D n)).toReal) atTop
      (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hj0
    rwa [ENNReal.toReal_zero] at h
  have hbound : Tendsto (fun n => ENNReal.ofReal
      (c * (l2BracketingIntegral P (M * r n) (D n)).toReal)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hjr.const_mul c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => zero_le) ?_
  have hfin := hJ0.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from one_pos))
  filter_upwards [hJC, hfin, eventually_gt_atTop 0] with n hnC hnf hn
  have hJr_ne : l2BracketingIntegral P (r n) (D n) ≠ ⊤ := ne_top_of_lt hnf
  have hj_ne : l2BracketingIntegral P (M * r n) (D n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJr_ne) (hjle n)
  set j := (l2BracketingIntegral P (M * r n) (D n)).toReal with hjdef
  have hj0' : 0 ≤ j := ENNReal.toReal_nonneg
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hrn := hr n
  have hMr : 0 < M * r n := mul_pos hM hrn
  have hjM : j ≤ M' * (C' * Real.sqrt n * r n ^ 2) := by
    calc j ≤ (ENNReal.ofReal M' * l2BracketingIntegral P (r n) (D n)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJr_ne) (hjle n)
      _ = M' * (l2BracketingIntegral P (r n) (D n)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
      _ ≤ M' * (C' * Real.sqrt n * r n ^ 2) := by
          gcongr
          exact hnC.trans (by gcongr; exact le_max_left _ _)
  set Dr : Set (𝒳 → ℝ) := {f | f ∈ D n ∧ eLpNorm f 2 P ≤ ENNReal.ofReal (M * r n)} with hDrdef
  have hDr : ∀ f ∈ Dr, Measurable f ∧ (∀ z, |f z| ≤ K) ∧
      eLpNorm f 2 P ≤ ENNReal.ofReal (M * r n) := fun f hf =>
    ⟨(hD n f hf.1).1, (hD n f hf.1).2, hf.2⟩
  have hJ' : l2BracketingIntegral P (M * r n) Dr ≤ l2BracketingIntegral P (M * r n) (D n) :=
    bracketingIntegral_mono_set fun f hf => hf.1
  have hJ'ne : l2BracketingIntegral P (M * r n) Dr ≠ ⊤ := ne_top_of_le_ne_top hj_ne hJ'
  have hlib := outerLIntegral_empProcSup_le_l2Bracketing_entropy P Dr hn hMr hK hDr hJ'ne
  set L := entropyLog (l2BracketingNumber P (ENNReal.ofReal (M * r n)) Dr).toNat with hLdef
  have hL1 : 1 ≤ L := one_le_entropyLog _
  have hML : M * r n * √L ≤ j := by
    have h := (ofReal_mul_sqrt_entropyLog_le_l2BracketingIntegral P hMr Dr).trans hJ'
    exact (ENNReal.ofReal_le_iff_le_toReal hj_ne).1 h
  have hLj : L * (M * r n) ^ 2 ≤ j ^ 2 := by
    have hs : √L ^ 2 = L := Real.sq_sqrt (by linarith)
    have h0 : 0 ≤ M * r n * √L := by positivity
    calc L * (M * r n) ^ 2 = (M * r n * √L) ^ 2 := by rw [mul_pow (M * r n), hs]; ring
      _ ≤ j ^ 2 := pow_le_pow_left₀ h0 hML 2
  have hLM : L * M ^ 2 ≤ M' * C' * Real.sqrt n * j := by
    have hr2 : 0 < r n ^ 2 := by positivity
    have h1 : L * M ^ 2 * r n ^ 2 ≤ (M' * C' * Real.sqrt n * j) * r n ^ 2 := by
      calc L * M ^ 2 * r n ^ 2 = L * (M * r n) ^ 2 := by ring
        _ ≤ j ^ 2 := hLj
        _ = j * j := by ring
        _ ≤ j * (M' * (C' * Real.sqrt n * r n ^ 2)) := mul_le_mul_of_nonneg_left hjM hj0'
        _ = (M' * C' * Real.sqrt n * j) * r n ^ 2 := by ring
    exact le_of_mul_le_mul_right h1 hr2
  have hE : 109 * (l2BracketingIntegral P (M * r n) Dr).toReal + 8 * K * L / Real.sqrt n ≤
      x * (c * j) := by
    have h1 : (l2BracketingIntegral P (M * r n) Dr).toReal ≤ j := ENNReal.toReal_mono hj_ne hJ'
    have h2 : 8 * K * L / Real.sqrt n ≤ 8 * K * M' * C' / M ^ 2 * j := by
      rw [div_le_iff₀ hsn]
      have hM2 : 0 < M ^ 2 := by positivity
      have : 8 * K * (L * M ^ 2) ≤ 8 * K * (M' * C' * Real.sqrt n * j) :=
        mul_le_mul_of_nonneg_left hLM (by positivity)
      calc 8 * K * L = 8 * K * (L * M ^ 2) / M ^ 2 := by field_simp
        _ ≤ 8 * K * (M' * C' * Real.sqrt n * j) / M ^ 2 := by gcongr
        _ = 8 * K * M' * C' / M ^ 2 * j * Real.sqrt n := by ring
    have hxc : x * (c * j) = (109 + 8 * K * M' * C' / M ^ 2) * j := by
      rw [hcdef]; field_simp
    rw [hxc]
    nlinarith
  calc (Measure.pi fun _ : Fin n => P)
        {y | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal (M * r n) ∧ x < |empProc P f y|}
      ≤ (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal x < empProcSup P Dr y} := by
        refine measure_mono fun y hy => ?_
        obtain ⟨f, hf, hfδ, hfx⟩ := hy
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hfx)).2 hfx)
          (le_iSup₂_of_le f ⟨hf, hfδ.le⟩ le_rfl)
    _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P Dr) / ENNReal.ofReal x :=
        measure_lt_le_outerLIntegral_div _ _ (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (x * (c * j)) / ENNReal.ofReal x := by
        gcongr
        exact hlib.trans (ENNReal.ofReal_le_ofReal hE)
    _ = ENNReal.ofReal (c * j) := by
        rw [← ENNReal.ofReal_div_of_pos hx, mul_div_cancel_left₀ _ hx.ne']

/-- **Theorem 3.13.8** (p. 572), bracketing case, for an i.i.d. sample with law
`P = μ ∘ X₀⁻¹`: if `P(η̂ₙ ∈ Hₙ) → 1`, the classes
`𝓓ₙ = {f_{θ,η} − f_{θ,η₀} : θ ∈ Θ, η ∈ Hₙ}` consist of measurable functions bounded by `K`,
`J_[](rₙ, 𝓓ₙ | 1, L₂(P)) → 0` and `J_[](rₙ, 𝓓ₙ | 1, L₂(P)) ≤ C √n rₙ²` for large `n`, and
`sup_θ ‖f_{θ,η̂ₙ} − f_{θ,η₀}‖_{P,2} = O*_P(rₙ)`, then (3.13.2) holds.

Deviations: the hypotheses are on the difference classes. Uniformly bounded `𝓕ₙ` give
uniformly bounded differences; for the entropy condition this needs `{f_{θ,η₀} : θ ∈ Θ}` to be
controlled as well (e.g. `η₀ ∈ Hₙ`), and then a pair of brackets gives
`N_[](2ε, 𝓓ₙ) ≤ N_[](ε, 𝓕ₙ) · N_[](ε, {f_{θ,η₀}})`, so the statement is not weaker than the
book's; that transfer is not formalized. The book states (3.13.7) as
`sup_θ P(f_{θ,η̂ₙ} − f_{θ,η₀})² = O*_P(δₙ)`, but its proof works on the balls
`‖f‖_{P,2} ≤ M δₙ`, which needs the squared norm to be `O*_P(δₙ²)`; the statement here follows
the proof: `sup_θ ‖f_{θ,η̂ₙ} − f_{θ,η₀}‖_{P,2} = O*_P(rₙ)` with `rₙ` in place of `δₙ`.
The uniform-entropy case is in `EmpiricalProcess.Statistics.RandomEmpiricalUniform`. -/
theorem tendsto_measure_sup_empProc_sub_of_l2Bracketing_rate [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {T H : Type*}
    {f : T → H → 𝒳 → ℝ} {Hn : ℕ → Set H} {η₀ : H} {K : ℝ} (hK : 0 < K)
    (hD : ∀ n, ∀ h ∈ paramDiffSet f (Hn n) η₀, Measurable h ∧ ∀ z, |h z| ≤ K)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hJ0 : Tendsto (fun n => l2BracketingIntegral (μ.map (X 0)) (r n)
      (paramDiffSet f (Hn n) η₀)) atTop (𝓝 0)) {C : ℝ}
    (hJC : ∀ᶠ n in atTop, (l2BracketingIntegral (μ.map (X 0)) (r n)
      (paramDiffSet f (Hn n) η₀)).toReal ≤ C * Real.sqrt n * r n ^ 2)
    {ηh : ℕ → Ω → H} (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0))
    (hrate : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ {ω | ∃ θ,
      ENNReal.ofReal (M * r n) ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 (μ.map (X 0))} ≤ η)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X 0)) (f θ (ηh n ω) - f θ η₀)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  refine tendsto_measure_sup_empProc_sub_of_rate (fun x' hx' M hM => ?_) hH hrate hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_empProc_gt_of_l2Bracketing_rate (μ.map (X 0)) hK hD hr hJ0 hJC hx'
      hM)
    (fun _ => zero_le) fun n => measure_sample_preimage_le μ X hX hind hid n
      {y | ∃ h ∈ paramDiffSet f (Hn n) η₀, eLpNorm h 2 (μ.map (X 0)) <
        ENNReal.ofReal (M * r n) ∧ x' < |empProc (μ.map (X 0)) h y|}

/-! ### Non-vacuity: scaled half-line indicators on `ℝ` -/

/-- The functions `f_{θ,η}(z) = η · 1{z ≤ θ}` on `ℝ`, `θ, η ∈ ℝ`, used in the examples below. -/
noncomputable def scaledIicIndicator (θ η : ℝ) : ℝ → ℝ :=
  fun z => η * (Iic θ).indicator 1 z

/-- For `η ∈ [0, 1]` and `η₀ = 0`, the differences `f_{θ,η} − f_{θ,0}` are nonincreasing with
values in `[0, η]`; in particular they lie in the monotone class `monotoneUnitClass`. -/
theorem scaledIicIndicator_sub_zero_mem {θ η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    scaledIicIndicator θ η - scaledIicIndicator θ 0 ∈ monotoneUnitClass ∧
      ∀ z, |(scaledIicIndicator θ η - scaledIicIndicator θ 0) z| ≤ η := by
  have heq : scaledIicIndicator θ η - scaledIicIndicator θ 0 =
      fun z => η * (Iic θ).indicator 1 z := by
    funext z; simp [scaledIicIndicator]
  have hind : ∀ z, (Iic θ).indicator (1 : ℝ → ℝ) z ∈ Icc (0 : ℝ) 1 := fun z => by
    by_cases hz : z ∈ Iic θ
    · rw [indicator_of_mem hz]; simp
    · rw [indicator_of_notMem hz]; simp
  rw [heq]
  refine ⟨⟨Or.inr fun z z' hzz' => ?_, fun z => ⟨?_, ?_⟩⟩, fun z => ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hη.1
    by_cases hz' : z' ∈ Iic θ
    · rw [indicator_of_mem hz', indicator_of_mem (show z ∈ Iic θ from le_trans hzz' hz')]
      simp
    · rw [indicator_of_notMem hz']; exact (hind z).1
  · exact mul_nonneg hη.1 (hind z).1
  · exact (mul_le_of_le_one_right hη.1 (hind z).2).trans hη.2
  · rw [abs_of_nonneg (mul_nonneg hη.1 (hind z).1)]
    exact mul_le_of_le_one_right hη.1 (hind z).2

/-- The difference classes `{f_{θ,η} − f_{θ,0} : θ ∈ ℝ, η ∈ [0, 1]}` lie in `monotoneUnitClass`,
consist of measurable functions, and are bounded by `1`. -/
theorem paramDiffSet_scaledIicIndicator {h : ℝ → ℝ}
    (hh : h ∈ paramDiffSet scaledIicIndicator (Icc 0 1) 0) :
    h ∈ monotoneUnitClass ∧ Measurable h ∧ ∀ z, |h z| ≤ 1 := by
  obtain ⟨θ, η, hη, rfl⟩ := hh
  obtain ⟨hmem, hb⟩ := scaledIicIndicator_sub_zero_mem (θ := θ) hη
  exact ⟨hmem, hmem.1.elim (fun h => h.measurable) fun h => h.measurable,
    fun z => (hb z).trans hη.2⟩

/-- `‖f_{θ,η} − f_{θ,0}‖_{Q,2} ≤ η` for `η ∈ [0, 1]` and a probability measure `Q`. -/
theorem eLpNorm_scaledIicIndicator_sub_le {Q : Measure ℝ} [IsProbabilityMeasure Q] {θ η : ℝ}
    (hη : η ∈ Icc (0 : ℝ) 1) :
    eLpNorm (scaledIicIndicator θ η - scaledIicIndicator θ 0) 2 Q ≤ ENNReal.ofReal η := by
  have hmem := (scaledIicIndicator_sub_zero_mem (θ := θ) hη).1
  have hm : Measurable (scaledIicIndicator θ η - scaledIicIndicator θ 0) :=
    hmem.1.elim (fun h => h.measurable) fun h => h.measurable
  have h := eLpNorm_le_of_ae_bound (μ := Q) (p := 2)
    (f := scaledIicIndicator θ η - scaledIicIndicator θ 0) (C := η) hm.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact (scaledIicIndicator_sub_zero_mem hη).2 z)
  simpa using h

/-- `‖1‖_{Q,2} = 1` for a probability measure `Q`. -/
theorem eLpNorm_const_one_two_eq_one {𝒴 : Type*} [MeasurableSpace 𝒴] {Q : Measure 𝒴}
    [IsProbabilityMeasure Q] : eLpNorm (fun _ : 𝒴 => (1 : ℝ)) 2 Q = 1 := by
  rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero Q)]
  simp

variable {X' : ℕ → Ω → ℝ}

/-- **Non-vacuity of Theorem 3.13.5 in the bracketing case**
(`tendsto_measure_sup_empProc_sub_of_l2Bracketing_envelope`): for an i.i.d. real sample with
any law `P = μ ∘ X₀⁻¹`, `f_{θ,η} = η · 1{· ≤ θ}`, `Hₙ = [0, 1]`, `η₀ = 0`, and any estimator
`η̂ₙ ∈ [0, 1]` with `η̂ₙ → 0` in outer probability (possibly depending on the sample),
`sup_θ |𝔾ₙ(η̂ₙ 1{· ≤ θ})| → 0` in outer probability. The difference classes lie in the monotone
class (finite bracketing integral), the envelopes are constant `1`. -/
theorem tendsto_measure_sup_empProc_scaledIicIndicator [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X' i)) (hind : ProbabilityTheory.iIndepFun X' μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X' i) (X' 0) μ μ) {ηh : ℕ → Ω → ℝ}
    (hηI : ∀ n ω, ηh n ω ∈ Icc (0 : ℝ) 1)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε ≤ ηh n ω}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X' 0))
      (scaledIicIndicator θ (ηh n ω) - scaledIicIndicator θ 0) (fun i : Fin n => X' i ω)|})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X' 0)) := inferInstance
  have hJm := l2BracketingIntegral_monotoneUnitClass_ne_top (Q := μ.map (X' 0))
  have hone := eLpNorm_const_one_two_eq_one (Q := μ.map (X' 0))
  refine tendsto_measure_sup_empProc_sub_of_l2Bracketing_envelope hX hind hid
    (G := fun _ _ => 1) (C := 1) (fun _ => measurable_const)
    (fun n h hh => ⟨(paramDiffSet_scaledIicIndicator hh).2.1,
      (paramDiffSet_scaledIicIndicator hh).2.2⟩)
    (fun n => by rw [hone, ENNReal.ofReal_one])
    (fun ε hε => tendsto_lintegral_indicator_sq measurable_const (by simp) hε)
    (fun δs hpos hlim => ?_) (by simp [hηI]) (fun ε hε => ?_) hx
  · have h := tendsto_l2BracketingIntegral_of_subset (P := μ.map (X' 0))
      (D := fun n => paramDiffSet scaledIicIndicator (Icc 0 1) 0)
      (fun n h hh => (paramDiffSet_scaledIicIndicator hh).1) hJm hpos hlim
    refine h.congr fun n => ?_
    rw [hone, ENNReal.toReal_one]
    simp [stdBracketingIntegral, l2BracketingIntegral, bracketingIntegral]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcons ε hε)
      (fun _ => zero_le) fun n => measure_mono ?_
    rintro ω ⟨θ, hθ⟩
    have h := hθ.trans (eLpNorm_scaledIicIndicator_sub_le (hηI n ω))
    exact (ENNReal.ofReal_le_ofReal_iff (hηI n ω).1).1 h

/-- **Non-vacuity of Theorem 3.13.8 in the bracketing case**
(`tendsto_measure_sup_empProc_sub_of_l2Bracketing_rate`): for an i.i.d. real sample with any law
`P = μ ∘ X₀⁻¹`, `f_{θ,η} = η · 1{· ≤ θ}`, `Hₙ = [0, 1]`, `η₀ = 0`, a rate `rₙ > 0` with
`rₙ → 0` and `√n rₙ² ≥ c > 0` for large `n` (for instance `rₙ = n^{-1/4}`), and an estimator
`η̂ₙ ∈ [0, 1]` with `η̂ₙ = O*_P(rₙ)`, `sup_θ |𝔾ₙ(η̂ₙ 1{· ≤ θ})| → 0` in outer probability. -/
theorem tendsto_measure_sup_empProc_scaledIicIndicator_of_rate [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X' i)) (hind : ProbabilityTheory.iIndepFun X' μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X' i) (X' 0) μ μ) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hrc : ∀ᶠ n : ℕ in atTop, c ≤ Real.sqrt n * r n ^ 2) {ηh : ℕ → Ω → ℝ}
    (hηI : ∀ n ω, ηh n ω ∈ Icc (0 : ℝ) 1)
    (hrate : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      μ {ω | M * r n ≤ ηh n ω} ≤ η)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X' 0))
      (scaledIicIndicator θ (ηh n ω) - scaledIicIndicator θ 0) (fun i : Fin n => X' i ω)|})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X' 0)) := inferInstance
  have hJm := l2BracketingIntegral_monotoneUnitClass_ne_top (Q := μ.map (X' 0))
  set Jm := (l2BracketingIntegral (μ.map (X' 0)) 1 monotoneUnitClass).toReal with hJmdef
  have hsub : paramDiffSet scaledIicIndicator (Icc 0 1) 0 ⊆ monotoneUnitClass :=
    fun h hh => (paramDiffSet_scaledIicIndicator hh).1
  refine tendsto_measure_sup_empProc_sub_of_l2Bracketing_rate hX hind hid (K := 1) one_pos
    (fun n h hh => ⟨(paramDiffSet_scaledIicIndicator hh).2.1,
      (paramDiffSet_scaledIicIndicator hh).2.2⟩) hr
    (tendsto_l2BracketingIntegral_of_subset (D := fun _ => paramDiffSet scaledIicIndicator
      (Icc 0 1) 0) (fun _ => hsub) hJm hr hr0) (C := Jm / c) ?_
    (by simp [hηI]) (fun η hη => ?_) hx
  · filter_upwards [hrc, hr0.eventually (ge_mem_nhds one_pos)] with n hn hn1
    have hle : l2BracketingIntegral (μ.map (X' 0)) (r n)
        (paramDiffSet scaledIicIndicator (Icc 0 1) 0) ≤
        l2BracketingIntegral (μ.map (X' 0)) 1 monotoneUnitClass :=
      (bracketingIntegral_mono_set hsub).trans (bracketingIntegral_mono_radius _ hn1)
    have hJm0 : 0 ≤ Jm := ENNReal.toReal_nonneg
    calc (l2BracketingIntegral (μ.map (X' 0)) (r n)
          (paramDiffSet scaledIicIndicator (Icc 0 1) 0)).toReal ≤ Jm :=
          ENNReal.toReal_mono hJm hle
      _ = Jm / c * c := by field_simp
      _ ≤ Jm / c * (Real.sqrt n * r n ^ 2) := by gcongr
      _ = Jm / c * Real.sqrt n * r n ^ 2 := by ring
  · obtain ⟨M, hM, hev⟩ := hrate η hη
    refine ⟨M, hM, hev.mono fun n hn => le_trans (measure_mono ?_) hn⟩
    rintro ω ⟨θ, hθ⟩
    have h := hθ.trans (eLpNorm_scaledIicIndicator_sub_le (hηI n ω))
    exact (ENNReal.ofReal_le_ofReal_iff (hηI n ω).1).1 h

end RandomEmpirical

end EmpiricalProcess
