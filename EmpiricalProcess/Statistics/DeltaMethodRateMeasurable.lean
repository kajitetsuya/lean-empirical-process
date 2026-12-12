/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodMeasurable

/-!
# The second line of (3.10.10) for Theorem 3.10.15, and conditional versus joint measurability

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10.3,
pp. 523–526. Notation and encodings as in `Statistics/DeltaMethodMeasurable.lean`
(`condCoverGap`, `CondAsymptoticallyMeasurableOuterProb`, `CondAsymptoticallyMeasurableAS`) and
`Statistics/DeltaMethodUniform.lean` (the first line of (3.10.10) for Theorem 3.10.15).

## Main declarations

* **Theorem 3.10.15, second line of (3.10.10)** (p. 525):
  `condAsymptoticallyMeasurableAS_of_remainderRate` (general form) and
  `condAsymptoticallyMeasurableAS_of_frechetRate` (the book's rate hypotheses). Tool:
  `div_max_opNorm_mem_BL1` (`h ∘ φ'` is `max(1, ‖φ'‖)` times a member of `BL₁`).
* **Conditional versus joint asymptotic measurability.**
  `ofReal_outerExp_sub_innerExp_eq_lintegral_condCoverGap`: for `|T| ≤ 1` the joint gap
  `E*T − E_*T` on the product *equals* the mean over the data of the conditional gap
  `E_M T* − E_M T_*` (and of its truncation at `2`,
  `ofReal_outerExp_sub_innerExp_le_lintegral_condCoverGap`).
  `CondAsymptoticallyMeasurableOuterProb.tendsto_outerExp_sub_innerExp` (the converse of
  `condAsymptoticallyMeasurableOuterProb_of_asymptoticallyMeasurable` for `BL₁` test functions),
  `CondAsymptoticallyMeasurableAS.tendsto_outerExp_sub_innerExp`,
  `CondAsymptoticallyMeasurableAS.condAsymptoticallyMeasurableOuterProb`.
  `prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb` and
  `prodCondWeakConvOuterProb_iff_condAsymptoticallyMeasurableOuterProb`,
  `ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb`: together with the first
  line of (3.10.9) in outer probability, the conditional notion gives joint weak convergence on
  the product, hence asymptotic measurability for all bounded continuous test functions
  (`ProdCondWeakConvOuterProb`, the form of Theorem 3.7.1 (iii)); conversely.
  Counterexample (`not_asymptoticallyMeasurable_sinSq`): without the first line, conditional
  asymptotic measurability (in outer probability and almost surely, with jointly vanishing `BL₁`
  gaps) does not imply joint asymptotic measurability in the sense of Definition 1.3.7 (bounded
  continuous test functions).

## Hypotheses of Theorem 3.10.15: correspondence with the book

* `P_n(ω), P̂_n(ω, w) ∈ D_φ` is the book's hypothesis ("maps with values in `D_φ`"); it is
  needed here only for all large `n`.
* Display (3.10.14) is starred in the book (`limsup r_n ‖P_n − P‖* / b_n ≤ 1` almost surely,
  p. 525), and Theorem 3.10.13 likewise assumes outer almost sure convergence (p. 524). The
  hypothesis here is the same statement: measurable majorants `V_n ≥ ‖P_n − P‖` (`V_n` plays
  `‖P_n − P‖*`) with `V_n ≤ a_n` eventually, respectively `limsup r_n V_n / b_n ≤ 1`, almost
  surely. For measurable `P_n` take `V_n = ‖P_n − P‖`.
* The derivative `φ'` is a continuous linear map on all of `D`, as in the book's Fréchet
  assumption for this theorem.

## Deviations (Theorem 3.10.15)

* As for the first line (`conditionalDeltaMethod_ae_of_remainderRate`): general rates `r_n → ∞`
  and weight laws, a deterministic `a_n → 0` in place of (3.10.14) and `b_n` in the general
  form, `q` monotone on `[0, ∞)` only, the hypothesis `√n(P_n − P) ⇝ G` omitted. No
  separability of the limit `L` is needed for the second line.

## Proof (Theorem 3.10.15)

The book's proof bounds only the first line of (3.10.10); the second is proved here as in
`Statistics/DeltaMethodMeasurable.lean`, with `G = h ∘ φ'` itself (Lipschitz, since `φ'` is
continuous linear) instead of a Lipschitz approximation near a compact set, the closed ball
`K₀ = {‖z‖ ≤ M}` carrying most of the mass of `L` (no compactness needed), and the remainder bound
`‖r_n(φ(P̂_n) − φ(P_n)) − φ'(r_n(P̂_n − P_n))‖ ≤ 2 r_n q(a_n + (M + 1)/r_n)` on
`{‖r_n(P̂_n − P_n)‖ < M + 1}` off the measurable bad sets `{V_n > a_n}`.

## Remark

`ProdCondWeakConvOuterAS` is by definition the first line almost uniformly together with
`CondAsymptoticallyMeasurableAS` (`prodCondWeakConvOuterAS_iff`); it implies the
outer-probability mode jointly (`ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Theorem 3.10.15: the second line almost surely -/

section Rate

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace D] [BorelSpace D] in
/-- For `h ∈ BL₁(E)` and a continuous linear `φ' : D → E`, `h ∘ φ'` is `max(1, ‖φ'‖)` times a
member of `BL₁(D)`. -/
theorem div_max_opNorm_mem_BL1 {h : E → ℝ} (hh : h ∈ BL1 E) (φ' : D →L[ℝ] E) :
    (fun x => h (φ' x) / max 1 ‖φ'‖) ∈ BL1 D := by
  have hk1 : (1 : ℝ) ≤ max 1 ‖φ'‖ := le_max_left _ _
  have hk0 : 0 < max 1 ‖φ'‖ := lt_of_lt_of_le one_pos hk1
  refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · rw [abs_div, abs_of_pos hk0, div_le_one hk0]; exact (hh.1 _).trans hk1
  · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hk0, NNReal.coe_one, one_mul,
      div_le_iff₀ hk0]
    have h1 : |h (φ' x) - h (φ' y)| ≤ dist (φ' x) (φ' y) := by
      have := hh.2.dist_le_mul (φ' x) (φ' y)
      rwa [Real.dist_eq, NNReal.coe_one, one_mul] at this
    have h2 : dist (φ' x) (φ' y) ≤ ‖φ'‖ * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact φ'.le_opNorm _
    have h3 : ‖φ'‖ ≤ max 1 ‖φ'‖ := le_max_right _ _
    nlinarith [dist_nonneg (x := x) (y := y), norm_nonneg φ']

/-- **Theorem 3.10.15, second line of (3.10.10)** (van der Vaart and Wellner (2023), p. 525, with
displays (3.10.9)–(3.10.10), p. 523), general form. Let `φ'` be continuous linear with remainder
`‖φ(P + h) − φ(P) − φ'(h)‖ ≤ q(‖h‖)` for `‖h‖ ≤ η₀`, `P + h ∈ D_φ`, `q` monotone on `[0, ∞)`;
`r_n → ∞`, `a_n → 0` with `a_n ≥ 0` eventually and `limsup r_n q(a_n + M/r_n) ≤ 0` for every
`M > 0`. Suppose `P_n(ω), P̂_n(ω, w) ∈ D_φ` for all `ω, w` and all large `n` (the book: maps
with values in `D_φ`), the sections `w ↦ P̂_n(ω, w)` are `ξ_n`-a.e. measurable for all large
`n` almost surely, `‖P_n − P‖* ≤ a_n` eventually almost surely (measurable majorants
`V_n ≥ ‖P_n − P‖`, playing `‖P_n − P‖*`, with `V_n ≤ a_n` eventually almost surely), and
for `r_n(P̂_n − P_n)` the first line of (3.10.9) holds almost
surely and the second line holds almost surely. Then the second line of (3.10.10) holds almost
surely (equivalently outer almost surely): `r_n(φ(P̂_n) − φ(P_n))` is conditionally
asymptotically measurable almost surely. (The first line is
`conditionalDeltaMethod_ae_of_remainderRate`.) -/
theorem condAsymptoticallyMeasurableAS_of_remainderRate {φ : D → E} {Dφ : Set D} {P : D}
    (φ' : D →L[ℝ] E) {q : ℝ → ℝ} (hq : MonotoneOn q (Ici 0)) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hrem : ∀ h : D, ‖h‖ ≤ η₀ → P + h ∈ Dφ → ‖φ (P + h) - φ P - φ' h‖ ≤ q ‖h‖)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (ha0 : ∀ᶠ n in atTop, 0 ≤ a n)
    (hrate : ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n * q (a n + M / r n) ≤ ε)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ℕ → Ω → D} {Ph : ∀ n, Ω → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, AEMeasurable (Ph n ω) (ξ n))
    (hPa : ∃ V : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (V n) ∧ ∀ ω, edist (Pn n ω) P ≤ V n ω) ∧
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, V n ω ≤ ENNReal.ofReal (a n))
    {L : Measure D} [IsProbabilityMeasure L]
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0))
    (hmeas : CondAsymptoticallyMeasurableAS μ ξ (fun n ω w => r n • (Ph n ω w - Pn n ω))
      atTop) :
    CondAsymptoticallyMeasurableAS μ ξ (fun n ω w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      atTop := by
  intro h hh
  obtain ⟨V, hV, hVa⟩ := hPa
  set k : ℝ := max 1 ‖φ'‖ with hkdef
  have hk0 : 0 < k := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hGBL : (fun x => h (φ' x) / k) ∈ BL1 D := div_max_opNorm_mem_BL1 hh φ'
  set B : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (a n) < V n ω} with hBdef
  have hB : ∀ n, MeasurableSet (B n) := fun n => measurableSet_lt measurable_const (hV n).1
  set Z : ∀ n, Ω → W n → D := fun n ω w => r n • (Ph n ω w - Pn n ω) with hZdef
  -- the bound for one tolerance `ε₀`
  have key : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, condCoverGap μ (ξ n)
      (fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1)))) ω ≤ ENNReal.ofReal ε₀ := by
    intro ε₀ hε₀
    set η : ℝ := ε₀ / 40 with hηdef
    have hη0 : 0 < η := by positivity
    obtain ⟨M, hM0, hLK⟩ := exists_measure_compl_closedBall_le L hη0
    set K₀ : Set D := closedBall 0 M with hK₀def
    have hKne : K₀.Nonempty := ⟨0, mem_closedBall_self hM0.le⟩
    obtain ⟨hfBL, hf0, -, -, hfK⟩ := truncInfDist_props hKne (one_pos : (0 : ℝ) < 1)
    set kf : ℝ := max 1 (1 / (1 : ℝ)) with hkfdef
    have hkf0 : 0 < kf := lt_of_lt_of_le one_pos (le_max_left _ _)
    set f : D → ℝ := fun x => min 1 (infDist x K₀ / 1) with hfdef
    have hIf : ∫ x, f x ∂L ≤ ε₀ / 40 :=
      (integral_truncInfDist_le isClosed_closedBall one_pos).trans
        (ENNReal.toReal_le_of_le_ofReal hη0.le hLK)
    have hsmall : Tendsto (fun n => a n + (M + 1) / r n) atTop (𝓝 0) := by
      simpa using ha.add (tendsto_const_nhds.div_atTop hr)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hPn.and hPh).and
      ((hsmall.eventually (gt_mem_nhds hη₀)).and
        ((hrate (M + 1) (by positivity) (ε₀ / 40) (by positivity)).and
          ((hr.eventually_gt_atTop 0).and ha0))))
    have hcoreAll : ∀ᵐ ω ∂μ, ∀ n, N ≤ n → condCoverGap μ (ξ n)
        (fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1)))) ω ≤
        ENNReal.ofReal k * condCoverGap μ (ξ n) (fun p => h (φ' (Z n p.1 p.2)) / k) ω +
          ENNReal.ofReal (2 * (ε₀ / 10)) +
          4 * (ENNReal.ofReal kf * condCoverGap μ (ξ n) (fun p => f (Z n p.1 p.2) / kf) ω) +
          4 * (B n).indicator 1 ω + 4 * ∫⁻ w, ENNReal.ofReal (f (Z n ω w)) ∂ξ n := by
      refine ae_all_iff.2 fun n => ?_
      by_cases hnN : N ≤ n
      swap
      · exact Eventually.of_forall fun ω hn => absurd hn hnN
      obtain ⟨⟨hPn', hPh'⟩, hn1, hn2, hrn, han⟩ := hN n hnN
      have hT2 : ∀ ω w, |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - h (φ' (Z n ω w))| ≤ 2 :=
        fun ω w => by
          have := hh.1 (r n • (φ (Ph n ω w) - φ (Pn n ω))); have := hh.1 (φ' (Z n ω w))
          calc _ ≤ |h (r n • (φ (Ph n ω w) - φ (Pn n ω)))| + |h (φ' (Z n ω w))| :=
                abs_sub _ _
            _ ≤ 2 := by linarith
      have hgood : ∀ ω ∉ B n, ∀ w, |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) -
          h (φ' (Z n ω w))| ≤ ε₀ / 10 + 2 * f (Z n ω w) := by
        intro ω hω w
        have hdist : ‖Pn n ω - P‖ ≤ a n := by
          have h1 : V n ω ≤ ENNReal.ofReal (a n) := not_lt.1 hω
          rw [← dist_eq_norm]
          exact (edist_le_ofReal han).1 (((hV n).2 ω).trans h1)
        by_cases hz : Z n ω w ∈ thickening 1 K₀
        · obtain ⟨z, hzK, hdz⟩ := mem_thickening_iff.1 hz
          have hzM : ‖z‖ ≤ M := by simpa [hK₀def] using hzK
          have hZM : ‖r n • (Ph n ω w - Pn n ω)‖ < M + 1 := by
            have := norm_le_norm_add_norm_sub' (r n • (Ph n ω w - Pn n ω)) z
            rw [← dist_eq_norm] at this
            have hdz' : dist (r n • (Ph n ω w - Pn n ω)) z < 1 := hdz
            linarith
          have hdiff : ‖Ph n ω w - Pn n ω‖ < (M + 1) / r n := by
            rw [norm_smul, Real.norm_of_nonneg hrn.le] at hZM
            rw [lt_div_iff₀ hrn]; linarith
          set h₁ := Ph n ω w - P
          set h₂ := Pn n ω - P
          have hb0 : 0 ≤ a n + (M + 1) / r n := by positivity
          have hh₁ : ‖h₁‖ ≤ a n + (M + 1) / r n := by
            calc ‖h₁‖ = ‖(Ph n ω w - Pn n ω) + h₂‖ := by congr 1; simp [h₁, h₂]
              _ ≤ ‖Ph n ω w - Pn n ω‖ + ‖h₂‖ := norm_add_le _ _
              _ ≤ a n + (M + 1) / r n := by linarith
          have hh₂ : ‖h₂‖ ≤ a n + (M + 1) / r n := by
            have : 0 ≤ (M + 1) / r n := by positivity
            linarith
          have hq₁ : ‖φ (P + h₁) - φ P - φ' h₁‖ ≤ q (a n + (M + 1) / r n) :=
            (hrem h₁ (hh₁.trans hn1.le) (by simpa [h₁] using hPh' ω w)).trans
              (hq (norm_nonneg _) hb0 hh₁)
          have hq₂ : ‖φ (P + h₂) - φ P - φ' h₂‖ ≤ q (a n + (M + 1) / r n) :=
            (hrem h₂ (hh₂.trans hn1.le) (by simpa [h₂] using hPn' ω)).trans
              (hq (norm_nonneg _) hb0 hh₂)
          have e : r n • (φ (Ph n ω w) - φ (Pn n ω)) - φ' (r n • (Ph n ω w - Pn n ω)) =
              r n • ((φ (P + h₁) - φ P - φ' h₁) - (φ (P + h₂) - φ P - φ' h₂)) := by
            have e1 : P + h₁ = Ph n ω w := by simp [h₁]
            have e2 : P + h₂ = Pn n ω := by simp [h₂]
            have e3 : Ph n ω w - Pn n ω = h₁ - h₂ := by simp [h₁, h₂]
            rw [e1, e2, e3, map_smul, map_sub, ← smul_sub]
            congr 1; abel
          have hd : dist (r n • (φ (Ph n ω w) - φ (Pn n ω))) (φ' (Z n ω w)) ≤ ε₀ / 20 := by
            show dist (r n • (φ (Ph n ω w) - φ (Pn n ω))) (φ' (r n • (Ph n ω w - Pn n ω))) ≤ _
            rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hrn.le]
            calc r n * ‖(φ (P + h₁) - φ P - φ' h₁) - (φ (P + h₂) - φ P - φ' h₂)‖
                ≤ r n * (q (a n + (M + 1) / r n) + q (a n + (M + 1) / r n)) :=
                  mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hq₁ hq₂))
                    hrn.le
              _ = 2 * (r n * q (a n + (M + 1) / r n)) := by ring
              _ ≤ ε₀ / 20 := by linarith
          have hl : |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - h (φ' (Z n ω w))| ≤
              dist (r n • (φ (Ph n ω w) - φ (Pn n ω))) (φ' (Z n ω w)) := by
            have := hh.2.dist_le_mul (r n • (φ (Ph n ω w) - φ (Pn n ω))) (φ' (Z n ω w))
            rwa [Real.dist_eq, NNReal.coe_one, one_mul] at this
          have := hf0 (Z n ω w)
          linarith
        · rw [show f (Z n ω w) = 1 from hfK _ hz]
          have := hT2 ω w
          linarith
      filter_upwards [condCoverGap_ae_le_of_approx (μ := μ) (ν := ξ n) (Z := Z n)
        (T := fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1))))
        (G := fun x => h (φ' x)) (f := f) (kG := k) (kf := kf) (a := ε₀ / 10) hk0 hkf0
        (by positivity) hGBL hfBL hf0 hT2 (hB n) hgood] with ω hω _
      exact hω
    filter_upwards [hcoreAll, hVa, hboot, hmeas _ hGBL, hmeas _ hfBL, hPhm]
      with ω hA hb hc hd1 hd2 he
    filter_upwards [eventually_ge_atTop N, hb,
      (ENNReal.tendsto_nhds_zero.1 hd1) _ (ENNReal.ofReal_pos.2 (by positivity :
        0 < ε₀ / (5 * k))),
      (ENNReal.tendsto_nhds_zero.1 hd2) _ (ENNReal.ofReal_pos.2 (by positivity :
        0 < ε₀ / (20 * kf))),
      (Metric.tendsto_nhds.1 hc) (ε₀ / (40 * kf)) (by positivity), he]
      with n hnN hBn hg₁ hg₂ hdn hmn
    have hBω : ω ∉ B n := fun hmem => absurd hBn (not_le.2 hmem)
    have hZm : AEMeasurable (Z n ω) (ξ n) :=
      (show Continuous fun x : D => r n • (x - Pn n ω) by fun_prop).measurable.comp_aemeasurable
        hmn
    have hJ : ∫⁻ w, ENNReal.ofReal (f (Z n ω w)) ∂ξ n ≤ ENNReal.ofReal (ε₀ / 20) := by
      refine (lintegral_ofReal_le_integral_add_dBL (L := L) hZm hkf0 hfBL hf0).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)] at hdn
      have : kf * dBL ((ξ n).map (Z n ω)) L ≤ ε₀ / 40 := by
        have h' := hdn.le
        rw [div_mul_eq_div_div, le_div_iff₀ hkf0] at h'
        linarith
      linarith
    have hA' := hA n hnN
    rw [indicator_of_notMem hBω] at hA'
    exact hA'.trans (transferBound_le_ofReal hε₀ hk0 hkf0 hg₁ hg₂ hJ)
  -- combine countably many tolerances
  filter_upwards [ae_all_iff.2 fun j : ℕ => key (1 / ((j : ℝ) + 1)) (by positivity)] with ω hω
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  rcases eq_or_ne τ ∞ with rfl | hτt
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hτ.ne' hτt)
  refine (hω j).mono fun n hn => hn.trans ?_
  rw [← ENNReal.ofReal_toReal hτt]
  exact ENNReal.ofReal_le_ofReal hj.le

/-- **Theorem 3.10.15, second line of (3.10.10)** (van der Vaart and Wellner (2023), p. 525) with
the book's rate hypotheses: `φ` Fréchet differentiable at `P` with rate function `q`
(`‖rem(h)‖ ≤ K₀ q(‖h‖)` for `‖h‖ ≤ η₀`, `q` monotone on `[0, ∞)`), display (3.10.14)
(measurable majorants `V_n ≥ ‖P_n − P‖` with, almost surely, for every `c₁ > 1` eventually
`V_n ≤ c₁ b_n / r_n`; this is the book's (3.10.14), `limsup r_n ‖P_n − P‖* / b_n ≤ 1` (take
`V_n = ‖P_n − P‖*`), for `b_n, r_n > 0`), `b_n → ∞`, `b_n = o(r_n)` and
`r_n q(c b_n / r_n) → 0` for some `c > 1`. Derived from
`condAsymptoticallyMeasurableAS_of_remainderRate` with `a_n = c₁ b_n / r_n`,
`c₁ = (1 + c)/2`. -/
theorem condAsymptoticallyMeasurableAS_of_frechetRate {φ : D → E} {Dφ : Set D} {P : D}
    (φ' : D →L[ℝ] E) {q : ℝ → ℝ} (hq : MonotoneOn q (Ici 0)) {K₀ η₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hη₀ : 0 < η₀)
    (hrem : ∀ h : D, ‖h‖ ≤ η₀ → P + h ∈ Dφ → ‖φ (P + h) - φ P - φ' h‖ ≤ K₀ * q ‖h‖)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    (hbr : Tendsto (fun n => b n / r n) atTop (𝓝 0)) {c : ℝ} (hc : 1 < c)
    (hqc : Tendsto (fun n => r n * q (c * b n / r n)) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ℕ → Ω → D} {Ph : ∀ n, Ω → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, AEMeasurable (Ph n ω) (ξ n))
    (hLIL : ∃ V : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (V n) ∧ ∀ ω, edist (Pn n ω) P ≤ V n ω) ∧
      ∀ᵐ ω ∂μ, ∀ c₁ : ℝ, 1 < c₁ → ∀ᶠ n in atTop, V n ω ≤ ENNReal.ofReal (c₁ * b n / r n))
    {L : Measure D} [IsProbabilityMeasure L]
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0))
    (hmeas : CondAsymptoticallyMeasurableAS μ ξ (fun n ω w => r n • (Ph n ω w - Pn n ω))
      atTop) :
    CondAsymptoticallyMeasurableAS μ ξ (fun n ω w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      atTop := by
  set c₁ : ℝ := (1 + c) / 2 with hc₁
  have hc₁1 : 1 < c₁ := by rw [hc₁]; linarith
  have hc₁c : c₁ < c := by rw [hc₁]; linarith
  obtain ⟨V, hV, hVa⟩ := hLIL
  refine condAsymptoticallyMeasurableAS_of_remainderRate (q := fun t => K₀ * q t)
    (a := fun n => c₁ * b n / r n) φ'
    (fun x hx y hy hxy => mul_le_mul_of_nonneg_left (hq hx hy hxy) hK₀) hη₀ hrem hr ?_ ?_ ?_
    hPn hPh hPhm ⟨V, hV, ?_⟩ hboot hmeas
  · simpa [mul_div_assoc] using hbr.const_mul c₁
  · filter_upwards [hr.eventually_gt_atTop 0, hb.eventually_ge_atTop 0] with n hrn hb0
    positivity
  · intro M hM ε hε
    have hK : Tendsto (fun n => K₀ * (r n * q (c * b n / r n))) atTop (𝓝 0) := by
      simpa using hqc.const_mul K₀
    filter_upwards [hK.eventually (gt_mem_nhds hε), hr.eventually_gt_atTop 0,
      hb.eventually_ge_atTop (M / (c - c₁)), hb.eventually_ge_atTop 0] with n hn hrn hbn hb0
    have hMb : M ≤ (c - c₁) * b n := by
      rwa [div_le_iff₀' (by linarith)] at hbn
    have harg : c₁ * b n / r n + M / r n ≤ c * b n / r n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hrn.le
    have h0 : 0 ≤ c₁ * b n / r n + M / r n := by positivity
    have := hq h0 (h0.trans harg) harg
    calc r n * (K₀ * q (c₁ * b n / r n + M / r n)) ≤ r n * (K₀ * q (c * b n / r n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hK₀) hrn.le
      _ = K₀ * (r n * q (c * b n / r n)) := by ring
      _ ≤ ε := hn.le
  · filter_upwards [hVa] with ω hω
    exact hω c₁ hc₁1

end Rate

/-! ### Conditional versus joint asymptotic measurability -/

section Converse

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {μ : Measure Ω} {ν : Measure W}

/-- With a probability weight law, the sandwiches of `exists_sandwich_lintegral_le_condCoverGap`
(values in `[−1, 1]`) satisfy `E_M (U − V)(ω) ≤ min(2, E_M T*(ω) − E_M T_*(ω))`. -/
theorem lintegral_ofReal_sub_le_min_condCoverGap [IsProbabilityMeasure ν] {T U V : Ω × W → ℝ}
    (hU1 : ∀ p, |U p| ≤ 1) (hV1 : ∀ p, |V p| ≤ 1)
    (hI : ∀ ω, ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν ≤ condCoverGap μ ν T ω) (ω : Ω) :
    ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν ≤ min 2 (condCoverGap μ ν T ω) := by
  refine le_min ?_ (hI ω)
  calc ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν ≤ ∫⁻ _w, ENNReal.ofReal 2 ∂ν :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (by
          linarith [(abs_le.1 (hU1 (ω, w))).2, (abs_le.1 (hV1 (ω, w))).1])
    _ = 2 := by rw [lintegral_const, measure_univ, mul_one]; simp

/-- **The joint gap is at most the mean conditional gap**: for `|T| ≤ 1` on the product,
`E*T − E_*T ≤ ∫ min(2, E_M T* − E_M T_*) dμ`, the stars taken jointly. With
`lintegral_condCoverGap_le` (the reverse inequality without the truncation), the joint gap and
the mean conditional gap are comparable. -/
theorem ofReal_outerExp_sub_innerExp_le_lintegral_condCoverGap [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : Ω × W → ℝ} (hT : ∀ p, |T p| ≤ 1) :
    ENNReal.ofReal (outerExp (μ.prod ν) T - innerExp (μ.prod ν) T) ≤
      ∫⁻ ω, min 2 (condCoverGap μ ν T ω) ∂μ := by
  obtain ⟨U, V, hUm, hVm, hVT, hTU, hU1, hV1, hI0⟩ :=
    exists_sandwich_lintegral_le_condCoverGap (ν := ν) μ hT
  have hI := lintegral_ofReal_sub_le_min_condCoverGap hU1 hV1 hI0
  have hb : IsBoundedMap T := ⟨1, hT⟩
  have hUi : Integrable U (μ.prod ν) := Integrable.of_bound hUm.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hU1 p)
  have hVi : Integrable V (μ.prod ν) := Integrable.of_bound hVm.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hV1 p)
  have h1 : outerExp (μ.prod ν) T ≤ ∫ p, U p ∂(μ.prod ν) := outerExp_le_integral hb hUm hUi hTU
  have h2 : ∫ p, V p ∂(μ.prod ν) ≤ innerExp (μ.prod ν) T := by
    have := outerExp_le_integral (μ := μ.prod ν) hb.neg hVm.neg hVi.neg
      (fun p => by show -T p ≤ -V p; linarith [hVT p])
    simp only [Pi.neg_apply, integral_neg] at this
    simp only [innerExp]
    linarith
  have hm : Measurable fun p : Ω × W => ENNReal.ofReal (U p - V p) := (hUm.sub hVm).ennreal_ofReal
  calc ENNReal.ofReal (outerExp (μ.prod ν) T - innerExp (μ.prod ν) T)
      ≤ ENNReal.ofReal (∫ p, (U p - V p) ∂(μ.prod ν)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_sub hUi hVi]; linarith
    _ = ∫⁻ p, ENNReal.ofReal (U p - V p) ∂(μ.prod ν) :=
        ofReal_integral_eq_lintegral_ofReal (hUi.sub hVi)
          (Eventually.of_forall fun p => by
            show (0 : ℝ) ≤ U p - V p; linarith [hVT p, hTU p])
    _ = ∫⁻ ω, ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν ∂μ :=
        lintegral_prod _ hm.aemeasurable
    _ ≤ ∫⁻ ω, min 2 (condCoverGap μ ν T ω) ∂μ := lintegral_mono hI

/-- **The joint gap equals the mean conditional gap**: for `|T| ≤ 1` on the product,
`E*T − E_*T = ∫ (E_M T* − E_M T_*) dμ = ∫ min(2, E_M T* − E_M T_*) dμ`, the stars taken jointly
(`lintegral_condCoverGap_le` and `ofReal_outerExp_sub_innerExp_le_lintegral_condCoverGap`). -/
theorem ofReal_outerExp_sub_innerExp_eq_lintegral_condCoverGap [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : Ω × W → ℝ} (hT : ∀ p, |T p| ≤ 1) :
    ENNReal.ofReal (outerExp (μ.prod ν) T - innerExp (μ.prod ν) T) =
      ∫⁻ ω, condCoverGap μ ν T ω ∂μ ∧
    ENNReal.ofReal (outerExp (μ.prod ν) T - innerExp (μ.prod ν) T) =
      ∫⁻ ω, min 2 (condCoverGap μ ν T ω) ∂μ := by
  have h1 := ofReal_outerExp_sub_innerExp_le_lintegral_condCoverGap (μ := μ) (ν := ν) hT
  have h2 := lintegral_condCoverGap_le (μ := μ) (ν := ν) ⟨1, hT⟩
  have h3 : ∫⁻ ω, min 2 (condCoverGap μ ν T ω) ∂μ ≤ ∫⁻ ω, condCoverGap μ ν T ω ∂μ :=
    lintegral_mono fun ω => min_le_right _ _
  have e := le_antisymm (h1.trans h3) h2
  exact ⟨e, le_antisymm h1 (h3.trans e.symm.le)⟩

/-- The truncated gap is at most `ε` plus twice the indicator of `{gap > ε}`. -/
theorem min_condCoverGap_le (T : Ω × W → ℝ) (ε : ℝ≥0∞) (ω : Ω) :
    min 2 (condCoverGap μ ν T ω) ≤
      ε + 2 * {ω | ε < condCoverGap μ ν T ω}.indicator 1 ω := by
  by_cases hω : ε < condCoverGap μ ν T ω
  · rw [indicator_of_mem (show ω ∈ {ω | ε < condCoverGap μ ν T ω} from hω)]
    simp only [Pi.one_apply, mul_one]
    exact (min_le_left _ _).trans le_add_self
  · rw [indicator_of_notMem (show ω ∉ {ω | ε < condCoverGap μ ν T ω} from hω)]
    simp only [mul_zero, add_zero]
    exact (min_le_right _ _).trans (not_lt.1 hω)

end Converse

section ConverseLimits

variable {ι : Type*} {W : ι → Type*} [∀ i, MeasurableSpace (W i)] {D : Type*}
  [PseudoMetricSpace D] {l : Filter ι}

/-- A nonnegative real net whose `ofReal` tends to zero tends to zero (Mathlib has only the
forward direction, `ENNReal.tendsto_ofReal`). -/
theorem tendsto_of_ofReal_tendsto_zero {g : ι → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (h : Tendsto (fun i => ENNReal.ofReal (g i)) l (𝓝 0)) : Tendsto g l (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simp only [Function.comp_def, ENNReal.toReal_ofReal (hg0 _), ENNReal.toReal_zero] at this
  exact this

/-- Conditional asymptotic measurability in outer probability makes the mean truncated
conditional gaps tend to zero, for every `h ∈ BL₁`. -/
theorem CondAsymptoticallyMeasurableOuterProb.tendsto_lintegral_min_condCoverGap
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {ξ : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (ξ i)]
    {Y : ∀ i, Ω i → W i → D} (hY : CondAsymptoticallyMeasurableOuterProb μ ξ Y l)
    {h : D → ℝ} (hh : h ∈ BL1 D) :
    Tendsto (fun i => ∫⁻ ω, min 2 (condCoverGap (μ i) (ξ i) (fun p => h (Y i p.1 p.2)) ω)
      ∂μ i) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ∞ with rfl | hδt
  · exact Eventually.of_forall fun _ => le_top
  set d : ℝ := δ.toReal with hd
  have hd0 : 0 < d := ENNReal.toReal_pos hδ.ne' hδt
  have hlim := hY h hh (d / 2) (by positivity)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (ENNReal.ofReal (d / 4))
    (ENNReal.ofReal_pos.2 (by positivity))] with i hi
  set S : Set (Ω i) := {ω | ENNReal.ofReal (d / 2) <
    condCoverGap (μ i) (ξ i) (fun p => h (Y i p.1 p.2)) ω} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (measurable_condCoverGap _)
  calc ∫⁻ ω, min 2 (condCoverGap (μ i) (ξ i) (fun p => h (Y i p.1 p.2)) ω) ∂μ i
      ≤ ∫⁻ ω, (ENNReal.ofReal (d / 2) + 2 * S.indicator 1 ω) ∂μ i :=
        lintegral_mono fun ω => min_condCoverGap_le _ _ ω
    _ = ENNReal.ofReal (d / 2) + 2 * μ i S := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (measurable_one.indicator hSm), lintegral_indicator_one hSm]
    _ ≤ ENNReal.ofReal (d / 2) + 2 * ENNReal.ofReal (d / 4) := by gcongr
    _ = δ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity), hd]
        rw [show δ.toReal / 2 + 2 * (δ.toReal / 4) = δ.toReal by ring, ENNReal.ofReal_toReal hδt]

/-- **Conditional asymptotic measurability in outer probability implies joint asymptotic
measurability for `BL₁` test functions**: `E* h(Ŷᵢ) − E_* h(Ŷᵢ) → 0` on the products
`μᵢ ⊗ ξᵢ` for every `h ∈ BL₁`; the converse of
`condAsymptoticallyMeasurableOuterProb_of_asymptoticallyMeasurable` for these test functions.
(For all bounded continuous test functions, Definition 1.3.7, it fails in general:
`not_asymptoticallyMeasurable_sinSq`; it holds together with the first line of (3.10.9):
`prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb`.) -/
theorem CondAsymptoticallyMeasurableOuterProb.tendsto_outerExp_sub_innerExp
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {ξ : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (ξ i)]
    {Y : ∀ i, Ω i → W i → D} (hY : CondAsymptoticallyMeasurableOuterProb μ ξ Y l)
    {h : D → ℝ} (hh : h ∈ BL1 D) :
    Tendsto (fun i => outerExp ((μ i).prod (ξ i)) (fun p => h (Y i p.1 p.2)) -
      innerExp ((μ i).prod (ξ i)) (fun p => h (Y i p.1 p.2))) l (𝓝 0) := by
  refine tendsto_of_ofReal_tendsto_zero (fun i => sub_nonneg.2 (innerExp_le_outerExp
    ⟨1, fun p => hh.1 _⟩)) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hY.tendsto_lintegral_min_condCoverGap hh) (fun _ => zero_le)
    fun i => ofReal_outerExp_sub_innerExp_le_lintegral_condCoverGap fun p => hh.1 _

/-- Conditional asymptotic measurability almost surely makes the mean truncated conditional gaps
tend to zero (dominated convergence; a countably generated filter). -/
theorem CondAsymptoticallyMeasurableAS.tendsto_lintegral_min_condCoverGap
    [l.IsCountablyGenerated] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (ξ i)]
    {Y : ∀ i, Ω → W i → D} (hY : CondAsymptoticallyMeasurableAS μ ξ Y l) {h : D → ℝ}
    (hh : h ∈ BL1 D) :
    Tendsto (fun i => ∫⁻ ω, min 2 (condCoverGap μ (ξ i) (fun p => h (Y i p.1 p.2)) ω) ∂μ) l
      (𝓝 0) := by
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (F := fun i ω => min 2 (condCoverGap μ (ξ i) (fun p => h (Y i p.1 p.2)) ω))
    (f := fun _ => 0) (fun _ => 2)
    (Eventually.of_forall fun i => measurable_const.min (measurable_condCoverGap _))
    (Eventually.of_forall fun i => Eventually.of_forall fun ω => min_le_left _ _)
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofNat_ne_top)
    (by
      filter_upwards [hY h hh] with ω hω
      have := ((continuous_const.min continuous_id : Continuous fun x : ℝ≥0∞ => min 2 x).tendsto
        (0 : ℝ≥0∞)).comp hω
      simpa [Function.comp_def] using this)
  simpa using this

/-- Conditional asymptotic measurability almost surely implies joint asymptotic measurability
for `BL₁` test functions (a countably generated filter). -/
theorem CondAsymptoticallyMeasurableAS.tendsto_outerExp_sub_innerExp [l.IsCountablyGenerated]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (ξ i)] {Y : ∀ i, Ω → W i → D}
    (hY : CondAsymptoticallyMeasurableAS μ ξ Y l) {h : D → ℝ} (hh : h ∈ BL1 D) :
    Tendsto (fun i => outerExp (μ.prod (ξ i)) (fun p => h (Y i p.1 p.2)) -
      innerExp (μ.prod (ξ i)) (fun p => h (Y i p.1 p.2))) l (𝓝 0) := by
  refine tendsto_of_ofReal_tendsto_zero (fun i => sub_nonneg.2 (innerExp_le_outerExp
    ⟨1, fun p => hh.1 _⟩)) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hY.tendsto_lintegral_min_condCoverGap hh) (fun _ => zero_le)
    fun i => ofReal_outerExp_sub_innerExp_le_lintegral_condCoverGap fun p => hh.1 _

/-- **The almost sure second line implies the second line in outer probability** (a countably
generated filter, e.g. sequences): by Markov's inequality for the truncated gaps and
`CondAsymptoticallyMeasurableAS.tendsto_lintegral_min_condCoverGap`. -/
theorem CondAsymptoticallyMeasurableAS.condAsymptoticallyMeasurableOuterProb
    [l.IsCountablyGenerated] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (ξ i)]
    {Y : ∀ i, Ω → W i → D} (hY : CondAsymptoticallyMeasurableAS μ ξ Y l) :
    CondAsymptoticallyMeasurableOuterProb (fun _ => μ) ξ Y l := by
  intro h hh ε hε
  set c : ℝ≥0∞ := min 2 (ENNReal.ofReal ε) with hc
  have hc0 : c ≠ 0 := (lt_min (by norm_num) (ENNReal.ofReal_pos.2 hε)).ne'
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_left _ _)
  have hb : ∀ i, μ {ω | ENNReal.ofReal ε < condCoverGap μ (ξ i) (fun p => h (Y i p.1 p.2)) ω} ≤
      (∫⁻ ω, min 2 (condCoverGap μ (ξ i) (fun p => h (Y i p.1 p.2)) ω) ∂μ) / c := fun i => by
    refine (measure_mono fun ω hω => ?_).trans (meas_ge_le_lintegral_div
      (measurable_const.min (measurable_condCoverGap _)).aemeasurable hc0 hct)
    simp only [mem_ofPred_eq] at hω ⊢
    exact min_le_min_left 2 (le_of_lt hω)
  have ht := ENNReal.Tendsto.div_const (hY.tendsto_lintegral_min_condCoverGap hh) (Or.inr hc0)
  rw [ENNReal.zero_div] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb

end ConverseLimits

/-! ### With the first line: joint weak convergence on the product -/

section Joint

/-- **`BL₁` convergence of outer expectations gives weak convergence** (no separability): if
`E* g(Xᵢ) → ∫ g dL` for every `g ∈ BL₁`, then `Xᵢ ⇝ L` (rescale a bounded Lipschitz `f` into
`BL₁` and use `E_* f = −E*(−f)` in the portmanteau criterion `weakConv_of_lipschitz`). -/
theorem weakConv_of_forall_BL1 {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {l : Filter ι}
    {L : Measure D} [IsProbabilityMeasure L]
    (h : ∀ g ∈ BL1 D, Tendsto (fun i => outerExp (μ i) fun ω => g (X i ω)) l
      (𝓝 (∫ x, g x ∂L))) : WeakConv μ X l L := by
  refine weakConv_of_lipschitz fun f ⟨K, hK⟩ _ c hc => ?_
  set C : ℝ := ‖f‖ + K + 1 with hC
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hC0 : 0 < C := by positivity
  set g : D → ℝ := fun x => -f x / C with hg
  have hgBL : g ∈ BL1 D := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [hg, abs_div, abs_neg, abs_of_pos hC0, div_le_one hC0]
      have : |f x| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
      linarith
    · rw [NNReal.coe_one, one_mul, Real.dist_eq, hg, ← sub_div, abs_div, abs_of_pos hC0,
        div_le_iff₀ hC0, neg_sub_neg, abs_sub_comm]
      have := hK.dist_le_mul x y
      rw [Real.dist_eq] at this
      have hd := dist_nonneg (x := x) (y := y)
      nlinarith [norm_nonneg f]
  have he : ∀ i, innerExp (μ i) (fun ω => f (X i ω)) =
      -(C * outerExp (μ i) fun ω => g (X i ω)) := fun i => by
    rw [← outerExp_const_mul ⟨1, fun ω => hgBL.1 _⟩ hC0]
    simp only [innerExp, hg]
    congr 2
    funext ω
    field_simp
  have hI : ∫ x, f x ∂L = -(C * ∫ x, g x ∂L) := by
    simp only [hg]
    rw [integral_div, integral_neg]
    field_simp
  have ht : Tendsto (fun i => innerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L)) := by
    simp only [he, hI]
    exact ((h g hgBL).const_mul C).neg
  exact ht.eventually (lt_mem_nhds hc)

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {μ : Measure Ω} {ν : Measure W}
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- The `BL₁` functions have integrals in `[−1, 1]` under every probability measure (no
measurability: a non-integrable map has Bochner integral `0`). -/
theorem abs_integral_le_one_of_abs_le_one {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {f : α → ℝ} (hf : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂ρ| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := ρ) (C := 1)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this

/-- **The outer expectation on the product is controlled by the first line and the conditional
gap** (one sample size): for `g ∈ BL₁`, measurable sections `w ↦ Y(ω, w)`, `ε ≥ 0` and a
measurable `A` outside which `sup_{BL₁} |E_M h(Y) − ∫ h dL| ≤ ε`,
`E* g(Y) ≤ ∫ g dL + ε + 2 μ(A) + ∫ min(2, E_M g(Y)* − E_M g(Y)_*) dμ`. -/
theorem outerExp_prod_le_integral_add [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → W → D} (hYm : ∀ ω, AEMeasurable (Y ω) ν) {L : Measure D} [IsProbabilityMeasure L]
    {g : D → ℝ} (hg : g ∈ BL1 D) {ε : ℝ} (hε : 0 ≤ ε) {A : Set Ω} (hA : MeasurableSet A)
    (hdA : ∀ ω ∉ A, condBLDist ν Y L ω ≤ ε) :
    outerExp (μ.prod ν) (fun p => g (Y p.1 p.2)) ≤ ∫ x, g x ∂L + ε + 2 * μ.real A +
      (∫⁻ ω, min 2 (condCoverGap μ ν (fun p => g (Y p.1 p.2)) ω) ∂μ).toReal := by
  obtain ⟨U, V, hUm, hVm, hVT, hTU, hU1, hV1, hI0⟩ :=
    exists_sandwich_lintegral_le_condCoverGap (ν := ν) μ (T := fun p => g (Y p.1 p.2))
      fun p => hg.1 _
  have hI := lintegral_ofReal_sub_le_min_condCoverGap hU1 hV1 hI0
  have hUi : Integrable U (μ.prod ν) := Integrable.of_bound hUm.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hU1 p)
  have hVi : Integrable V (μ.prod ν) := Integrable.of_bound hVm.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hV1 p)
  have h1 : outerExp (μ.prod ν) (fun p => g (Y p.1 p.2)) ≤ ∫ p, U p ∂(μ.prod ν) :=
    outerExp_le_integral ⟨1, fun p => hg.1 _⟩ hUm hUi hTU
  have hfin : ∫⁻ ω, min 2 (condCoverGap μ ν (fun p => g (Y p.1 p.2)) ω) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ω, (2 : ℝ≥0∞) ∂μ) ?_
      (lintegral_mono fun ω => min_le_left _ _)
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofNat_ne_top
  have hm : Measurable fun p : Ω × W => ENNReal.ofReal (U p - V p) := (hUm.sub hVm).ennreal_ofReal
  have h2 : ∫ p, (U p - V p) ∂(μ.prod ν) ≤
      (∫⁻ ω, min 2 (condCoverGap μ ν (fun p => g (Y p.1 p.2)) ω) ∂μ).toReal := by
    have hnn : 0 ≤ ∫ p, (U p - V p) ∂(μ.prod ν) :=
      integral_nonneg fun p => by show (0 : ℝ) ≤ U p - V p; linarith [hVT p, hTU p]
    rw [← ENNReal.toReal_ofReal hnn]
    refine ENNReal.toReal_mono hfin ?_
    calc ENNReal.ofReal (∫ p, (U p - V p) ∂(μ.prod ν))
        = ∫⁻ p, ENNReal.ofReal (U p - V p) ∂(μ.prod ν) :=
          ofReal_integral_eq_lintegral_ofReal (hUi.sub hVi)
            (Eventually.of_forall fun p => by
              show (0 : ℝ) ≤ U p - V p; linarith [hVT p, hTU p])
      _ = ∫⁻ ω, ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν ∂μ :=
          lintegral_prod _ hm.aemeasurable
      _ ≤ _ := lintegral_mono hI
  have hgL : |∫ x, g x ∂L| ≤ 1 := abs_integral_le_one_of_abs_le_one hg.1
  have hpt : ∀ ω, ∫ w, V (ω, w) ∂ν ≤ ∫ x, g x ∂L + ε + 2 * A.indicator 1 ω := by
    intro ω
    have hgi : Integrable (fun w => g (Y ω w)) ν := Integrable.of_bound
      (hg.2.continuous.measurable.comp_aemeasurable (hYm ω)).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hg.1 _)
    have hVs : Integrable (fun w => V (ω, w)) ν := Integrable.of_bound
      (hVm.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hV1 _)
    have hle : ∫ w, V (ω, w) ∂ν ≤ ∫ w, g (Y ω w) ∂ν := integral_mono hVs hgi fun w => hVT (ω, w)
    have hV' : |∫ w, V (ω, w) ∂ν| ≤ 1 := abs_integral_le_one_of_abs_le_one fun w => hV1 _
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      simp only [Pi.one_apply, mul_one]
      linarith [(abs_le.1 hV').2, (abs_le.1 hgL).1]
    · rw [indicator_of_notMem hω, mul_zero, add_zero]
      have hd : ∫ w, g (Y ω w) ∂ν - ∫ x, g x ∂L ≤ condBLDist ν Y L ω := by
        refine (le_abs_self _).trans ?_
        refine le_ciSup (f := fun h : BL1 D => |∫ w, (h : D → ℝ) (Y ω w) ∂ν -
          ∫ x, (h : D → ℝ) x ∂L|) ⟨2, ?_⟩ ⟨g, hg⟩
        rintro _ ⟨h', rfl⟩
        have a1 := abs_integral_le_one_of_abs_le_one (ρ := ν) fun w => h'.2.1 (Y ω w)
        have a2 := abs_integral_le_one_of_abs_le_one (ρ := L) fun x => h'.2.1 x
        exact (abs_sub _ _).trans (by linarith)
      linarith [hdA ω hω]
  have h3 : ∫ p, V p ∂(μ.prod ν) ≤ ∫ x, g x ∂L + ε + 2 * μ.real A := by
    rw [integral_prod V hVi]
    have hi : Integrable (fun ω => 2 * A.indicator (1 : Ω → ℝ) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hA).const_mul 2
    calc ∫ ω, ∫ w, V (ω, w) ∂ν ∂μ ≤ ∫ ω, (∫ x, g x ∂L + ε + 2 * A.indicator 1 ω) ∂μ :=
          integral_mono hVi.integral_prod_left ((integrable_const _).add hi) hpt
      _ = ∫ x, g x ∂L + ε + 2 * μ.real A := by
          rw [integral_add (integrable_const _) hi, integral_const, integral_const_mul,
            integral_indicator_one hA]
          simp only [probReal_univ, one_smul]
  have e : ∫ p, U p ∂(μ.prod ν) = ∫ p, (U p - V p) ∂(μ.prod ν) + ∫ p, V p ∂(μ.prod ν) := by
    rw [integral_sub hUi hVi]; ring
  linarith

/-- **With the first line, conditional asymptotic measurability gives joint weak convergence**:
if the sections `w ↦ Ŷᵢ(ω, w)` are measurable for all large `i`, the first line of (3.10.9)
holds in outer probability (`sup_{BL₁} |E_M h(Ŷᵢ) − ∫ h dL| →P* 0`) and the second line holds
in outer probability, then `Ŷᵢ ⇝ L` on the products `μ ⊗ ξᵢ`, so `Ŷᵢ` is asymptotically
measurable there for all bounded continuous test functions, and `ProdCondWeakConvOuterProb`
holds (the form of Theorems 2.9.6 and 3.7.1 (iii)). No separability or tightness of `L` is
needed. -/
theorem prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb {ι : Type*}
    {Wι : ι → Type*} [∀ i, MeasurableSpace (Wι i)] {l : Filter ι} [IsProbabilityMeasure μ]
    {ξ : ∀ i, Measure (Wι i)} [∀ i, IsProbabilityMeasure (ξ i)] {Y : ∀ i, Ω → Wι i → D}
    {L : Measure D} [IsProbabilityMeasure L]
    (hYm : ∀ᶠ i in l, ∀ ω, AEMeasurable (Y i ω) (ξ i))
    (h1 : TendstoOuterProb μ (fun i ω => condBLDist (ξ i) (Y i) L ω) l (fun _ => 0))
    (h2 : CondAsymptoticallyMeasurableOuterProb (fun _ => μ) ξ Y l) :
    ProdCondWeakConvOuterProb μ ξ Y l L := by
  have hup : ∀ g ∈ BL1 D, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l,
      outerExp (μ.prod (ξ i)) (fun p => g (Y i p.1 p.2)) ≤ ∫ x, g x ∂L + δ := by
    intro g hg δ hδ
    have hA := h1 (δ / 4) (by positivity)
    have hG := h2.tendsto_lintegral_min_condCoverGap hg
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hA) (ENNReal.ofReal (δ / 8))
      (ENNReal.ofReal_pos.2 (by positivity)), (ENNReal.tendsto_nhds_zero.1 hG)
      (ENNReal.ofReal (δ / 4)) (ENNReal.ofReal_pos.2 (by positivity)), hYm] with i hi hi' hYi
    set S : Set Ω := {ω | δ / 4 < dist (condBLDist (ξ i) (Y i) L ω) 0} with hS
    have key := outerExp_prod_le_integral_add (μ := μ) (ν := ξ i) hYi (L := L) hg
      (by positivity : (0 : ℝ) ≤ δ / 4) (measurableSet_toMeasurable μ S) (fun ω hω => by
        have hωS : ω ∉ S := fun h => hω (subset_toMeasurable μ S h)
        simp only [hS, mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero] at hωS
        exact (le_abs_self _).trans hωS)
    have hμA : μ.real (toMeasurable μ S) ≤ δ / 8 := by
      rw [measureReal_def, measure_toMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hi
    have hgap : (∫⁻ ω, min 2 (condCoverGap μ (ξ i) (fun p => g (Y i p.1 p.2)) ω) ∂μ).toReal ≤
        δ / 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) hi'
    linarith
  refine ⟨h1, asymptoticallyMeasurable_of_weakConv (L' := L) ?_⟩
  refine weakConv_of_forall_BL1 fun g hg => ?_
  have hng : (fun x => -g x) ∈ BL1 D := ⟨fun x => by rw [abs_neg]; exact hg.1 x,
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
      exact hg.2.dist_le_mul x y⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hup g hg (δ / 2) (by positivity), hup _ hng (δ / 2) (by positivity)]
    with i hi hj
  have hin := innerExp_le_outerExp (μ := μ.prod (ξ i)) (T := fun p => g (Y i p.1 p.2))
    ⟨1, fun p => hg.1 _⟩
  have hneg : innerExp (μ.prod (ξ i)) (fun p => g (Y i p.1 p.2)) =
      -outerExp (μ.prod (ξ i)) (fun p => -g (Y i p.1 p.2)) := rfl
  rw [integral_neg] at hj
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Characterization of the product-space mode of conditional weak convergence in outer
probability**: with measurable sections eventually, `ProdCondWeakConvOuterProb` (Theorems 2.9.6
and 3.7.1 (iii)) is equivalent to the first line of (3.10.9) in outer probability together with the
conditional second line in outer probability. (The forward implication needs no measurability:
`ProdCondWeakConvOuterProb.condAsymptoticallyMeasurableOuterProb`.) -/
theorem prodCondWeakConvOuterProb_iff_condAsymptoticallyMeasurableOuterProb {ι : Type*}
    {Wι : ι → Type*} [∀ i, MeasurableSpace (Wι i)] {l : Filter ι} [IsProbabilityMeasure μ]
    {ξ : ∀ i, Measure (Wι i)} [∀ i, IsProbabilityMeasure (ξ i)] {Y : ∀ i, Ω → Wι i → D}
    {L : Measure D} [IsProbabilityMeasure L]
    (hYm : ∀ᶠ i in l, ∀ ω, AEMeasurable (Y i ω) (ξ i)) :
    ProdCondWeakConvOuterProb μ ξ Y l L ↔
      TendstoOuterProb μ (fun i ω => condBLDist (ξ i) (Y i) L ω) l (fun _ => 0) ∧
        CondAsymptoticallyMeasurableOuterProb (fun _ => μ) ξ Y l :=
  ⟨fun h => ⟨h.1, h.condAsymptoticallyMeasurableOuterProb⟩,
    fun h => prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb hYm h.1 h.2⟩

/-- **The almost sure product-space mode implies the outer-probability one, jointly**: with
measurable sections and a countably generated filter (e.g. sequences), `ProdCondWeakConvOuterAS`
(Theorems 2.9.7 and 3.7.2 (iii)) implies `ProdCondWeakConvOuterProb`; in particular `Ŷᵢ` is
asymptotically measurable on the products for all bounded continuous test functions. -/
theorem ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb {ι : Type*}
    {Wι : ι → Type*} [∀ i, MeasurableSpace (Wι i)] {l : Filter ι} [l.IsCountablyGenerated]
    [IsProbabilityMeasure μ] {ξ : ∀ i, Measure (Wι i)} [∀ i, IsProbabilityMeasure (ξ i)]
    {Y : ∀ i, Ω → Wι i → D} {L : Measure D} [IsProbabilityMeasure L]
    (hYm : ∀ᶠ i in l, ∀ ω, AEMeasurable (Y i ω) (ξ i))
    (h : ProdCondWeakConvOuterAS μ ξ Y l L) :
    ProdCondWeakConvOuterProb μ ξ Y l L :=
  prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb hYm
    (TendstoAlmostUniformly.tendstoOuterProb h.1)
    (CondAsymptoticallyMeasurableAS.condAsymptoticallyMeasurableOuterProb
      ((prodCondWeakConvOuterAS_iff.1 h).2))

end Joint

/-! ### Without the first line: a counterexample -/

section Counterexample

/-- A two-point data space with the trivial σ-algebra. -/
private structure SignPt where
  /-- The underlying point. -/
  b : Bool

private instance : MeasurableSpace SignPt := ⊥

/-- `√(2π(n + 1) ± π/2)`: consecutive points where `sin(x²)` is `±1`, at distance
`O(n^{−1/2})`. -/
private noncomputable def sinPt (n : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * ((n : ℝ) + 1) + s * (Real.pi / 2))

private theorem sin_sq_sinPt (n : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Real.sin (sinPt n s ^ 2) = s := by
  have h0 : 0 ≤ 2 * Real.pi * ((n : ℝ) + 1) + s * (Real.pi / 2) := by
    rcases hs with rfl | rfl <;> nlinarith [Real.pi_pos]
  rw [sinPt, Real.sq_sqrt h0]
  have e : 2 * Real.pi * ((n : ℝ) + 1) + s * (Real.pi / 2) =
      s * (Real.pi / 2) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [e, Real.sin_add_nat_mul_two_pi]
  rcases hs with rfl | rfl
  · simp
  · rw [neg_one_mul, Real.sin_neg, Real.sin_pi_div_two]

private theorem sinPt_sub_le (n : ℕ) :
    |sinPt n 1 - sinPt n (-1)| ≤ Real.pi / Real.sqrt ((n : ℝ) + 1) := by
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h0m : 0 ≤ 2 * Real.pi * ((n : ℝ) + 1) + -1 * (Real.pi / 2) := by nlinarith
  have h0p : 0 ≤ 2 * Real.pi * ((n : ℝ) + 1) + 1 * (Real.pi / 2) := by nlinarith
  have hp2 := Real.sq_sqrt h0p
  have hm2 := Real.sq_sqrt h0m
  have hm0 : 0 ≤ sinPt n (-1) := Real.sqrt_nonneg _
  have hsn : Real.sqrt ((n : ℝ) + 1) ≤ sinPt n 1 :=
    Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
  have hs0 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hn
  have hle : sinPt n (-1) ≤ sinPt n 1 := Real.sqrt_le_sqrt (by nlinarith)
  have hprod : (sinPt n 1 - sinPt n (-1)) * (sinPt n 1 + sinPt n (-1)) = Real.pi := by
    have : (sinPt n 1 - sinPt n (-1)) * (sinPt n 1 + sinPt n (-1)) =
        sinPt n 1 ^ 2 - sinPt n (-1) ^ 2 := by ring
    rw [this, sinPt, sinPt, hp2, hm2]; ring
  rw [abs_of_nonneg (sub_nonneg.2 hle), le_div_iff₀ hs0]
  calc (sinPt n 1 - sinPt n (-1)) * Real.sqrt ((n : ℝ) + 1)
      ≤ (sinPt n 1 - sinPt n (-1)) * (sinPt n 1 + sinPt n (-1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hle)
    _ = Real.pi := hprod

/-- The bounded continuous function `x ↦ sin(x²)`. -/
private noncomputable def sinSq : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => Real.sin (x ^ 2), by fun_prop⟩ 2 fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have := Real.abs_sin_le_one (x ^ 2)
    have := Real.abs_sin_le_one (y ^ 2)
    exact (abs_sub _ _).trans (by linarith)

private theorem sinSq_apply (x : ℝ) : sinSq x = Real.sin (x ^ 2) := rfl

/-- **Conditional asymptotic measurability does not imply joint asymptotic measurability**
(Definition 1.3.7, all bounded continuous test functions) without the first line of (3.10.9).
On the data space `{ω₊, ω₋}` with the trivial σ-algebra and `μ = δ_{ω₊}`, one-point weights,
`Ŷₙ(ω₊) = √(2π(n + 1) + π/2)` and `Ŷₙ(ω₋) = √(2π(n + 1) − π/2)`: the two values are at distance
`O(n^{−1/2})`, so the conditional gaps of every `h ∈ BL₁` vanish (in outer probability and
almost surely; also the
joint gaps, `CondAsymptoticallyMeasurableOuterProb.tendsto_outerExp_sub_innerExp`), but for the
bounded continuous `f(x) = sin(x²)` the joint gap `E* f(Ŷₙ) − E_* f(Ŷₙ)` is `2` for every `n`.
The conditional laws `δ_{Ŷₙ(ω)}` escape to infinity, so the first line fails for every limit,
consistent with `prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb`. -/
theorem not_asymptoticallyMeasurable_sinSq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ Y : ℕ → Ω → Unit → ℝ,
        CondAsymptoticallyMeasurableOuterProb (fun _ => μ) (fun _ => Measure.dirac ()) Y atTop ∧
        CondAsymptoticallyMeasurableAS μ (fun _ => Measure.dirac ()) Y atTop ∧
        (∀ h ∈ BL1 ℝ, Tendsto (fun n => outerExp (μ.prod (Measure.dirac ()))
          (fun p => h (Y n p.1 p.2)) - innerExp (μ.prod (Measure.dirac ()))
            (fun p => h (Y n p.1 p.2))) atTop (𝓝 0)) ∧
        ¬ AsymptoticallyMeasurable (Ω := fun _ => Ω × Unit)
          (fun _ => μ.prod (Measure.dirac ())) (fun n p => Y n p.1 p.2) atTop := by
  set Y : ℕ → SignPt → Unit → ℝ := fun n ω _ => if ω.b then sinPt n 1 else sinPt n (-1)
    with hYdef
  have hδ : Tendsto (fun n : ℕ => Real.pi / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hdist : ∀ (n : ℕ) (ω : SignPt) (w : Unit),
      dist (Y n ω w) (sinPt n (-1)) ≤ Real.pi / Real.sqrt ((n : ℝ) + 1) := fun n ω _ => by
        rw [Real.dist_eq]
        by_cases hb : ω.b
        · have e : Y n ω () = sinPt n 1 := by simp [hYdef, hb]
          rw [e]; exact sinPt_sub_le n
        · have e : Y n ω () = sinPt n (-1) := by simp [hYdef, hb]
          rw [e, sub_self, abs_zero]; exact div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
  have hcam : CondAsymptoticallyMeasurableOuterProb (fun _ => Measure.dirac (⟨true⟩ : SignPt))
      (fun _ : ℕ => Measure.dirac ()) Y atTop :=
    condAsymptoticallyMeasurableOuterProb_of_dist_le (y := fun n => sinPt n (-1)) hδ hdist
  refine ⟨SignPt, inferInstance, Measure.dirac ⟨true⟩, inferInstance, Y, hcam,
    condAsymptoticallyMeasurableAS_of_dist_le (y := fun n => sinPt n (-1)) hδ hdist,
    fun h hh => hcam.tendsto_outerExp_sub_innerExp hh, fun hAM => ?_⟩
  -- the joint gap of `sin(x²)` is `2`
  have hgap : ∀ n : ℕ, 2 ≤ outerExp ((Measure.dirac (⟨true⟩ : SignPt)).prod (Measure.dirac ()))
      (fun p => sinSq (Y n p.1 p.2)) - innerExp ((Measure.dirac (⟨true⟩ : SignPt)).prod
        (Measure.dirac ())) (fun p => sinSq (Y n p.1 p.2)) := by
    intro n
    rw [Measure.dirac_prod_dirac]
    have hval : ∀ ω : SignPt, sinSq (Y n ω ()) = if ω.b then 1 else -1 := fun ω => by
      by_cases hb : ω.b
      · have e : Y n ω () = sinPt n 1 := by simp [hYdef, hb]
        rw [e, ite_eq_left (α := ℝ) hb, sinSq_apply]
        exact sin_sq_sinPt n (Or.inl rfl)
      · have e : Y n ω () = sinPt n (-1) := by simp [hYdef, hb]
        rw [e, ite_eq_right (α := ℝ) hb, sinSq_apply]
        exact sin_sq_sinPt n (Or.inr rfl)
    have hb : IsBoundedMap fun p : SignPt × Unit => sinSq (Y n p.1 p.2) :=
      isBoundedMap_comp sinSq _
    -- measurable maps on `SignPt × Unit` do not separate the two points
    have hconst : ∀ U : SignPt × Unit → ℝ, Measurable U → U (⟨false⟩, ()) = U (⟨true⟩, ()) := by
      intro U hU
      have hm : Measurable fun ω : SignPt => U (ω, ()) := hU.comp measurable_prodMk_right
      have hs := hm (measurableSet_singleton (U (⟨true⟩, ())))
      rcases MeasurableSpace.measurableSet_bot_iff.1 hs with h | h
      · exact absurd (show (⟨true⟩ : SignPt) ∈ (fun ω : SignPt => U (ω, ())) ⁻¹'
          {U (⟨true⟩, ())} from rfl) (by rw [h]; exact notMem_empty _)
      · have : (⟨false⟩ : SignPt) ∈ (fun ω : SignPt => U (ω, ())) ⁻¹' {U (⟨true⟩, ())} := by
          rw [h]; exact mem_univ _
        exact this
    have hout : 1 ≤ outerExp (Measure.dirac ((⟨true⟩ : SignPt), ()))
        (fun p : SignPt × Unit => sinSq (Y n p.1 p.2)) := by
      refine le_outerExp hb fun U hU _ hTU => ?_
      rw [integral_dirac' _ _ hU.stronglyMeasurable]
      have := hTU (⟨true⟩, ())
      have e := hval ⟨true⟩
      simp only [ite_true] at e
      change sinSq (Y n ⟨true⟩ ()) ≤ _ at this
      linarith
    have hout' : 1 ≤ outerExp (Measure.dirac ((⟨true⟩ : SignPt), ()))
        (fun p : SignPt × Unit => -sinSq (Y n p.1 p.2)) := by
      refine le_outerExp hb.neg fun U hU _ hTU => ?_
      rw [integral_dirac' _ _ hU.stronglyMeasurable, ← hconst U hU]
      have := hTU (⟨false⟩, ())
      have e := hval ⟨false⟩
      simp only [Bool.false_eq_true, ite_false] at e
      change -sinSq (Y n ⟨false⟩ ()) ≤ _ at this
      linarith
    simp only [innerExp]
    linarith
  have := hAM sinSq
  have hev := (this.eventually (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num))).exists
  obtain ⟨n, hn⟩ := hev
  linarith [hgap n]

end Counterexample

/-! ### Non-vacuity -/

section NonVacuity

/-- The sign `±1` of a point of `SignPt` (not measurable). -/
private def sgnPt (ω : SignPt) : ℝ := if ω.b then 1 else -1

private theorem abs_sgnPt (ω : SignPt) : |sgnPt ω| = 1 := by
  unfold sgnPt; split_ifs <;> simp

private theorem smul_sgnPt {R : ℝ} (hR : 0 < R) (ω : SignPt) :
    R • ((1 + sgnPt ω / R ^ 2) - 1) = sgnPt ω / R := by
  rw [smul_eq_mul]; field_simp; ring

private theorem dist_sgnPt_le {R : ℝ} (hR : 0 < R) (ω : SignPt) :
    dist (sgnPt ω / R) 0 ≤ 1 / R := by
  rw [Real.dist_eq, sub_zero, abs_div, abs_sgnPt, abs_of_pos hR]

private theorem dBL_dirac_le_abs (a b : ℝ) :
    dBL (Measure.dirac a) (Measure.dirac b) ≤ |a - b| := by
  refine Real.iSup_le (fun f => ?_) (abs_nonneg _)
  rw [integral_dirac, integral_dirac]
  have := f.2.2.dist_le_mul a b
  rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this

private theorem dBL_sgnPt_le {R : ℝ} (hR : 0 < R) (ω : SignPt) :
    dBL ((Measure.dirac ()).map fun _ : Unit => R • ((1 + sgnPt ω / R ^ 2) - 1))
      (Measure.dirac 0) ≤ 1 / R := by
  rw [Measure.map_const, measure_univ, one_smul]
  refine (dBL_dirac_le_abs _ _).trans ?_
  have := dist_sgnPt_le hR ω
  rw [Real.dist_eq] at this
  rwa [smul_sgnPt hR]

/-- The square map at `1` with derivative `h ↦ 2h` has remainder `h²`. -/
private theorem rem_sq_one (h : ℝ) :
    ‖(fun x : ℝ => x ^ 2) (1 + h) - (fun x : ℝ => x ^ 2) 1 -
      (1 : ℝ →L[ℝ] ℝ).smulRight (2 : ℝ) h‖ ≤ ‖h‖ ^ 2 := by
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    Real.norm_eq_abs]
  rw [show (1 + h) ^ 2 - 1 ^ 2 - h * 2 = h ^ 2 by ring, abs_of_nonneg (sq_nonneg h), sq_abs]

private theorem monotoneOn_sq : MonotoneOn (fun t : ℝ => t ^ 2) (Ici 0) :=
  fun _ hx _ _ hxy => pow_le_pow_left₀ hx hxy 2

/-- Non-vacuity of `condAsymptoticallyMeasurableAS_of_remainderRate` for a bootstrap quantity that
is not jointly measurable: data space `SignPt` (trivial σ-algebra, `μ = δ_{ω₊}`), one-point
weights, the square map at `P = 1` (derivative `h ↦ 2h`, rate function `q(t) = t²`),
`r_n = n + 1`, `a_n = 0`, `P_n = 1` and `P̂_n(ω) = 1 + s(ω)/(n + 1)²` with the non-measurable
sign `s`; then `r_n(P̂_n − P_n) = s/(n + 1)` and the second line of (3.10.9) holds by
`condAsymptoticallyMeasurableAS_of_dist_le`. -/
example : CondAsymptoticallyMeasurableAS (Measure.dirac (⟨true⟩ : SignPt))
    (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (ω : SignPt) (_ : Unit) =>
      ((n : ℝ) + 1) • ((fun x : ℝ => x ^ 2) (1 + sgnPt ω / ((n : ℝ) + 1) ^ 2) -
        (fun x : ℝ => x ^ 2) 1)) atTop := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hrate : ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * (0 + M / ((n : ℝ) + 1)) ^ 2 ≤ ε := by
    intro M _ ε hε
    have ht : Tendsto (fun n : ℕ => M ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hr
    filter_upwards [ht.eventually (ge_mem_nhds hε)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ((n : ℝ) + 1) * (0 + M / ((n : ℝ) + 1)) ^ 2 = M ^ 2 / ((n : ℝ) + 1) := by
          field_simp; ring
      _ ≤ ε := hn
  exact condAsymptoticallyMeasurableAS_of_remainderRate (φ := fun x : ℝ => x ^ 2) (Dφ := univ)
    (P := 1) ((1 : ℝ →L[ℝ] ℝ).smulRight (2 : ℝ)) (q := fun t => t ^ 2) monotoneOn_sq one_pos
    (fun h _ _ => rem_sq_one h) hr (a := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun _ => le_rfl) hrate (Ω := SignPt) (μ := Measure.dirac ⟨true⟩)
    (W := fun _ => Unit) (ξ := fun _ => Measure.dirac ()) (Pn := fun _ _ => 1)
    (Ph := fun n ω _ => 1 + sgnPt ω / ((n : ℝ) + 1) ^ 2)
    (Eventually.of_forall fun _ _ => mem_univ _) (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => measurable_const.aemeasurable)
    ⟨fun _ _ => 0, fun _ => ⟨measurable_const, fun _ => by simp⟩,
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => zero_le⟩ (L := Measure.dirac 0)
    (Eventually.of_forall fun ω => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun _ => dBL_nonneg _ _)
      fun n => dBL_sgnPt_le (by positivity) ω)
    (condAsymptoticallyMeasurableAS_of_dist_le (y := fun _ => 0)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun n ω _ => by
        rw [smul_sgnPt (by positivity)]; exact dist_sgnPt_le (by positivity) ω)

/-- Non-vacuity of `condAsymptoticallyMeasurableAS_of_frechetRate` (the book's hypotheses):
the square map at `1` with `q(t) = t²`, `r_n = (n + 1)²`, `b_n = √(n + 1)` (`b_n → ∞`,
`b_n = o(r_n)`, `r_n q(2 b_n / r_n) = 4/(n + 1) → 0`), `P_n = 1` (so (3.10.14) holds with the
majorant `0`) and the non-measurable `P̂_n(ω) = 1 + s(ω)/(n + 1)⁴`. -/
example : CondAsymptoticallyMeasurableAS (Measure.dirac (⟨true⟩ : SignPt))
    (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (ω : SignPt) (_ : Unit) =>
      (((n : ℝ) + 1) ^ 2) • ((fun x : ℝ => x ^ 2) (1 + sgnPt ω / (((n : ℝ) + 1) ^ 2) ^ 2) -
        (fun x : ℝ => x ^ 2) 1)) atTop := by
  have hr1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hr1
  have hb : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hr1
  have hbr : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => by positivity)
      fun n => ?_
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    have hs : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hqc : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 *
      (2 * Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 4 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hr1
    refine ht.congr fun n => ?_
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_pow, mul_pow, Real.sq_sqrt hn0.le]
    field_simp
    ring
  exact condAsymptoticallyMeasurableAS_of_frechetRate (φ := fun x : ℝ => x ^ 2) (Dφ := univ)
    (P := 1) ((1 : ℝ →L[ℝ] ℝ).smulRight (2 : ℝ)) (q := fun t => t ^ 2) monotoneOn_sq
    (K₀ := 1) zero_le_one one_pos (fun h _ _ => by rw [one_mul]; exact rem_sq_one h) hr hb hbr
    (c := 2) one_lt_two hqc (Ω := SignPt) (μ := Measure.dirac ⟨true⟩) (W := fun _ => Unit)
    (ξ := fun _ => Measure.dirac ()) (Pn := fun _ _ => 1)
    (Ph := fun n ω _ => 1 + sgnPt ω / (((n : ℝ) + 1) ^ 2) ^ 2)
    (Eventually.of_forall fun _ _ => mem_univ _) (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => measurable_const.aemeasurable)
    ⟨fun _ _ => 0, fun _ => ⟨measurable_const, fun _ => by simp⟩,
      Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ => zero_le⟩
    (L := Measure.dirac 0)
    (Eventually.of_forall fun ω => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun _ => dBL_nonneg _ _)
      fun n => (dBL_sgnPt_le (by positivity) ω).trans (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := n.cast_nonneg (α := ℝ); nlinarith))
    (condAsymptoticallyMeasurableAS_of_dist_le (y := fun _ => 0)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun n ω _ => by
        rw [smul_sgnPt (by positivity)]
        refine (dist_sgnPt_le (by positivity) ω).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := n.cast_nonneg (α := ℝ); nlinarith)

/-- The non-measurable data of the examples: `Ŷₙ(ω, ·) = s(ω)/(n + 1)`. -/
private theorem dist_sgnPt_div_le (n : ℕ) (ω : SignPt) :
    dist (sgnPt ω / ((n : ℝ) + 1)) 0 ≤ 1 / ((n : ℝ) + 1) :=
  dist_sgnPt_le (by positivity) ω

private theorem condAsymptoticallyMeasurableAS_sgnPt :
    CondAsymptoticallyMeasurableAS (Measure.dirac (⟨true⟩ : SignPt))
      (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (ω : SignPt) (_ : Unit) =>
        sgnPt ω / ((n : ℝ) + 1)) atTop :=
  condAsymptoticallyMeasurableAS_of_dist_le (y := fun _ => 0)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun n ω _ => dist_sgnPt_div_le n ω

/-- Non-vacuity of `CondAsymptoticallyMeasurableAS.condAsymptoticallyMeasurableOuterProb`. -/
example : CondAsymptoticallyMeasurableOuterProb (fun _ : ℕ => Measure.dirac (⟨true⟩ : SignPt))
    (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (ω : SignPt) (_ : Unit) =>
      sgnPt ω / ((n : ℝ) + 1)) atTop :=
  condAsymptoticallyMeasurableAS_sgnPt.condAsymptoticallyMeasurableOuterProb

/-- Non-vacuity of `CondAsymptoticallyMeasurableAS.tendsto_outerExp_sub_innerExp` and
`CondAsymptoticallyMeasurableOuterProb.tendsto_outerExp_sub_innerExp` (a map that is not jointly
measurable). -/
example (h : ℝ → ℝ) (hh : h ∈ BL1 ℝ) :
    Tendsto (fun n : ℕ => outerExp ((Measure.dirac (⟨true⟩ : SignPt)).prod (Measure.dirac ()))
      (fun p => h (sgnPt p.1 / ((n : ℝ) + 1))) -
      innerExp ((Measure.dirac (⟨true⟩ : SignPt)).prod (Measure.dirac ()))
        (fun p => h (sgnPt p.1 / ((n : ℝ) + 1)))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => outerExp ((Measure.dirac (⟨true⟩ : SignPt)).prod (Measure.dirac ()))
      (fun p => h (sgnPt p.1 / ((n : ℝ) + 1))) -
      innerExp ((Measure.dirac (⟨true⟩ : SignPt)).prod (Measure.dirac ()))
        (fun p => h (sgnPt p.1 / ((n : ℝ) + 1)))) atTop (𝓝 0) :=
  ⟨condAsymptoticallyMeasurableAS_sgnPt.tendsto_outerExp_sub_innerExp hh,
    condAsymptoticallyMeasurableAS_sgnPt.condAsymptoticallyMeasurableOuterProb
      |>.tendsto_outerExp_sub_innerExp hh⟩

/-- Non-vacuity of `prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb` and
`prodCondWeakConvOuterProb_iff_condAsymptoticallyMeasurableOuterProb`: the non-measurable
`Ŷₙ(ω, ·) = s(ω)/(n + 1)` converges conditionally to `δ₀` and is conditionally asymptotically
measurable, hence converges in the product-space mode (joint asymptotic measurability for all
bounded continuous test functions). -/
example : ProdCondWeakConvOuterProb (Measure.dirac (⟨true⟩ : SignPt))
    (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (ω : SignPt) (_ : Unit) =>
      sgnPt ω / ((n : ℝ) + 1)) atTop (Measure.dirac 0) := by
  have hYm : ∀ (n : ℕ) (ω : SignPt), AEMeasurable (fun _ : Unit => sgnPt ω / ((n : ℝ) + 1))
      (Measure.dirac ()) := fun _ _ => measurable_const.aemeasurable
  have hd : ∀ (n : ℕ) (ω : SignPt), condBLDist (Measure.dirac ())
      (fun (ω : SignPt) (_ : Unit) => sgnPt ω / ((n : ℝ) + 1)) (Measure.dirac 0) ω ≤
        1 / ((n : ℝ) + 1) := fun n ω => by
    rw [condBLDist_eq_dBL (hYm n ω), Measure.map_const, measure_univ, one_smul]
    refine (dBL_dirac_le_abs _ _).trans ?_
    have := dist_sgnPt_div_le n ω
    rwa [Real.dist_eq] at this
  have h1 : TendstoOuterProb (Measure.dirac (⟨true⟩ : SignPt)) (fun (n : ℕ) ω =>
      condBLDist (Measure.dirac ()) (fun (ω : SignPt) (_ : Unit) => sgnPt ω / ((n : ℝ) + 1))
        (Measure.dirac 0) ω) atTop (fun _ => 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with n hn
    have : {ω : SignPt | ε < dist (condBLDist (Measure.dirac ())
        (fun (ω : SignPt) (_ : Unit) => sgnPt ω / ((n : ℝ) + 1)) (Measure.dirac 0) ω) 0} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => by
        simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
        have h0 : 0 ≤ condBLDist (Measure.dirac ())
            (fun (ω : SignPt) (_ : Unit) => sgnPt ω / ((n : ℝ) + 1)) (Measure.dirac 0) ω := by
          rw [condBLDist_eq_dBL (hYm n ω)]; exact dBL_nonneg _ _
        rw [abs_of_nonneg h0] at hω
        linarith [hd n ω]
    rw [this, measure_empty]
  exact (prodCondWeakConvOuterProb_iff_condAsymptoticallyMeasurableOuterProb
    (Eventually.of_forall hYm)).2
    ⟨h1, condAsymptoticallyMeasurableAS_sgnPt.condAsymptoticallyMeasurableOuterProb⟩

/-- Non-vacuity of `ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb`: the data of the previous
example, whose first line holds uniformly (`d_BL ≤ 1/(n + 1)` at every data point). -/
example : ProdCondWeakConvOuterProb (Measure.dirac (⟨true⟩ : SignPt))
    (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (ω : SignPt) (_ : Unit) =>
      sgnPt ω / ((n : ℝ) + 1)) atTop (Measure.dirac 0) := by
  have hYm : ∀ (n : ℕ) (ω : SignPt), AEMeasurable (fun _ : Unit => sgnPt ω / ((n : ℝ) + 1))
      (Measure.dirac ()) := fun _ _ => measurable_const.aemeasurable
  have hd : ∀ (n : ℕ) (ω : SignPt), condBLDist (Measure.dirac ())
      (fun (ω : SignPt) (_ : Unit) => sgnPt ω / ((n : ℝ) + 1)) (Measure.dirac 0) ω ≤
        1 / ((n : ℝ) + 1) := fun n ω => by
    rw [condBLDist_eq_dBL (hYm n ω), Measure.map_const, measure_univ, one_smul]
    refine (dBL_dirac_le_abs _ _).trans ?_
    have := dist_sgnPt_div_le n ω
    rwa [Real.dist_eq] at this
  have hAU : TendstoAlmostUniformly (Measure.dirac (⟨true⟩ : SignPt)) (fun (n : ℕ) ω =>
      condBLDist (Measure.dirac ()) (fun (ω : SignPt) (_ : Unit) => sgnPt ω / ((n : ℝ) + 1))
        (Measure.dirac 0) ω) atTop (fun _ => 0) := fun ε hε => by
    refine ⟨univ, MeasurableSet.univ, by simp, ?_⟩
    refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds he)] with n hn ω _
    have h0 : 0 ≤ condBLDist (Measure.dirac ())
        (fun (ω : SignPt) (_ : Unit) => sgnPt ω / ((n : ℝ) + 1)) (Measure.dirac 0) ω := by
      rw [condBLDist_eq_dBL (hYm n ω)]; exact dBL_nonneg _ _
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg h0]
    exact (hd n ω).trans_lt hn
  exact ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb (Eventually.of_forall hYm)
    (prodCondWeakConvOuterAS_iff.2 ⟨hAU, condAsymptoticallyMeasurableAS_sgnPt⟩)

end NonVacuity

end EmpiricalProcess
