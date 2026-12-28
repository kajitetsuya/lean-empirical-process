/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.BronsteinDistance
import EmpiricalProcess.Donsker.ConvexSetsExample

/-!
# Closed convex sets in the plane through Bronštein's bound (Example 2.10.29)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Example 2.10.29 (p. 294): partition `ℝ²` into squares `𝒳ⱼ` of a fixed size; the class of closed
convex subsets of `ℝ²` is `P`-Donsker for every probability measure `P` with a density `p` such
that `∑ⱼ ‖p‖_{𝒳ⱼ}^{1/2} < ∞`; in particular this is the case if
`[(1 + |x|)(1 + |y|)]^{2+δ} p(x, y)` is bounded for some `δ > 0`. The book gives no proof; the
route is Theorem 2.10.27 with the bracketing entropy of convex sets (Corollary 2.7.13, from
Bronštein's Lemma 2.7.12).

## Main results

* `lpBracketingNumber_comp_le`, `lpBracketingNumber_indicator_le_restrict`: brackets pull back
  along measurable maps and restrict to measurable sets, with the same sizes.
* `log_l2BracketingNumber_convexInter_le_bronstein`: for `X` inside a square of side `s` and
  `P(X ∩ ·) ≤ κ λ`, `κ s² ≤ r²`, the class `{1_{C ∩ X} : C closed convex}` has
  `log N_[](η, ·, L₂(P)) ≤ 90 · bronsteinConst 1 · r/η` for `0 < η ≤ r` (Corollary 2.7.13: the
  book's order `ε^{−(d−1)r/2}` with `d = 2` and `L₂`, i.e. `η^{−1}`), from
  `lpBracketingNumber_convexBodies_le_sharp`.
* `l2BracketingIntegral_convexInter_le_bronstein`: `J̃_[](r, ·, L₂(P)) ≤ K r`.
* `isDonskerL2_closedConvex_of_partition`: **Example 2.10.29** for every measurable partition of
  `ℝ²` into cells contained in squares of a common side (the book: squares of fixed size), with
  `P(𝒳ₖ ∩ A) ≤ Mₖ λ(A)` and `∑ₖ Mₖ^{1/2} < ∞`.
* `isDonskerL2_closedConvex_of_decay`: **Example 2.10.29, the sufficient condition**
  `[(1 + |x|)(1 + |y|)]^{2+δ} p(x, y) ≤ B`.
* `isDonskerL2_closedConvex_productTail`: an instance with unbounded support, the law with density
  proportional to `((1 + |x|)(1 + |y|))^{−3}`.

The square case with the library's lattice bound (exponent `5/3`) is
`isDonskerL2_closedConvex` (`EmpiricalProcess.Donsker.ConvexSetsExample`), whose definitions
(`squareCell`, `closedConvexClass`) are used here.

## Deviations from the book

* The density condition is used in the measure form `P(𝒳ₖ ∩ A) ≤ Mₖ λ(A)` (for `P = p · λ`,
  `Mₖ = sup_{𝒳ₖ} p` is the book's `‖p‖_{𝒳ₖ}`), and the partition may be any measurable
  partition into cells of bounded size.
* The constants are the library's (`bronsteinConst` is explicit and far from optimal).

## Book findings

None: the sufficient condition holds as stated (`isDonskerL2_closedConvex_of_decay`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-! ### Transfer of brackets -/

section Transfer

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **Brackets pull back along a measurable map.** For measurable `e : 𝒳 → 𝒴`,
`N_[](η, {g ∘ e : g ∈ 𝓖}, L_p(Q)) ≤ N_[](η, 𝓖, L_p(e_* Q))`: the brackets `[l, u]` of `𝓖` in
`L_p(e_* Q)` give the brackets `[l ∘ e, u ∘ e]` of the same size. -/
theorem lpBracketingNumber_comp_le {Q : Measure 𝒳} {e : 𝒳 → 𝒴} (he : Measurable e)
    (p η : ℝ≥0∞) (𝓖 : Set (𝒴 → ℝ)) :
    lpBracketingNumber Q p η ((fun g => g ∘ e) '' 𝓖) ≤ lpBracketingNumber (Q.map e) p η 𝓖 := by
  refine le_iInf₂ fun n ⟨b, hb⟩ => iInf₂_le_of_le n
    ⟨fun i => ((b i).1 ∘ e, (b i).2 ∘ e), fun i => ?_, ?_⟩ le_rfl
  · obtain ⟨⟨hl, hu, hlp, hup⟩, hle, hsz⟩ := hb.1 i
    rw [eLpNorm_map_measure hl.aestronglyMeasurable he.aemeasurable] at hlp
    rw [eLpNorm_map_measure hu.aestronglyMeasurable he.aemeasurable] at hup
    refine ⟨⟨hl.comp he, hu.comp he, hlp, hup⟩, fun x => hle (e x), ?_⟩
    have h := eLpNorm_map_measure (p := p) (μ := Q) (hu.sub hl).aestronglyMeasurable
      he.aemeasurable
    simp only [lpBracketSize] at hsz ⊢
    rw [h] at hsz
    exact hsz
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨i, h1, h2⟩ := hb.2 g hg
    exact ⟨i, fun x => h1 (e x), fun x => h2 (e x)⟩

/-- **Brackets restrict to a measurable set.** For measurable `X ⊆ 𝒳`,
`N_[](η, {1_X g : g ∈ 𝓖}, L_p(Q)) ≤ N_[](η, 𝓖, L_p(Q|_X))`: the brackets `[l, u]` of `𝓖` in
`L_p(Q|_X)` give the brackets `[1_X l, 1_X u]` of the same size. -/
theorem lpBracketingNumber_indicator_le_restrict {Q : Measure 𝒳} {X : Set 𝒳}
    (hX : MeasurableSet X) (p η : ℝ≥0∞) (𝓖 : Set (𝒳 → ℝ)) :
    lpBracketingNumber Q p η ((fun g => X.indicator g) '' 𝓖) ≤
      lpBracketingNumber (Q.restrict X) p η 𝓖 := by
  refine le_iInf₂ fun n ⟨b, hb⟩ => iInf₂_le_of_le n
    ⟨fun i => (X.indicator (b i).1, X.indicator (b i).2), fun i => ?_, ?_⟩ le_rfl
  · obtain ⟨⟨hl, hu, hlp, hup⟩, hle, hsz⟩ := hb.1 i
    refine ⟨⟨hl.indicator hX, hu.indicator hX,
      by rw [eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]; exact hlp,
      by rw [eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]; exact hup⟩,
      fun x => Set.indicator_le_indicator (hle x), ?_⟩
    simp only [lpBracketSize] at hsz ⊢
    rw [← Set.indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
    exact hsz
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨i, h1, h2⟩ := hb.2 g hg
    exact ⟨i, fun x => Set.indicator_le_indicator (h1 x),
      fun x => Set.indicator_le_indicator (h2 x)⟩

end Transfer

/-! ### The Euclidean chart of a square -/

section Chart

/-- The linear identification of `ℝ × ℝ` with the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def prodToEuclidean : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

theorem prodToEuclidean_apply_zero (w : ℝ × ℝ) : prodToEuclidean w 0 = w.1 := by
  simp [prodToEuclidean]

theorem prodToEuclidean_apply_one (w : ℝ × ℝ) : prodToEuclidean w 1 = w.2 := by
  simp [prodToEuclidean]

/-- The chart `z ↦ z − c`, read in the Euclidean plane, preserves Lebesgue measure. -/
theorem measurePreserving_prodToEuclidean_translate (c : ℝ × ℝ) :
    MeasurePreserving (fun z => prodToEuclidean (-c + z)) volume volume := by
  have h : (fun w : ℝ × ℝ => prodToEuclidean w) =
      fun w => WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm w) := by
    funext w; ext i
    fin_cases i <;> simp [prodToEuclidean, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]
  have h1 : MeasurePreserving (fun w : ℝ × ℝ => prodToEuclidean w) volume volume := by
    rw [h]
    exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  exact h1.comp (measurePreserving_add_left volume (-c))

/-- The square `[a, a + s] × [b, b + s]`, centered at `c = (a + s/2, b + s/2)`, lies in the
Euclidean ball of radius `s`. -/
theorem norm_prodToEuclidean_translate_le {a b s : ℝ} (hs : 0 ≤ s) {z : ℝ × ℝ}
    (hz : z ∈ Icc a (a + s) ×ˢ Icc b (b + s)) :
    ‖prodToEuclidean (-(a + s / 2, b + s / 2) + z)‖ ≤ s := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, prodToEuclidean_apply_zero,
    prodToEuclidean_apply_one]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  refine Real.sqrt_le_iff.2 ⟨hs, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Real.norm_eq_abs, sq_abs]
  nlinarith

end Chart

/-! ### Bronštein brackets for convex subsets of a square -/

section Brackets

/-- The constant `1 + 2 (90 · bronsteinConst 1)^{1/2}` of
`l2BracketingIntegral_convexInter_le_bronstein`. -/
noncomputable def convexPlaneBracketConst : ℝ := 1 + 2 * √(90 * bronsteinConst 1)

/-- **Bracketing entropy of convex sets in a square, Bronštein's order** (§2.7.4: Corollary 2.7.13,
p. 243, for `d = 2` and `L₂`, as used in Example 2.10.29, p. 294). Let
`X ⊆ [a, a + s] × [b, b + s]` be measurable and `P` a finite measure with
`P(X ∩ A) ≤ κ λ(A)` for measurable `A` (for instance `P` with a density bounded by `κ` on `X`),
and let `κ s² ≤ r²`. Then for `0 < η ≤ r` the class `{1_{C ∩ X} : C ⊆ ℝ² closed and convex}`
has a finite bracketing number with
`log N_[](η, ·, L₂(P)) ≤ 90 · bronsteinConst 1 · (r/η)`: the book's order `ε^{−(d−1)r/2}` with
`d = 2` and `L₂`, i.e. `η^{−1}`.

Proof: on `X`, `1_{C ∩ X} = 1_X (1_K ∘ φ)` for the compact convex set `K = φ(C ∩ [a, a + s] ×
[b, b + s])` of the Euclidean ball of radius `s`, `φ` the measure-preserving chart centered at the
middle of the square; brackets of `{1_K}` in `L₂(φ_*(P|_X))`, whose measure is at most `κ λ`,
are Corollary 2.7.13 with Bronštein's Lemma 2.7.12 (`lpBracketingNumber_convexBodies_le_sharp`),
and they pull back to brackets of the same size (`lpBracketingNumber_comp_le`,
`lpBracketingNumber_indicator_le_restrict`). -/
theorem log_l2BracketingNumber_convexInter_le_bronstein {P : Measure (ℝ × ℝ)}
    [IsFiniteMeasure P] {X : Set (ℝ × ℝ)} (hX : MeasurableSet X) {a b s : ℝ} (hs : 0 < s)
    (hXsq : X ⊆ Icc a (a + s) ×ˢ Icc b (b + s)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hP : ∀ A, MeasurableSet A → P (X ∩ A) ≤ ENNReal.ofReal κ * volume A) {r : ℝ}
    (hr : κ * s ^ 2 ≤ r ^ 2) {η : ℝ} (hη : 0 < η) (hηr : η ≤ r) :
    l2BracketingNumber P (ENNReal.ofReal η) ((fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) ''
        {C | IsClosed C ∧ Convex ℝ C}) ≠ ⊤ ∧
      Real.log (l2BracketingNumber P (ENNReal.ofReal η)
        ((fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) ''
          {C | IsClosed C ∧ Convex ℝ C})).toNat ≤ 90 * bronsteinConst 1 * (r / η) := by
  set 𝒞 := (fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) '' {C | IsClosed C ∧ Convex ℝ C}
  have hr0 : 0 < r := hη.trans_le hηr
  set c : ℝ × ℝ := (a + s / 2, b + s / 2) with hc
  set φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z => prodToEuclidean (-c + z) with hφdef
  have hφ : MeasurePreserving φ volume volume := measurePreserving_prodToEuclidean_translate c
  have hφinj : Function.Injective φ :=
    prodToEuclidean.injective.comp (add_right_injective (-c))
  have hφc : Continuous φ := prodToEuclidean.continuous.comp (continuous_const.add continuous_id)
  set Sq := Icc a (a + s) ×ˢ Icc b (b + s) with hSq
  set Q := (P.restrict X).map φ with hQdef
  have hQ : ∀ A, MeasurableSet A → Q A ≤ ENNReal.ofReal κ * volume A := by
    intro A hA
    rw [hQdef, Measure.map_apply hφ.measurable hA,
      Measure.restrict_apply (hA.preimage hφ.measurable),
      inter_comm, ← hφ.measure_preimage hA.nullMeasurableSet]
    exact hP _ (hA.preimage hφ.measurable)
  set 𝒦 := (fun K => K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ''
    {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ Metric.closedBall 0 s}
  have hsub : 𝒞 ⊆ (fun g => X.indicator g) '' ((fun g => g ∘ φ) '' 𝒦) := by
    rintro _ ⟨C, ⟨hCc, hCv⟩, rfl⟩
    have hK : IsCompact (C ∩ Sq) := (isCompact_Icc.prod isCompact_Icc).inter_left hCc
    have hKv : Convex ℝ (C ∩ Sq) := hCv.inter ((convex_Icc _ _).prod (convex_Icc _ _))
    have himg : φ '' (C ∩ Sq) = prodToEuclidean '' ((fun z => -c + z) '' (C ∩ Sq)) := by
      rw [image_image]
    refine ⟨(φ '' (C ∩ Sq)).indicator 1 ∘ φ, ⟨_, ⟨φ '' (C ∩ Sq), ⟨hK.image hφc, ?_, ?_⟩, rfl⟩,
      rfl⟩, ?_⟩
    · rw [himg]
      exact (hKv.translate (-c)).linear_image prodToEuclidean.toLinearMap
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      exact mem_closedBall_zero_iff.2 (norm_prodToEuclidean_translate_le hs.le hz)
    · funext z
      simp only
      by_cases hz : z ∈ X
      · have hzS : z ∈ Sq := hXsq hz
        have hiff : φ z ∈ φ '' (C ∩ Sq) ↔ z ∈ C ∩ X := by
          rw [hφinj.mem_set_image]
          exact ⟨fun h => ⟨h.1, hz⟩, fun h => ⟨h.1, hzS⟩⟩
        rw [indicator_of_mem hz, Function.comp_apply]
        by_cases hzC : z ∈ C
        · rw [indicator_of_mem (hiff.2 ⟨hzC, hz⟩), indicator_of_mem (show z ∈ C ∩ X from ⟨hzC, hz⟩)]
          rfl
        · rw [indicator_of_notMem (fun h => hzC (hiff.1 h).1),
            indicator_of_notMem (show z ∉ C ∩ X from fun h => hzC h.1)]
      · simp only [indicator_of_notMem hz]
        exact (indicator_of_notMem (show z ∉ C ∩ X from fun h => hz h.2) _).symm
  have hN : l2BracketingNumber P (ENNReal.ofReal η) 𝒞 ≤
      lpBracketingNumber Q 2 (ENNReal.ofReal η) 𝒦 :=
    calc l2BracketingNumber P (ENNReal.ofReal η) 𝒞
        ≤ lpBracketingNumber P 2 (ENNReal.ofReal η)
            ((fun g => X.indicator g) '' ((fun g => g ∘ φ) '' 𝒦)) :=
          by rw [l2BracketingNumber_eq_lpBracketingNumber]; exact bracketingNumber_mono_set hsub
      _ ≤ lpBracketingNumber (P.restrict X) 2 (ENNReal.ofReal η) ((fun g => g ∘ φ) '' 𝒦) :=
          lpBracketingNumber_indicator_le_restrict hX 2 _ _
      _ ≤ lpBracketingNumber Q 2 (ENNReal.ofReal η) 𝒦 :=
          lpBracketingNumber_comp_le hφ.measurable 2 _ _
  -- Corollary 2.7.13 with Bronštein's bound, at `ε = s η² / (4000 r²)`
  set ε : ℝ := s * η ^ 2 / (4000 * r ^ 2) with hεdef
  have hε : 0 < ε := by positivity
  have hεs : ε ≤ s := by
    rw [hεdef, div_le_iff₀ (by positivity)]
    have : η ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hη.le hηr 2
    nlinarith
  have hsqrt2 : √2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hcond : (ENNReal.ofReal κ * (ENNReal.ofReal (2 * (2 : ℕ) * 5 ^ (2 : ℕ) *
      (6 * √(2 : ℕ) * s) ^ ((2 : ℕ) - 1) * ε) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))) ^
        (1 / (2 : ℝ≥0∞).toReal) < ENNReal.ofReal η := by
    have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        ENNReal.ofReal Real.pi := by simp
    have hpi0 := Real.pi_pos
    rw [hvol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    refine (ENNReal.ofReal_lt_ofReal_iff hη).2 ((Real.sqrt_lt' hη).2 ?_)
    have h2 : √2 * Real.pi < 4.5 := by nlinarith [Real.sqrt_nonneg 2]
    have heq : κ * (2 * ((2 : ℕ) : ℝ) * 5 ^ (2 : ℕ) * (6 * √((2 : ℕ) : ℝ) * s) ^ ((2 : ℕ) - 1) *
        ε * Real.pi) = κ * s ^ 2 * η ^ 2 * (600 * (√2 * Real.pi)) / (4000 * r ^ 2) := by
      rw [hεdef]; push_cast; field_simp; ring
    rw [heq, div_lt_iff₀ (by positivity)]
    have hrη : 0 < r ^ 2 * η ^ 2 := by positivity
    have h3 : κ * s ^ 2 * η ^ 2 * (600 * (√2 * Real.pi)) ≤
        r ^ 2 * η ^ 2 * (600 * (√2 * Real.pi)) := by
      have : 0 ≤ η ^ 2 * (600 * (√2 * Real.pi)) := by positivity
      nlinarith
    nlinarith
  obtain ⟨hfin, hlog⟩ := lpBracketingNumber_convexBodies_le_sharp (d := 2) le_rfl hε hεs hQ
    two_ne_zero ENNReal.ofNat_ne_top hcond
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hlog
  refine ⟨ne_top_of_le_ne_top hfin hN, ?_⟩
  have hsq : √(2 * s / ε) ≤ 90 * (r / η) := by
    rw [show 2 * s / ε = 8000 * (r / η) ^ 2 by rw [hεdef]; field_simp; ring]
    calc √(8000 * (r / η) ^ 2) ≤ √((90 * (r / η)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (r / η)])
      _ = 90 * (r / η) := Real.sqrt_sq (by positivity)
  have hnat := ENat.toNat_le_toNat hN hfin
  have hlogle : Real.log (l2BracketingNumber P (ENNReal.ofReal η) 𝒞).toNat ≤
      Real.log (lpBracketingNumber Q 2 (ENNReal.ofReal η) 𝒦).toNat := by
    rcases Nat.eq_zero_or_pos (l2BracketingNumber P (ENNReal.ofReal η) 𝒞).toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)
  calc Real.log (l2BracketingNumber P (ENNReal.ofReal η) 𝒞).toNat
      ≤ bronsteinConst 1 * √(2 * s / ε) := hlogle.trans hlog
    _ ≤ bronsteinConst 1 * (90 * (r / η)) := by
        gcongr
        exact bronsteinConst_nonneg 1
    _ = 90 * bronsteinConst 1 * (r / η) := by ring

/-- **The bracketing integral of convex sets in a square, through Bronštein's bound.** In the
setting of `log_l2BracketingNumber_convexInter_le_bronstein`, for every `r > 0` with
`κ s² ≤ r²`, `J̃_[](r, {1_{C ∩ X} : C closed convex}, L₂(P)) ≤ K r` with
`K = convexPlaneBracketConst = 1 + 2 (90 · bronsteinConst 1)^{1/2}`. -/
theorem l2BracketingIntegral_convexInter_le_bronstein {P : Measure (ℝ × ℝ)} [IsFiniteMeasure P]
    {X : Set (ℝ × ℝ)} (hX : MeasurableSet X) {a b s : ℝ} (hs : 0 < s)
    (hXsq : X ⊆ Icc a (a + s) ×ˢ Icc b (b + s)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hP : ∀ A, MeasurableSet A → P (X ∩ A) ≤ ENNReal.ofReal κ * volume A) {r : ℝ}
    (hr0 : 0 < r) (hr : κ * s ^ 2 ≤ r ^ 2) :
    l2BracketingIntegral P r ((fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) ''
        {C | IsClosed C ∧ Convex ℝ C}) ≤ ENNReal.ofReal (convexPlaneBracketConst * r) := by
  set 𝒞 := (fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) '' {C | IsClosed C ∧ Convex ℝ C}
  set B : ℝ := 90 * bronsteinConst 1 with hBdef
  have hB : 0 ≤ B := by have := bronsteinConst_nonneg 1; positivity
  have hpt : ∀ η ∈ Ioc (0 : ℝ) r,
      entropyIntegrand (bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal η) 𝒞)
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal (√(B * r)) * ENNReal.ofReal (η ^ (-(1 / 2 : ℝ))) := by
    rintro η ⟨hη, hηr⟩
    obtain ⟨hne, hlog⟩ := log_l2BracketingNumber_convexInter_le_bronstein hX hs hXsq hκ hP hr hη hηr
    have hne' : bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal η) 𝒞 ≠ ⊤ :=
      hne
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num)
      (by positivity)]
    simp only [entropyIntegrand, hne', ite_false]
    refine ENNReal.ofReal_le_ofReal ?_
    set w := √(B * r) * η ^ (-(1 / 2 : ℝ)) with hw
    have hw0 : 0 ≤ w := by positivity
    have hw2 : w ^ 2 = B * (r / η) := by
      rw [hw, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hη.le]
      norm_num
      rw [Real.rpow_neg_one]; ring
    have hT : 1 + Real.log ((bracketingNumber (L2Admissible P) (l2BracketSize P)
        (ENNReal.ofReal η) 𝒞).toNat : ℝ) ≤ (1 + w) ^ 2 := by
      have : Real.log ((bracketingNumber (L2Admissible P) (l2BracketSize P)
          (ENNReal.ofReal η) 𝒞).toNat : ℝ) ≤ B * (r / η) := hlog
      nlinarith
    calc Real.sqrt (1 + Real.log ((bracketingNumber (L2Admissible P) (l2BracketSize P)
          (ENNReal.ofReal η) 𝒞).toNat : ℝ))
        ≤ Real.sqrt ((1 + w) ^ 2) := Real.sqrt_le_sqrt hT
      _ = 1 + w := Real.sqrt_sq (by positivity)
  have hmeas : Measurable fun η : ℝ => ENNReal.ofReal (η ^ (-(1 / 2 : ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  unfold l2BracketingIntegral bracketingIntegral
  calc ∫⁻ η in Ioc 0 r, entropyIntegrand
        (bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal η) 𝒞)
      ≤ ∫⁻ η in Ioc 0 r, (ENNReal.ofReal 1 +
          ENNReal.ofReal (√(B * r)) * ENNReal.ofReal (η ^ (-(1 / 2 : ℝ)))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal 1 * ENNReal.ofReal r +
          ENNReal.ofReal (√(B * r)) * ENNReal.ofReal (2 * √r) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ hmeas, lintegral_Ioc_rpow_neg_half hr0.le]
    _ = ENNReal.ofReal (convexPlaneBracketConst * r) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [convexPlaneBracketConst, ← hBdef, Real.sqrt_mul hB]
        have : √r * √r = r := Real.mul_self_sqrt hr0.le
        linear_combination 2 * √B * this

end Brackets

/-! ### Example 2.10.29 for partitions into cells of bounded size -/

/-- **Example 2.10.29** (p. 294), for any partition into cells of bounded size, through
Bronštein's entropy bound. Let `ℝ² = ⋃ₖ 𝒳ₖ` be a measurable partition whose cells lie in squares
`[aₖ, aₖ + s] × [bₖ, bₖ + s]` of a common side `s > 0`, and `P` a probability measure on `ℝ²`
with `P(𝒳ₖ ∩ A) ≤ Mₖ λ(A)` for all measurable `A`, where `Mₖ ≥ 0` and `∑ₖ Mₖ^{1/2} < ∞`. Then
the closed convex subsets of `ℝ²` form a `P`-Donsker class.

The book's partition into squares of fixed size is the case `𝒳ₖ = squareCell s k`; for `P` with
density `p`, `Mₖ = sup_{𝒳ₖ} p` is the book's `‖p‖_{𝒳ₖ}`.

Proof: Theorem 2.10.27 with the last maximal inequality of Theorem 2.14.16
(`isDonskerL2_of_partition_uniformBracketing`), envelope `1`, radii `rₖ = s Mₖ^{1/2} + 2^{−k}`
(`P(𝒳ₖ)^{1/2} ≤ s Mₖ^{1/2}`), and the bracketing integral bound
`J̃_[](rₖ, {1_{C ∩ 𝒳ₖ}}, L₂(P)) ≤ K rₖ` from Corollary 2.7.13 and Bronštein's Lemma 2.7.12
(`l2BracketingIntegral_convexInter_le_bronstein`). -/
theorem isDonskerL2_closedConvex_of_partition (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    {X : ℕ → Set (ℝ × ℝ)} (hXm : ∀ k, MeasurableSet (X k))
    (hdisj : Pairwise (Function.onFun Disjoint X)) (hcov : ⋃ k, X k = univ) {a b : ℕ → ℝ}
    {s : ℝ} (hs : 0 < s) (hXsq : ∀ k, X k ⊆ Icc (a k) (a k + s) ×ˢ Icc (b k) (b k + s))
    {M : ℕ → ℝ} (hM0 : ∀ k, 0 ≤ M k)
    (hP : ∀ k A, MeasurableSet A → P (X k ∩ A) ≤ ENNReal.ofReal (M k) * volume A)
    (hsum : Summable fun k => √(M k)) :
    IsDonskerL2 P closedConvexClass := by
  set r : ℕ → ℝ := fun k => s * √(M k) + (1 / 2 : ℝ) ^ k with hr
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hrs : ∀ k, s * √(M k) ≤ r k := fun k => by
    simp only [hr]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hrsum : Summable r :=
    (hsum.mul_left s).add (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine isDonskerL2_of_partition_uniformBracketing hXm hdisj hcov ?_ (F := fun _ => 1)
    measurable_const ?_ hr0 (fun k => ?_) (C := convexPlaneBracketConst) (fun k => ?_) hrsum
  · rintro _ ⟨C, ⟨hCc, -⟩, rfl⟩
    exact measurable_const.indicator hCc.measurableSet
  · rintro _ ⟨C, -, rfl⟩ z
    by_cases hz : z ∈ C <;> simp [hz]
  · -- the envelope on a cell
    rw [eLpNorm_indicator_const (hXm k).nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top,
      eNorm_one, one_mul]
    have hvol : volume (X k) ≤ ENNReal.ofReal (s ^ 2) := by
      refine (measure_mono (hXsq k)).trans_eq ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    have hPk : P (X k) ≤ ENNReal.ofReal (M k * s ^ 2) := by
      have := hP k (X k) (hXm k)
      rw [inter_self] at this
      refine this.trans ?_
      rw [ENNReal.ofReal_mul (hM0 k)]
      gcongr
    calc P (X k) ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ ENNReal.ofReal (M k * s ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) :=
          ENNReal.rpow_le_rpow hPk (by norm_num)
      _ = ENNReal.ofReal (s * √(M k)) := by
          rw [ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg (hM0 k) (sq_nonneg s)) (by norm_num),
            ← Real.sqrt_eq_rpow, Real.sqrt_mul (hM0 k), Real.sqrt_sq hs.le, mul_comm]
      _ ≤ ENNReal.ofReal (r k) := ENNReal.ofReal_le_ofReal (hrs k)
  · -- the bracketing integral on a cell
    have himg : (fun f => (X k).indicator f) '' closedConvexClass =
        (fun C => (C ∩ X k).indicator (1 : ℝ × ℝ → ℝ)) '' {C | IsClosed C ∧ Convex ℝ C} := by
      ext f
      simp only [closedConvexClass, mem_image, exists_exists_and_eq_and,
        Set.indicator_indicator, inter_comm]
    rw [himg]
    refine l2BracketingIntegral_convexInter_le_bronstein (hXm k) hs (hXsq k) (hM0 k) (hP k)
      (hr0 k) ?_
    have h1 : (s * √(M k)) ^ 2 = M k * s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hM0 k)]; ring
    have h2 : 0 ≤ s * √(M k) := by positivity
    nlinarith [hrs k]

/-! ### The sufficient condition of Example 2.10.29 -/

/-- `1 + |⌊x⌋| ≤ 2 (1 + |x|)`. -/
theorem one_add_abs_floor_le (x : ℝ) : 1 + |(⌊x⌋ : ℝ)| ≤ 2 * (1 + |x|) := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rcases le_or_gt 0 ⌊x⌋ with h | h
  · have h' : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast h
    rw [abs_of_nonneg h', abs_of_nonneg (h'.trans h1)]; linarith
  · have h'' : ⌊x⌋ ≤ -1 := by omega
    have h' : (⌊x⌋ : ℝ) ≤ -1 := by exact_mod_cast h''
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

/-- `∑_{n ∈ ℤ} (1 + |n|)^{−q} < ∞` for `q > 1`. -/
theorem summable_one_div_one_add_abs_int_rpow {q : ℝ} (hq : 1 < q) :
    Summable fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ q := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_one_div_int_add_rpow (1 / 2) q).2 hq)
  have hne : (n : ℝ) + 1 / 2 ≠ 0 := by
    intro h
    have h2 : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have h3 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  have h0 : 0 < |(n : ℝ) + 1 / 2| := abs_pos.2 hne
  refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos h0 q)
    (Real.rpow_le_rpow h0.le ?_ (by linarith))
  calc |(n : ℝ) + 1 / 2| ≤ |(n : ℝ)| + |1 / 2| := abs_add_le _ _
    _ ≤ 1 + |(n : ℝ)| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith

/-- **Example 2.10.29, the sufficient condition** (p. 294): if `P = p · λ` is a probability
measure on `ℝ²` and `[(1 + |x|)(1 + |y|)]^{2+δ} p(x, y) ≤ B` for all `(x, y)`, for some `δ > 0`,
then the closed convex subsets of `ℝ²` form a `P`-Donsker class.

Proof (the book states the claim without proof): on the unit square `𝒳ₖ = [i, i + 1) ×
[j, j + 1)`, `1 + |x| ≥ (1 + |i|)/2` and `1 + |y| ≥ (1 + |j|)/2`, so
`p ≤ Mₖ = B (4/((1 + |i|)(1 + |j|)))^{2+δ}` there and
`∑ₖ Mₖ^{1/2} ≲ (∑_{i ∈ ℤ} (1 + |i|)^{−(1 + δ/2)})² < ∞`; then
`isDonskerL2_closedConvex_of_partition` applies. -/
theorem isDonskerL2_closedConvex_of_decay {p : ℝ × ℝ → ℝ≥0∞}
    [IsProbabilityMeasure (volume.withDensity p)] {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hp : ∀ z : ℝ × ℝ, ENNReal.ofReal (((1 + |z.1|) * (1 + |z.2|)) ^ (2 + δ)) * p z ≤
      ENNReal.ofReal B) :
    IsDonskerL2 (volume.withDensity p) closedConvexClass := by
  set u : ℕ → ℝ := fun k =>
    (1 + |((squareIndex k).1 : ℝ)|) * (1 + |((squareIndex k).2 : ℝ)|) with hudef
  have hu : ∀ k, 0 < u k := fun k => by positivity
  set M : ℕ → ℝ := fun k => B * (4 / u k) ^ (2 + δ) with hMdef
  have hM0 : ∀ k, 0 ≤ M k := fun k => by have := hu k; positivity
  have hpM : ∀ k, ∀ z ∈ squareCell 1 k, p z ≤ ENNReal.ofReal (M k) := by
    intro k z hz
    have hk := (mem_squareCell_iff one_pos).1 hz
    simp only [div_one, Prod.ext_iff] at hk
    have h1 := one_add_abs_floor_le z.1
    have h2 := one_add_abs_floor_le z.2
    rw [hk.1] at h1
    rw [hk.2] at h2
    have hwk : u k / 4 ≤ (1 + |z.1|) * (1 + |z.2|) := by
      have : u k ≤ (2 * (1 + |z.1|)) * (2 * (1 + |z.2|)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hpow : (u k / 4) ^ (2 + δ) ≤ ((1 + |z.1|) * (1 + |z.2|)) ^ (2 + δ) :=
      Real.rpow_le_rpow (by have := hu k; positivity) hwk (by linarith)
    have hprod : (u k / 4) ^ (2 + δ) * M k = B := by
      have huk := hu k
      rw [hMdef, mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity),
        show u k / 4 * (4 / u k) = 1 by field_simp, Real.one_rpow, mul_one]
    have hpos : ENNReal.ofReal ((u k / 4) ^ (2 + δ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by have := hu k; positivity)).ne'
    rw [← ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (by have := hu k; positivity), hprod]
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _).trans (hp z)
  have hP : ∀ k A, MeasurableSet A →
      volume.withDensity p (squareCell 1 k ∩ A) ≤ ENNReal.ofReal (M k) * volume A := by
    intro k A hA
    have hm := (measurableSet_squareCell 1 k).inter hA
    rw [withDensity_apply _ hm]
    calc ∫⁻ z in squareCell 1 k ∩ A, p z
        ≤ ∫⁻ _ in squareCell 1 k ∩ A, ENNReal.ofReal (M k) :=
          setLIntegral_mono measurable_const fun z hz => hpM k z hz.1
      _ = ENNReal.ofReal (M k) * volume (squareCell 1 k ∩ A) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ENNReal.ofReal (M k) * volume A := by gcongr; exact inter_subset_right
  set q : ℝ := 1 + δ / 2 with hq
  set g : ℤ → ℝ := fun n => 1 / (1 + |(n : ℝ)|) ^ q with hgdef
  have hg : Summable g := summable_one_div_one_add_abs_int_rpow (by linarith)
  have hgg : Summable fun x : ℤ × ℤ => g x.1 * g x.2 :=
    hg.mul_of_nonneg hg (fun n => by positivity) (fun n => by positivity)
  have hsum : Summable fun k => √(M k) := by
    refine (((Equiv.summable_iff squareIndex).2 hgg).mul_left (√B * 4 ^ q)).congr fun k => ?_
    have huk := hu k
    simp only [Function.comp_apply, hMdef, hgdef]
    rw [Real.sqrt_mul hB, Real.sqrt_eq_rpow ((4 / u k) ^ (2 + δ)),
      ← Real.rpow_mul (by positivity), show (2 + δ) * (1 / 2) = q by rw [hq]; ring,
      Real.div_rpow (by norm_num) huk.le, hudef, Real.mul_rpow (by positivity) (by positivity)]
    field_simp
  exact isDonskerL2_closedConvex_of_partition _ (measurableSet_squareCell 1)
    (pairwise_disjoint_squareCell one_pos) (iUnion_squareCell one_pos) one_pos
    (fun k => squareCell_subset_Icc k) hM0 hP hsum

/-! ### An instance with unbounded support -/

/-- The product weight `((1 + |x|)(1 + |y|))^{−3}` on `ℝ²` (not normalized). -/
noncomputable def productTailWeight (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 + |z.1|) * (1 + |z.2|)) ^ (-3 : ℝ))

theorem measurable_productTailWeight : Measurable productTailWeight := by
  unfold productTailWeight
  fun_prop

theorem lintegral_productTailWeight_lt_top : ∫⁻ z, productTailWeight z < ∞ := by
  have hint := integrable_one_add_norm (μ := (volume : Measure (ℝ × ℝ))) (r := 3)
    (by simp; norm_num)
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hint.lintegral_lt_top
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num))
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_nonneg z.1
  have h2 := abs_nonneg z.2
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem lintegral_productTailWeight_ne_zero : ∫⁻ z, productTailWeight z ≠ 0 := by
  rw [Ne, lintegral_eq_zero_iff measurable_productTailWeight, Filter.EventuallyEq, ae_iff]
  have : {z : ℝ × ℝ | ¬ productTailWeight z = (0 : ℝ × ℝ → ℝ≥0∞) z} = univ := by
    refine eq_univ_of_forall fun z => ?_
    simp only [mem_ofPred_eq, Pi.zero_apply, productTailWeight, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [this]
  simp

/-- The probability density proportional to `((1 + |x|)(1 + |y|))^{−3}`. -/
noncomputable def productTailDensity (z : ℝ × ℝ) : ℝ≥0∞ :=
  (∫⁻ w, productTailWeight w)⁻¹ * productTailWeight z

instance : IsProbabilityMeasure (volume.withDensity productTailDensity) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [productTailDensity]
  rw [lintegral_const_mul _ measurable_productTailWeight,
    ENNReal.inv_mul_cancel lintegral_productTailWeight_ne_zero
      lintegral_productTailWeight_lt_top.ne]

/-- **Example 2.10.29, an instance with unbounded support**: the closed convex subsets of `ℝ²`
form a Donsker class under the law with density proportional to `((1 + |x|)(1 + |y|))^{−3}`,
by the sufficient condition `isDonskerL2_closedConvex_of_decay` with `δ = 1`. -/
theorem isDonskerL2_closedConvex_productTail :
    IsDonskerL2 (volume.withDensity productTailDensity) closedConvexClass := by
  set c : ℝ≥0∞ := (∫⁻ w, productTailWeight w)⁻¹ with hc
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 lintegral_productTailWeight_ne_zero
  refine isDonskerL2_closedConvex_of_decay (δ := 1) (B := c.toReal) one_pos ENNReal.toReal_nonneg
    fun z => ?_
  have hw : 0 < (1 + |z.1|) * (1 + |z.2|) := by positivity
  rw [productTailDensity, ← hc, productTailWeight, mul_left_comm,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hw]
  norm_num
  rw [ENNReal.ofReal_toReal hct]

end EmpiricalProcess
