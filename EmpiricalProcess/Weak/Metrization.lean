/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.WeakConvergence
import EmpiricalProcess.Bootstrap.BL

/-!
# Uniformity and metrization

van der Vaart and Wellner (2023), §1.12, pp. 70–75. The bounded Lipschitz class `BL1`, the
distance `dBL` and the separable-space metrization `tendsto_iff_tendsto_dBL` are in
`EmpiricalProcess.Bootstrap.BL`.

## Main declarations

* `WeakConv.tendstoUniformlyOn_of_equicontinuousAt`: **Theorem 1.12.1** (p. 70). Let `Xα` be a
  net of arbitrary maps and `F ⊂ C_b(D)` bounded and equicontinuous at each point of `D0`.
  Suppose `L` gives full mass to every open set containing `S ∩ D0`, with `S` separable. Then
  `E* f(Xα) → ∫ f dL` uniformly in `f ∈ F`.
  `WeakConv.tendstoUniformlyOn_of_equicontinuousAt_of_null` is the form with `L(Sᶜ) = 0` and
  `L(D0ᶜ) = 0`. `WeakConv.tendstoUniformlyOn_of_lipschitz` is the case of a uniformly bounded,
  uniformly Lipschitz class, for example `BL₁`.
* `supBL1`, `WeakConv.tendsto_supBL1`, `weakConv_of_tendsto_supBL1`,
  `weakConv_iff_tendsto_supBL1`: the **bounded Lipschitz criterion** for maps (pp. 71–72).
  For a separable Borel limit, `Xα ⇝ L` iff `sup_{f ∈ BL₁} |E* f(Xα) − ∫ f dL| → 0`, on an
  arbitrary (possibly nonseparable) metric space such as `ℓ^∞(T)`, along an arbitrary filter.
  The direction `⇐` holds for every Borel probability limit.
* `addendumFamily`, `weakConv_tfae_addendumFamily`: **Theorem 1.12.2 with Addendum 1.12.3**
  (p. 71). `exists_countable_subset_BL1_tfae` is Theorem 1.12.2 as stated in the book.
* `tendsto_iff_tendsto_dBL_of_isSeparable`: **Theorem 1.12.4, metrization part** (p. 72), for
  measures with a separable limit on an arbitrary metric space and along any filter.
* `dBL_eq_zero_iff`: `d_BL` separates Borel probability measures, so it is a metric (p. 72).
* `dBL_dirac`: **Problem 1.12.5** (p. 75), `d_BL(δ_x, δ_y) = d(x, y) ∧ 2`.
* `separableSpace_of_dBL_approx`, `completeSpace_of_dBL_complete`: the "only if" halves of the
  separability and completeness statements of **Theorem 1.12.4** (pp. 72–73).

## Conventions and deviations (the library's own)

* A separable limit is a Borel probability measure `L` with `L(Sᶜ) = 0` for a separable `S`.
  In Theorem 1.12.1, "`X` is separable and takes its values in `D0`" is replaced by the weaker
  condition that `L(Vᶜ) = 0` for every open `V ⊇ S ∩ D0`, which is what the proof uses. The
  condition `L(D0ᶜ) = 0` (outer measure) is strictly stronger when `D0` is not Borel. In
  Theorem 1.12.2, the book's `P(X ∈ D0) = 1` is weakened to `L((cl D0)ᶜ) = 0`. The book
  phrases these conditions through a Borel measurable `X`.
* **Proof of Theorem 1.12.1.** The book reduces to uniformly equicontinuous `F` by changing the
  metric, passes to the completion of `D`, and uses asymptotic tightness, Arzelà–Ascoli and
  Tietze. The proof here is different and avoids completions and compactness. Equicontinuity
  and separability give finitely many balls of `L`-mass at least `1 − η`, with oscillation of
  every `f ∈ F` below `ε` on each ball. A partition of unity `g_p` subordinate to these balls
  gives `|f − ∑_p f(s_p) g_p| ≤ ε + M χ` uniformly in `f ∈ F`, where `∫ χ dL ≤ η`
  (`exists_approx_of_equicontinuousAt`). Uniformity then reduces to convergence for the
  finitely many `g_p` and `χ` (`WeakConv.tendstoUniformlyOn_of_approx`). This uses three
  facts: subadditivity of `E*`, positive homogeneity of `E*`, and `E_* g_p(Xα) → ∫ g_p dL`
  (from `Xα ⇝ L` applied to `−g_p`), which handles the negative coefficients `f(s_p) < 0`.
* **Addendum 1.12.3.** The class is indexed by `q ∈ ℚ` and a list of pairs `(n_j, p_j)`
  with `p_j ∈ ℚ`, `p_j > 0` (the book's `ℚ₊` read as strictly positive), `|q| ≤ 1` and
  `|q| p_j ≤ 1`, where `s` is a sequence. Only
  `L(closure(range s)ᶜ) = 0` is used, not `s_n ∈ D0`. The book proves (ii) ⇒ (i) with
  `liminf P*(Xα ∈ G) ≥ liminf E* f_m(Xα)`. The portmanteau theorem needs `P_*` and `E_*`; the
  argument gives these because the class is closed under `f ↦ −f`.
* Theorem 1.12.4 is stated through `d_BL` rather than through the weak topology on the set of
  separable measures. The two are equivalent by the metrization part.

## Not formalized

* The weak-star remarks on p. 74.
* Problem 1.12.1 (i) ⇒ (ii) for sets is in `Weak.BoundedLipschitzTotallyBounded`, with the
  full equivalence on separable complete spaces. Problem 1.12.1 (ii) ⇔ (iii) and
  Problem 1.12.2 (separable complete spaces) are in `Weak.TightCompact`, Problem 1.12.3
  (complete `D`) in `Weak.ProhorovConverse` and Problem 1.12.4 in `Weak.LipschitzFunctions`.
* The footnote on p. 72: the equivalent bounded Lipschitz metric built from the sum norm
  `‖f‖_∞ + ‖f‖_L`.

The "if" directions of Theorem 1.12.4 (separability and completeness), the norm (1.12.5) on
signed measures and Lemma 1.12.6 are in `Weak.BoundedLipschitzMore` and
`Weak.BoundedLipschitzComplete` (with Problem 1.12.1 (i) ⇒ (ii) for Cauchy sequences).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Outer and inner expectations of finite sums and multiples -/

section OuterSum

variable {Ω : Type*} {κ : Type*}

theorem isBoundedMap_sum (s : Finset κ) {T : κ → Ω → ℝ} (hT : ∀ k, IsBoundedMap (T k)) :
    IsBoundedMap fun ω => ∑ k ∈ s, T k ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun ω => by simp⟩
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (hT a).add ih

theorem isBoundedMap_const_mul {T : Ω → ℝ} (hT : IsBoundedMap T) (c : ℝ) :
    IsBoundedMap fun ω => c * T ω := by
  obtain ⟨C, hC⟩ := hT
  exact ⟨|c| * C, fun ω => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg c)⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Subadditivity of the outer expectation over a finite sum. -/
theorem outerExp_sum_le (s : Finset κ) {T : κ → Ω → ℝ} (hT : ∀ k, IsBoundedMap (T k)) :
    outerExp μ (fun ω => ∑ k ∈ s, T k ω) ≤ ∑ k ∈ s, outerExp μ (T k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (outerExp_const 0).le
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (outerExp_add_le (hT a) (isBoundedMap_sum s hT)).trans (add_le_add le_rfl ih)

/-- Superadditivity of the inner expectation over a finite sum. -/
theorem sum_innerExp_le (s : Finset κ) {T : κ → Ω → ℝ} (hT : ∀ k, IsBoundedMap (T k)) :
    ∑ k ∈ s, innerExp μ (T k) ≤ innerExp μ (fun ω => ∑ k ∈ s, T k ω) := by
  have := outerExp_sum_le (μ := μ) s (T := fun k ω => -T k ω) (fun k => (hT k).neg)
  simp only [innerExp, Finset.sum_neg_distrib] at this ⊢
  linarith

/-- `E*(c T) ≤ c a + |c| (|E* T − a| + |E_* T − a|)` for every real `c` and `a`: for `c ≥ 0`
the outer expectation is positively homogeneous, and for `c < 0` it is `c E_* T`. -/
theorem outerExp_const_mul_le {T : Ω → ℝ} (hT : IsBoundedMap T) (c a : ℝ) :
    outerExp μ (fun ω => c * T ω) ≤
      c * a + |c| * (|outerExp μ T - a| + |innerExp μ T - a|) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have h1 : outerExp μ (fun ω => c * T ω) = c * innerExp μ T := by
      have := outerExp_const_mul (μ := μ) hT.neg (neg_pos.2 hc)
      simp only [neg_mul_neg] at this
      rw [this, innerExp]; ring
    rw [h1, abs_of_neg hc]
    have h2 := neg_abs_le (innerExp μ T - a)
    have h3 : c * (innerExp μ T - a) ≤ -c * |innerExp μ T - a| := by nlinarith
    nlinarith [abs_nonneg (outerExp μ T - a)]
  · simp only [zero_mul, abs_zero, add_zero]; exact (outerExp_const 0).le
  · rw [outerExp_const_mul hT hc, abs_of_pos hc]
    have h3 : c * (outerExp μ T - a) ≤ c * |outerExp μ T - a| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
    nlinarith [abs_nonneg (innerExp μ T - a)]

/-- `E_*(c T) ≥ c a − |c| (|E* T − a| + |E_* T − a|)` for every real `c` and `a`. -/
theorem le_innerExp_const_mul {T : Ω → ℝ} (hT : IsBoundedMap T) (c a : ℝ) :
    c * a - |c| * (|outerExp μ T - a| + |innerExp μ T - a|) ≤
      innerExp μ (fun ω => c * T ω) := by
  have := outerExp_const_mul_le (μ := μ) hT (-c) a
  simp only [neg_mul, abs_neg] at this
  have h : innerExp μ (fun ω => c * T ω) = -outerExp μ (fun ω => -(c * T ω)) := rfl
  rw [h]
  linarith

end OuterSum

/-! ### Theorem 1.12.1 -/

section Uniformity

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Under `Xα ⇝ L`, also `E_* f(Xα) → ∫ f dL` for bounded continuous `f` (apply the definition
to `−f`). -/
theorem WeakConv.tendsto_innerExp {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {X : ∀ i, Ω i → D} {L : Measure D} (h : WeakConv μ X l L) (f : D →ᵇ ℝ) :
    Tendsto (fun i => innerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L)) := by
  have h2 := (h (-f)).neg
  simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg, neg_neg] at h2
  exact h2

/-- A continuous function bounded by `M` is integrable for a finite Borel measure. -/
theorem integrable_of_continuous_of_abs_le {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {L : Measure D} [IsFiniteMeasure L] {f : D → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Integrable f L :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

/-- **The approximation step of Theorem 1.12.1** (the library's own route, see the module
docstring): if for all `ε, η > 0` there are finitely many bounded continuous `g_p`, points
`s_p` and a bounded continuous `χ ≥ 0` with `∫ χ dL ≤ η` and
`|f − ∑_p f(s_p) g_p| ≤ ε + M χ` for every `f ∈ F`, then `Xα ⇝ L` gives
`E* f(Xα) → ∫ f dL` uniformly in `f ∈ F`. -/
theorem WeakConv.tendstoUniformlyOn_of_approx {D : Type*} [TopologicalSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) {F : Set (D → ℝ)} {M : ℝ} (hM : 0 < M)
    (hFc : ∀ f ∈ F, Continuous f) (hFb : ∀ f ∈ F, ∀ x, |f x| ≤ M)
    (happrox : ∀ ε > 0, ∀ η > 0, ∃ (P : Finset (ℕ × ℕ)) (s : ℕ × ℕ → D)
      (g : ℕ × ℕ → D →ᵇ ℝ) (χ : D →ᵇ ℝ), (∀ x, 0 ≤ χ x) ∧ ∫ x, χ x ∂L ≤ η ∧
      ∀ f ∈ F, ∀ x, |f x - ∑ p ∈ P, f (s p) * g p x| ≤ ε + M * χ x) :
    TendstoUniformlyOn (fun i f => outerExp (μ i) fun ω => f (X i ω))
      (fun f => ∫ x, f x ∂L) l F := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨P, s, g, χ, hχ0, hχL, happ⟩ := happrox (ε / 8) (by positivity) (ε / (8 * M))
    (by positivity)
  set a : ℕ × ℕ → ι → ℝ := fun p i =>
    |outerExp (μ i) (fun ω => g p (X i ω)) - ∫ x, g p x ∂L| +
      |innerExp (μ i) (fun ω => g p (X i ω)) - ∫ x, g p x ∂L| with ha
  have ha0 : ∀ p, Tendsto (a p) l (𝓝 0) := fun p => by
    have h1 := ((h (g p)).sub_const (∫ x, g p x ∂L)).abs
    have h2 := ((h.tendsto_innerExp (g p)).sub_const (∫ x, g p x ∂L)).abs
    simpa using h1.add h2
  set b : ι → ℝ := fun i => |outerExp (μ i) (fun ω => χ (X i ω)) - ∫ x, χ x ∂L| with hb
  have hb0 : Tendsto b l (𝓝 0) := by
    simpa using ((h χ).sub_const (∫ x, χ x ∂L)).abs
  have hA : Tendsto (fun i => M * ∑ p ∈ P, a p i + M * b i) l (𝓝 0) := by
    have := ((tendsto_finsetSum P fun p _ => ha0 p).const_mul M).add (hb0.const_mul M)
    simpa using this
  filter_upwards [hA.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))] with i hi
    f hf
  set c : ℕ × ℕ → ℝ := fun p => f (s p) with hcdef
  have hc : ∀ p, |c p| ≤ M := fun p => hFb f hf (s p)
  set hfun : D → ℝ := fun x => ∑ p ∈ P, c p * g p x with hhfun
  have hgb : ∀ p, IsBoundedMap fun ω => g p (X i ω) := fun p => isBoundedMap_comp (g p) (X i)
  have hhb : IsBoundedMap fun ω => hfun (X i ω) :=
    isBoundedMap_sum P fun p => isBoundedMap_const_mul (hgb p) (c p)
  have hfb : IsBoundedMap fun ω => f (X i ω) := ⟨M, fun ω => hFb f hf _⟩
  have hχb : IsBoundedMap fun ω => χ (X i ω) := isBoundedMap_comp χ (X i)
  have hfi : Integrable f L := integrable_of_continuous_of_abs_le (hFc f hf) (hFb f hf)
  have hgi : ∀ p, Integrable (fun x => g p x) L := fun p => (g p).integrable L
  have hχi : Integrable (fun x => χ x) L := χ.integrable L
  have hhi : Integrable hfun L := integrable_finsetSum P fun p _ => (hgi p).const_mul (c p)
  have hint_h : ∫ x, hfun x ∂L = ∑ p ∈ P, c p * ∫ x, g p x ∂L := by
    rw [integral_finsetSum P fun p _ => (hgi p).const_mul (c p)]
    simp only [integral_const_mul]
  have hup : ∀ x, f x ≤ hfun x + M * χ x + ε / 8 := fun x => by
    have := happ f hf x; rw [abs_le] at this; linarith [this.2]
  have hlo : ∀ x, hfun x ≤ f x + M * χ x + ε / 8 := fun x => by
    have := happ f hf x; rw [abs_le] at this; linarith [this.1]
  have key : ∀ {u : D → ℝ}, IsBoundedMap (fun ω => u (X i ω)) →
      outerExp (μ i) (fun ω => u (X i ω) + M * χ (X i ω) + ε / 8) ≤
        outerExp (μ i) (fun ω => u (X i ω)) + M * ∫ x, χ x ∂L + M * b i + ε / 8 := by
    intro u hu
    rw [outerExp_add_const (hu.add (isBoundedMap_const_mul hχb M))]
    have h1 := outerExp_add_le (μ := μ i) hu (isBoundedMap_const_mul hχb M)
    rw [outerExp_const_mul hχb hM] at h1
    have h2 : outerExp (μ i) (fun ω => χ (X i ω)) ≤ ∫ x, χ x ∂L + b i := by
      have := le_abs_self (outerExp (μ i) (fun ω => χ (X i ω)) - ∫ x, χ x ∂L)
      simp only [hb]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hM.le
    rw [mul_add] at h3
    linarith
  have hEh_up : outerExp (μ i) (fun ω => hfun (X i ω)) ≤
      ∫ x, hfun x ∂L + M * ∑ p ∈ P, a p i := by
    refine (outerExp_sum_le P fun p => isBoundedMap_const_mul (hgb p) (c p)).trans ?_
    rw [hint_h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    refine (outerExp_const_mul_le (hgb p) (c p) (∫ x, g p x ∂L)).trans ?_
    have : 0 ≤ a p i := by simp only [ha]; positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc p) this)
  have hEh_lo : ∫ x, hfun x ∂L - M * ∑ p ∈ P, a p i ≤
      outerExp (μ i) (fun ω => hfun (X i ω)) := by
    refine le_trans ?_ ((sum_innerExp_le P fun p => isBoundedMap_const_mul (hgb p) (c p)).trans
      (innerExp_le_outerExp hhb))
    rw [hint_h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    refine le_trans ?_ (le_innerExp_const_mul (hgb p) (c p) (∫ x, g p x ∂L))
    have : 0 ≤ a p i := by simp only [ha]; positivity
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (hc p) this)
  have hint : ∀ {u v : D → ℝ}, Integrable u L → Integrable v L →
      (∀ x, u x ≤ v x + M * χ x + ε / 8) →
      ∫ x, u x ∂L ≤ ∫ x, v x ∂L + M * ∫ x, χ x ∂L + ε / 8 := by
    intro u v hu hv huv
    have hi2 : Integrable (fun x => v x + M * χ x + ε / 8) L :=
      (hv.add (hχi.const_mul M)).add (integrable_const _)
    have := integral_mono hu hi2 huv
    have e : ∫ x, (v x + M * χ x + ε / 8) ∂L = ∫ x, v x ∂L + M * ∫ x, χ x ∂L + ε / 8 := by
      have hvχ : Integrable (fun x => v x + M * χ x) L := hv.add (hχi.const_mul M)
      rw [integral_add hvχ (integrable_const _), integral_add hv (hχi.const_mul M),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    rwa [e] at this
  have hint_up := hint hfi hhi hup
  have hint_lo := hint hhi hfi hlo
  have hMχ : M * ∫ x, χ x ∂L ≤ ε / 8 := by
    calc M * ∫ x, χ x ∂L ≤ M * (ε / (8 * M)) := mul_le_mul_of_nonneg_left hχL hM.le
      _ = ε / 8 := by field_simp
  have hE_up := outerExp_mono (μ := μ i) hfb
    ((hhb.add (isBoundedMap_const_mul hχb M)).add_const (ε / 8)) (fun ω => hup (X i ω))
  have hE_lo := outerExp_mono (μ := μ i) hhb
    ((hfb.add (isBoundedMap_const_mul hχb M)).add_const (ε / 8)) (fun ω => hlo (X i ω))
  have k1 := key hhb
  have k2 := key hfb
  have hb0' : 0 ≤ b i := abs_nonneg _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The construction behind Theorem 1.12.1 (the library's own; see the module docstring): for
`F` bounded by `M` and equicontinuous at every point of `D0`, and `L` giving full mass to every
open set containing `S ∩ D0` with `S` separable, the finite approximation of
`WeakConv.tendstoUniformlyOn_of_approx` exists. The `g_p` are a partition of unity subordinate
to finitely many balls `B(s_p, r_p)` on which every
`f ∈ F` oscillates by less than `ε`, and `χ = 1 − ∑_p g_p` vanishes on the union of the balls
`B(s_p, r_p / 2)`, which carries `L`-mass at least `1 − η`. -/
theorem exists_approx_of_equicontinuousAt {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {L : Measure D} [IsProbabilityMeasure L] {F : Set (D → ℝ)} {M : ℝ}
    (hFb : ∀ f ∈ F, ∀ x, |f x| ≤ M) {D0 : Set D}
    (hF : ∀ x ∈ D0, EquicontinuousAt (fun f : F => (f : D → ℝ)) x) {S : Set D}
    (hS : TopologicalSpace.IsSeparable S)
    (hSD0 : ∀ V : Set D, IsOpen V → S ∩ D0 ⊆ V → L Vᶜ = 0) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ (P : Finset (ℕ × ℕ)) (s : ℕ × ℕ → D) (g : ℕ × ℕ → D →ᵇ ℝ) (χ : D →ᵇ ℝ),
      (∀ x, 0 ≤ χ x) ∧ ∫ x, χ x ∂L ≤ η ∧
      ∀ f ∈ F, ∀ x, |f x - ∑ p ∈ P, f (s p) * g p x| ≤ ε + M * χ x := by
  classical
  set T := S ∩ D0 with hTdef
  have hT : TopologicalSpace.IsSeparable T := hS.mono inter_subset_left
  have hTne : T.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have h := hSD0 ∅ isOpen_empty (by rw [hne])
    rw [compl_empty, measure_univ] at h
    exact one_ne_zero h
  have : TopologicalSpace.SeparableSpace T := hT.separableSpace
  have : Nonempty T := hTne.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq T
  set c : ℕ → D := fun n => (u n : D) with hcdef
  have hdense : ∀ x ∈ T, ∀ r > 0, ∃ n, dist x (c n) < r := fun x hx r hr => by
    obtain ⟨n, hn⟩ := hu.exists_dist_lt ⟨x, hx⟩ hr
    exact ⟨n, hn⟩
  set good : ℕ × ℕ → Prop := fun p => ∀ f ∈ F, ∀ y, dist y (c p.1) < 2 / ((p.2 : ℝ) + 1) →
    |f y - f (c p.1)| < ε with hgood
  set PN : ℕ → Finset (ℕ × ℕ) := fun N => (Finset.range N ×ˢ Finset.range N).filter good
    with hPN
  set U : ℕ → Set D := fun N => ⋃ p ∈ PN N, ball (c p.1) (1 / ((p.2 : ℝ) + 1)) with hU
  have hcover : ∀ x ∈ T, ∃ N, x ∈ U N := by
    intro x hx
    obtain ⟨δ, hδ, hδF⟩ := Metric.equicontinuousAt_iff.1 (hF x hx.2) (ε / 2) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by positivity)
    obtain ⟨n, hn⟩ := hdense x hx (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    have hgk : good (n, k) := by
      intro f hf y hy
      have hyx : dist y x < δ := by
        calc dist y x ≤ dist y (c n) + dist (c n) x := dist_triangle _ _ _
          _ < 2 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_lt_add hy (by rwa [dist_comm])
          _ = 3 * (1 / ((k : ℝ) + 1)) := by ring
          _ < δ := by linarith
      have hnx : dist (c n) x < δ := by rw [dist_comm]; linarith
      have h1 : |f x - f y| < ε / 2 := by simpa [Real.dist_eq] using hδF y hyx ⟨f, hf⟩
      have h2 : |f x - f (c n)| < ε / 2 := by simpa [Real.dist_eq] using hδF (c n) hnx ⟨f, hf⟩
      linarith [abs_sub_le (f y) (f x) (f (c n)), abs_sub_comm (f x) (f y)]
    refine ⟨max n k + 1, mem_iUnion₂.2 ⟨(n, k), ?_, mem_ball.2 hn⟩⟩
    simp only [hPN, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hgk⟩
  have hUo : ∀ N, IsOpen (U N) := fun N => isOpen_biUnion fun p _ => isOpen_ball
  have hmono : Monotone U := by
    intro N N' hNN' x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    refine mem_iUnion₂.2 ⟨p, ?_, hxp⟩
    simp only [hPN, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hlim := tendsto_measure_iInter_atTop (μ := L)
    (fun N => (hUo N).measurableSet.compl.nullMeasurableSet)
    (fun N N' h => compl_subset_compl.2 (hmono h)) ⟨0, measure_ne_top _ _⟩
  have h0 : L (⋂ N, (U N)ᶜ) = 0 := by
    rw [← compl_iUnion]
    refine hSD0 _ (isOpen_iUnion hUo) fun y hyT => ?_
    obtain ⟨N, hN⟩ := hcover y hyT
    exact mem_iUnion.2 ⟨N, hN⟩
  rw [h0] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  set P := PN N with hP
  set w : ℕ × ℕ → D → ℝ := fun p x => max 0 (1 - ((p.2 : ℝ) + 1) / 2 * dist x (c p.1))
    with hw
  have hw0 : ∀ p x, 0 ≤ w p x := fun p x => le_max_left _ _
  have hw1 : ∀ p x, w p x ≤ 1 := fun p x => max_le zero_le_one (by
    have : 0 ≤ ((p.2 : ℝ) + 1) / 2 * dist x (c p.1) := by positivity
    linarith)
  have hwc : ∀ p, Continuous (w p) := fun p =>
    continuous_const.max (continuous_const.sub (continuous_const.mul
      (continuous_id.dist continuous_const)))
  set W : D → ℝ := fun x => ∑ p ∈ P, w p x with hW
  have hW0 : ∀ x, 0 ≤ W x := fun x => Finset.sum_nonneg fun p _ => hw0 p x
  have hWc : Continuous W := continuous_finsetSum P fun p _ => hwc p
  set Dn : D → ℝ := fun x => max (W x) (1 / 2) with hDndef
  have hDn : ∀ x, 1 / 2 ≤ Dn x := fun x => le_max_right _ _
  have hDpos : ∀ x, 0 < Dn x := fun x => lt_of_lt_of_le (by norm_num) (hDn x)
  have hDc : Continuous Dn := hWc.max continuous_const
  have hWD : ∀ x, W x / Dn x ≤ 1 := fun x => (div_le_one (hDpos x)).2 (le_max_left _ _)
  have hWD0 : ∀ x, 0 ≤ W x / Dn x := fun x => div_nonneg (hW0 x) (hDpos x).le
  let g : ℕ × ℕ → D →ᵇ ℝ := fun p => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => w p x / Dn x) ((hwc p).div hDc fun x => (hDpos x).ne') 2 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hw0 p x) (hDpos x).le),
        div_le_iff₀ (hDpos x)]
      nlinarith [hw1 p x, hDn x])
  let χ : D →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => 1 - W x / Dn x)
    (continuous_const.sub (hWc.div hDc fun x => (hDpos x).ne')) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hWD x, hWD0 x])
  have hg : ∀ p x, g p x = w p x / Dn x := fun p x => rfl
  have hχ : ∀ x, χ x = 1 - W x / Dn x := fun x => rfl
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => by rw [hχ]; linarith [hWD x]
  refine ⟨P, fun p => c p.1, g, χ, hχ0, ?_, ?_⟩
  · have hle : ∀ x, χ x ≤ (U N)ᶜ.indicator 1 x := by
      intro x
      by_cases hx : x ∈ U N
      · rw [indicator_of_notMem (not_not.2 hx), hχ]
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
        have hwp : 1 / 2 < w p x := by
          have hk : 0 < (p.2 : ℝ) + 1 := by positivity
          have hd := mem_ball.1 hxp
          refine lt_of_lt_of_le ?_ (le_max_right _ _)
          have h1 : ((p.2 : ℝ) + 1) / 2 * dist x (c p.1) <
              ((p.2 : ℝ) + 1) / 2 * (1 / ((p.2 : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hd (by positivity)
          have e : ((p.2 : ℝ) + 1) / 2 * (1 / ((p.2 : ℝ) + 1)) = 1 / 2 := by field_simp
          linarith
        have hWp : w p x ≤ W x := Finset.single_le_sum (fun q _ => hw0 q x) hp
        have hDW : Dn x = W x := max_eq_left (by linarith)
        rw [hDW, div_self (by linarith : W x ≠ 0)]; simp
      · rw [indicator_of_mem hx, hχ, Pi.one_apply]; linarith [hWD0 x]
    calc ∫ x, χ x ∂L ≤ ∫ x, (U N)ᶜ.indicator 1 x ∂L :=
          integral_mono (χ.integrable L)
            ((integrable_const (1 : ℝ)).indicator (hUo N).measurableSet.compl) hle
      _ = L.real (U N)ᶜ := integral_indicator_one (hUo N).measurableSet.compl
      _ ≤ η := ENNReal.toReal_le_of_le_ofReal hη.le hN.le
  · intro f hf x
    have hsumg : ∑ p ∈ P, g p x = W x / Dn x := by
      simp only [hg, hW, Finset.sum_div]
    have hdecomp : f x - ∑ p ∈ P, f (c p.1) * g p x =
        f x * χ x + ∑ p ∈ P, (f x - f (c p.1)) * g p x := by
      rw [hχ, ← hsumg, mul_sub, mul_one, Finset.mul_sum]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have hterm : ∀ p ∈ P, |(f x - f (c p.1)) * g p x| ≤ ε * g p x := by
      intro p hp
      have hg0 : 0 ≤ g p x := div_nonneg (hw0 p x) (hDpos x).le
      rw [abs_mul, abs_of_nonneg hg0]
      rcases (hw0 p x).eq_or_lt with h0 | hpos
      · rw [hg, ← h0, zero_div, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right (le_of_lt ?_) hg0
        have hk : 0 < (p.2 : ℝ) + 1 := by positivity
        have hlt : ((p.2 : ℝ) + 1) / 2 * dist x (c p.1) < 1 := by
          by_contra hcon
          rw [not_lt] at hcon
          have : w p x = 0 := max_eq_left (by linarith)
          linarith
        have hd : dist x (c p.1) < 2 / ((p.2 : ℝ) + 1) := by
          rw [lt_div_iff₀ hk]; linarith
        have hp' := hp
        simp only [hP, hPN, Finset.mem_filter] at hp'
        exact hp'.2 f hf x hd
    rw [hdecomp]
    calc |f x * χ x + ∑ p ∈ P, (f x - f (c p.1)) * g p x|
        ≤ |f x * χ x| + |∑ p ∈ P, (f x - f (c p.1)) * g p x| := abs_add_le _ _
      _ ≤ M * χ x + ∑ p ∈ P, ε * g p x := by
          refine add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
          rw [abs_mul, abs_of_nonneg (hχ0 x)]
          exact mul_le_mul_of_nonneg_right (hFb f hf x) (hχ0 x)
      _ = M * χ x + ε * (W x / Dn x) := by rw [← Finset.mul_sum, hsumg]
      _ ≤ ε + M * χ x := by nlinarith [hWD x]

/-- **Theorem 1.12.1** (uniformity, p. 70): let `F ⊂ C_b(D)` be bounded and equicontinuous at
every point of a set `D0`. Suppose `Xα ⇝ L` and that `L` gives full mass to every open set
containing `S ∩ D0`, where `S` is separable. Then `E* f(Xα) → ∫ f dL` uniformly in `f ∈ F`.
This hypothesis is the one the proof uses. It follows from the book's "the Borel measurable
limit `X` is separable and takes its values in `D0`": if `P(X ∈ S) = 1` with `S` Borel and
separable, then for open `V ⊇ S ∩ D0`, `X⁻¹(Vᶜ) ⊂ X⁻¹(Sᶜ)` is null. `D0` need not be
measurable. The proof is the library's own (see the module docstring); the book passes to the
completion of `D` and uses the Arzelà–Ascoli and Tietze theorems. -/
theorem WeakConv.tendstoUniformlyOn_of_equicontinuousAt {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) {F : Set (D → ℝ)}
    (hFc : ∀ f ∈ F, Continuous f) (hFb : ∃ M, ∀ f ∈ F, ∀ x, |f x| ≤ M) {D0 : Set D}
    (hF : ∀ x ∈ D0, EquicontinuousAt (fun f : F => (f : D → ℝ)) x) {S : Set D}
    (hS : TopologicalSpace.IsSeparable S)
    (hSD0 : ∀ V : Set D, IsOpen V → S ∩ D0 ⊆ V → L Vᶜ = 0) :
    TendstoUniformlyOn (fun i f => outerExp (μ i) fun ω => f (X i ω))
      (fun f => ∫ x, f x ∂L) l F := by
  obtain ⟨M0, hM0⟩ := hFb
  have hM : 0 < |M0| + 1 := by positivity
  have hFb' : ∀ f ∈ F, ∀ x, |f x| ≤ |M0| + 1 := fun f hf x =>
    (hM0 f hf x).trans (by linarith [le_abs_self M0])
  exact h.tendstoUniformlyOn_of_approx hM hFc hFb' fun ε hε η hη =>
    exists_approx_of_equicontinuousAt hFb' hF hS hSD0 hε hη

/-- **Theorem 1.12.1**, with the conditions on the limit written as null sets: `L(Sᶜ) = 0` for
a separable `S` and `L(D0ᶜ) = 0`, with `L` applied to the possibly non-measurable `D0ᶜ` as an
outer measure. This is stronger than the book's hypothesis when `D0` is not Borel. -/
theorem WeakConv.tendstoUniformlyOn_of_equicontinuousAt_of_null {D : Type*}
    [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D}
    {L : Measure D} [IsProbabilityMeasure L] (h : WeakConv μ X l L) {F : Set (D → ℝ)}
    (hFc : ∀ f ∈ F, Continuous f) (hFb : ∃ M, ∀ f ∈ F, ∀ x, |f x| ≤ M) {D0 : Set D}
    (hF : ∀ x ∈ D0, EquicontinuousAt (fun f : F => (f : D → ℝ)) x) {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hLS : L Sᶜ = 0) (hLD0 : L D0ᶜ = 0) :
    TendstoUniformlyOn (fun i f => outerExp (μ i) fun ω => f (X i ω))
      (fun f => ∫ x, f x ∂L) l F :=
  h.tendstoUniformlyOn_of_equicontinuousAt hFc hFb hF hS fun V _ hV => by
    refine measure_mono_null (fun y hy => ?_) (measure_union_null hLS hLD0)
    by_contra hy'
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hy'
    exact hy (hV ⟨hy'.1, hy'.2⟩)

end Uniformity

/-! ### Bounded Lipschitz functions: uniform convergence and the metrization criterion -/

section BLMaps

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [PseudoMetricSpace D]
  [MeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}

omit [MeasurableSpace D] in
/-- A family of functions with a common Lipschitz bound `|f x − f y| ≤ K d(x, y)` is
equicontinuous at every point. -/
theorem equicontinuousAt_of_lipschitz {F : Set (D → ℝ)} {K : ℝ}
    (hF : ∀ f ∈ F, ∀ x y, |f x - f y| ≤ K * dist x y) (x : D) :
    EquicontinuousAt (fun f : F => (f : D → ℝ)) x := by
  refine Metric.equicontinuousAt_iff.2 fun ε hε => ⟨ε / (|K| + 1), by positivity,
    fun y hy f => ?_⟩
  rw [Real.dist_eq]
  calc |(f : D → ℝ) x - (f : D → ℝ) y| ≤ K * dist x y := hF f f.2 x y
    _ ≤ (|K| + 1) * dist y x := by
        rw [dist_comm]; exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K])
          dist_nonneg
    _ < (|K| + 1) * (ε / (|K| + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := by field_simp

omit [MeasurableSpace D] in
theorem BL1.abs_sub_le {f : D → ℝ} (hf : f ∈ BL1 D) (x y : D) : |f x - f y| ≤ 1 * dist x y := by
  have := hf.2.dist_le_mul x y
  rwa [Real.dist_eq, NNReal.coe_one] at this

omit [MeasurableSpace D] in
theorem abs_outerExp_BL1_le_one {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {f : D → ℝ} (hf : f ∈ BL1 D) (Y : Ω' → D) :
    |outerExp ν (fun ω => f (Y ω))| ≤ 1 := by
  have hb : IsBoundedMap fun ω => f (Y ω) := ⟨1, fun ω => hf.1 _⟩
  rw [abs_le]
  exact ⟨const_le_outerExp hb fun ω => neg_le_of_abs_le (hf.1 _),
    outerExp_le_of_le_const hb fun ω => (le_abs_self _).trans (hf.1 _)⟩

/-- The quantity `sup_{f ∈ BL₁} |E* f(Xα) − ∫ f dL|` of §1.12 (p. 72). -/
noncomputable def supBL1 (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → D) (L : Measure D) (i : ι) :
    ℝ :=
  ⨆ f : BL1 D, |outerExp (μ i) (fun ω => (f : D → ℝ) (X i ω)) - ∫ x, (f : D → ℝ) x ∂L|

theorem bddAbove_supBL1 [IsProbabilityMeasure L] (i : ι) :
    BddAbove (range fun f : BL1 D =>
      |outerExp (μ i) (fun ω => (f : D → ℝ) (X i ω)) - ∫ x, (f : D → ℝ) x ∂L|) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨f, rfl⟩
  have h1 := abs_outerExp_BL1_le_one (ν := μ i) f.2 (X i)
  have h2 := abs_integral_BL1_le_one (μ := L) f.2
  calc _ ≤ |outerExp (μ i) (fun ω => (f : D → ℝ) (X i ω))| + |∫ x, (f : D → ℝ) x ∂L| :=
        abs_sub _ _
    _ ≤ 2 := by linarith

theorem abs_outerExp_sub_le_supBL1 [IsProbabilityMeasure L] {f : D → ℝ} (hf : f ∈ BL1 D)
    (i : ι) : |outerExp (μ i) (fun ω => f (X i ω)) - ∫ x, f x ∂L| ≤ supBL1 μ X L i :=
  le_ciSup (f := fun f : BL1 D =>
    |outerExp (μ i) (fun ω => (f : D → ℝ) (X i ω)) - ∫ x, (f : D → ℝ) x ∂L|)
    (bddAbove_supBL1 i) ⟨f, hf⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem supBL1_nonneg (i : ι) : 0 ≤ supBL1 μ X L i :=
  Real.iSup_nonneg fun _ => abs_nonneg _

variable [OpensMeasurableSpace D]

/-- **Theorem 1.12.1 for bounded Lipschitz functions**: if `Xα ⇝ L` with `L` separable, then
`E* f(Xα) → ∫ f dL` uniformly over every family `F` of functions with `|f| ≤ M` and
`|f(x) − f(y)| ≤ K d(x, y)`; in particular over `BL₁` (p. 71–72). -/
theorem WeakConv.tendstoUniformlyOn_of_lipschitz [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) {S : Set D} (hS : TopologicalSpace.IsSeparable S) (hLS : L Sᶜ = 0)
    {F : Set (D → ℝ)} {M K : ℝ} (hFb : ∀ f ∈ F, ∀ x, |f x| ≤ M)
    (hFK : ∀ f ∈ F, ∀ x y, |f x - f y| ≤ K * dist x y) :
    TendstoUniformlyOn (fun i f => outerExp (μ i) fun ω => f (X i ω))
      (fun f => ∫ x, f x ∂L) l F := by
  refine h.tendstoUniformlyOn_of_equicontinuousAt (D0 := univ) (fun f hf => ?_) ⟨M, hFb⟩
    (fun x _ => equicontinuousAt_of_lipschitz hFK x) hS fun V _ hV =>
      measure_mono_null (compl_subset_compl.2 fun y hy => hV ⟨hy, mem_univ y⟩) hLS
  refine continuous_iff_continuousAt.2 fun x => Metric.continuousAt_iff.2 fun ε hε => ?_
  have := Metric.equicontinuousAt_iff.1 (equicontinuousAt_of_lipschitz hFK x) ε hε
  obtain ⟨δ, hδ, hδF⟩ := this
  exact ⟨δ, hδ, fun y hy => by rw [dist_comm]; exact hδF y hy ⟨f, hf⟩⟩

/-- **Weak convergence to a separable limit implies `BL₁`-convergence** (pp. 71–72):
`Xα ⇝ L`, `L` separable, gives `sup_{f ∈ BL₁} |E* f(Xα) − ∫ f dL| → 0`. -/
theorem WeakConv.tendsto_supBL1 [IsProbabilityMeasure L] (h : WeakConv μ X l L) {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hLS : L Sᶜ = 0) :
    Tendsto (supBL1 μ X L) l (𝓝 0) := by
  have hU := Metric.tendstoUniformlyOn_iff.1 (h.tendstoUniformlyOn_of_lipschitz hS hLS
    (F := BL1 D) (M := 1) (K := 1) (fun f hf => hf.1) (fun f hf => BL1.abs_sub_le hf))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hU (ε / 2) (by positivity)] with i hi
  have hle : supBL1 μ X L i ≤ ε / 2 := Real.iSup_le (fun f => by
    have := hi f f.2
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supBL1_nonneg i)]
  linarith

omit [OpensMeasurableSpace D] in
/-- If `sup_{f ∈ BL₁} |E* f(Xα) − ∫ f dL| → 0`, then `E* f(Xα) → ∫ f dL` for every bounded
Lipschitz `f` (rescale `f` into `BL₁`). No separability is needed. -/
theorem tendsto_outerExp_of_tendsto_supBL1 [IsProbabilityMeasure L]
    (h : Tendsto (supBL1 μ X L) l (𝓝 0)) {f : D → ℝ} {B K : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hK : ∀ x y, |f x - f y| ≤ K * dist x y) :
    Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L)) := by
  set C : ℝ := |B| + |K| + 1 with hC
  have hC0 : 0 < C := by positivity
  set g : D → ℝ := fun x => f x / C with hg
  have hgBL : g ∈ BL1 D := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [hg, abs_div, abs_of_pos hC0, div_le_one hC0]
      linarith [hB x, le_abs_self B, abs_nonneg K]
    · rw [NNReal.coe_one, one_mul, Real.dist_eq, hg, ← sub_div, abs_div, abs_of_pos hC0,
        div_le_iff₀ hC0]
      calc |f x - f y| ≤ K * dist x y := hK x y
        _ ≤ dist x y * C := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self K, abs_nonneg B])
            dist_nonneg
  have hfg : ∀ x, f x = C * g x := fun x => by rw [hg]; field_simp
  have hgb : ∀ i, IsBoundedMap fun ω => g (X i ω) := fun i => ⟨1, fun ω => hgBL.1 _⟩
  have hE : ∀ i, outerExp (μ i) (fun ω => f (X i ω)) = C * outerExp (μ i) (fun ω => g (X i ω)) :=
    fun i => by
      rw [← outerExp_const_mul (hgb i) hC0]
      simp only [← hfg]
  have hI : ∫ x, f x ∂L = C * ∫ x, g x ∂L := by
    rw [← integral_const_mul]; simp only [← hfg]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by simpa using h.const_mul C)
  rw [hE, hI, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hC0]
  exact mul_le_mul_of_nonneg_left (abs_outerExp_sub_le_supBL1 hgBL i) hC0.le

/-- **`BL₁`-convergence implies weak convergence** (p. 72), for an arbitrary (not necessarily
separable) Borel probability limit `L`: if `sup_{f ∈ BL₁} |E* f(Xα) − ∫ f dL| → 0`, then
`Xα ⇝ L` (by the portmanteau theorem, Theorem 1.3.4 (vii) ⇒ (i)). -/
theorem weakConv_of_tendsto_supBL1 [IsProbabilityMeasure L]
    (h : Tendsto (supBL1 μ X L) l (𝓝 0)) : WeakConv μ X l L := by
  refine weakConv_of_lipschitz fun f ⟨K, hK⟩ _ c hc => ?_
  have hK' : ∀ x y, |f x - f y| ≤ K * dist x y := fun x y => by
    have := hK.dist_le_mul x y; rwa [Real.dist_eq] at this
  have hb : ∀ x, |f x| ≤ ‖f‖ := fun x => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
  have hneg := tendsto_outerExp_of_tendsto_supBL1 h (f := fun x => -f x) (B := ‖f‖) (K := K)
    (fun x => by rw [abs_neg]; exact hb x)
    (fun x y => by rw [← abs_neg]; convert hK' x y using 2; ring)
  have hin : Tendsto (fun i => innerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L)) := by
    have := hneg.neg
    rw [integral_neg, neg_neg] at this
    exact this
  exact hin.eventually (lt_mem_nhds hc)

/-- **The bounded Lipschitz criterion for weak convergence of maps** (pp. 71–72): for a separable
Borel probability measure `L` (concentrated on a separable set `S`),
`Xα ⇝ L ⟺ sup_{f ∈ BL₁} |E* f(Xα) − ∫ f dL| → 0`. The implication `⇐` holds for every Borel
probability limit (`weakConv_of_tendsto_supBL1`). -/
theorem weakConv_iff_tendsto_supBL1 [IsProbabilityMeasure L] {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hLS : L Sᶜ = 0) :
    WeakConv μ X l L ↔ Tendsto (supBL1 μ X L) l (𝓝 0) :=
  ⟨fun h => h.tendsto_supBL1 hS hLS, weakConv_of_tendsto_supBL1⟩

end BLMaps

/-! ### Theorem 1.12.2 and Addendum 1.12.3: a countable determining class -/

section ListMax

variable {α β : Type*} [LinearOrder β]

theorem foldr_max_ge (l : List β) (z : β) : z ≤ l.foldr max z := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih => exact le_max_of_le_right ih

theorem le_foldr_max {l : List β} {a : β} (z : β) (h : a ∈ l) : a ≤ l.foldr max z := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

theorem foldr_max_le {l : List β} {z B : β} (hz : z ≤ B) (h : ∀ a ∈ l, a ≤ B) :
    l.foldr max z ≤ B := by
  induction l with
  | nil => exact hz
  | cons b t ih =>
    exact max_le (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem abs_foldr_max_map_sub_le (ps : List α) (u v b : α → ℝ)
    (h : ∀ a ∈ ps, |u a - v a| ≤ b a) :
    |(ps.map u).foldr max 0 - (ps.map v).foldr max 0| ≤ (ps.map b).foldr max 0 := by
  induction ps with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max (h a List.mem_cons_self)
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem continuous_foldr_max_map {E : Type*} [TopologicalSpace E] (ps : List α)
    (u : α → E → ℝ) (hu : ∀ a, Continuous (u a)) :
    Continuous fun x => (ps.map fun a => u a x).foldr max 0 := by
  induction ps with
  | nil => exact continuous_const
  | cons a t ih => simpa only [List.map_cons, List.foldr_cons] using (hu a).max ih

end ListMax

section Addendum

variable {D : Type*} [PseudoMetricSpace D]

/-- The bump `x ↦ (1 − p d(x, s_n))⁺` of Addendum 1.12.3, for `np = (n, p)`. -/
noncomputable def bump (s : ℕ → D) (np : ℕ × ℚ) (x : D) : ℝ :=
  max 0 (1 - (np.2 : ℝ) * dist x (s np.1))

/-- `x ↦ max_j (1 − p_j d(x, s_{n_j}))⁺` over a list of pairs `(n_j, p_j)` (`0` for the empty
list). -/
noncomputable def bumpMax (s : ℕ → D) (ps : List (ℕ × ℚ)) (x : D) : ℝ :=
  (ps.map fun np => bump s np x).foldr max 0

/-- **The class of Addendum 1.12.3** (p. 71): the functions
`f(x) = q ((1 − p₁ d(x, s_{n₁}))⁺ ∨ ⋯ ∨ (1 − p_k d(x, s_{n_k}))⁺)` with `q ∈ ℚ`, `p_j ∈ ℚ`,
`p_j > 0`, `|q| ≤ 1` and `|q| p_j ≤ 1` for every `j` (equivalently `|q| (p₁ ∨ ⋯ ∨ p_k) ≤ 1`).
The book takes `k ≥ 1`; the empty list gives `0`, which is also the case `q = 0`. -/
def addendumFamily (s : ℕ → D) : Set (D → ℝ) :=
  {f | ∃ q : ℚ, ∃ ps : List (ℕ × ℚ), |q| ≤ 1 ∧ (∀ np ∈ ps, 0 < np.2 ∧ |q| * np.2 ≤ 1) ∧
    f = fun x => (q : ℝ) * bumpMax s ps x}

theorem bump_nonneg (s : ℕ → D) (np : ℕ × ℚ) (x : D) : 0 ≤ bump s np x := le_max_left _ _

theorem bump_le_one (s : ℕ → D) {np : ℕ × ℚ} (hp : 0 ≤ np.2) (x : D) : bump s np x ≤ 1 :=
  max_le zero_le_one (by
    have : 0 ≤ (np.2 : ℝ) * dist x (s np.1) := mul_nonneg (by exact_mod_cast hp) dist_nonneg
    linarith)

theorem abs_bump_sub_le (s : ℕ → D) {np : ℕ × ℚ} (hp : 0 ≤ np.2) (x y : D) :
    |bump s np x - bump s np y| ≤ np.2 * dist x y := by
  have hp' : (0 : ℝ) ≤ np.2 := by exact_mod_cast hp
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [show 1 - (np.2 : ℝ) * dist x (s np.1) - (1 - np.2 * dist y (s np.1)) =
    np.2 * (dist y (s np.1) - dist x (s np.1)) by ring, abs_mul, abs_of_nonneg hp']
  exact mul_le_mul_of_nonneg_left ((abs_dist_sub_le _ _ _).trans_eq (dist_comm _ _)) hp'

theorem continuous_bumpMax (s : ℕ → D) (ps : List (ℕ × ℚ)) : Continuous (bumpMax s ps) :=
  continuous_foldr_max_map ps (fun np x => bump s np x) fun _ =>
    continuous_const.max (continuous_const.sub (continuous_const.mul
      (continuous_id.dist continuous_const)))

theorem bumpMax_nonneg (s : ℕ → D) (ps : List (ℕ × ℚ)) (x : D) : 0 ≤ bumpMax s ps x :=
  foldr_max_ge _ _

theorem bumpMax_le_one (s : ℕ → D) {ps : List (ℕ × ℚ)} (hps : ∀ np ∈ ps, 0 ≤ np.2) (x : D) :
    bumpMax s ps x ≤ 1 :=
  foldr_max_le zero_le_one fun a ha => by
    obtain ⟨np, hnp, rfl⟩ := List.mem_map.1 ha
    exact bump_le_one s (hps np hnp) x

theorem addendumFamily_subset_BL1 (s : ℕ → D) : addendumFamily s ⊆ BL1 D := by
  rintro f ⟨q, ps, hq, hps, rfl⟩
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · rw [abs_mul, abs_of_nonneg (bumpMax_nonneg s ps x)]
    calc |(q : ℝ)| * bumpMax s ps x ≤ 1 * bumpMax s ps x :=
          mul_le_mul_of_nonneg_right hq' (bumpMax_nonneg s ps x)
      _ ≤ 1 := by rw [one_mul]; exact bumpMax_le_one s (fun np h => (hps np h).1.le) x
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul]
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    have hqpos : 0 < |(q : ℝ)| := by positivity
    have hΔ := abs_foldr_max_map_sub_le ps (fun np => bump s np x) (fun np => bump s np y)
      (fun np => (np.2 : ℝ) * dist x y) fun np h => abs_bump_sub_le s (hps np h).1.le x y
    have hB : (ps.map fun np => (np.2 : ℝ) * dist x y).foldr max 0 ≤ dist x y / |(q : ℝ)| :=
      foldr_max_le (by positivity) fun a ha => by
        obtain ⟨np, hnp, rfl⟩ := List.mem_map.1 ha
        rw [le_div_iff₀ hqpos]
        have h1 : |(q : ℝ)| * np.2 ≤ 1 := by exact_mod_cast (hps np hnp).2
        nlinarith [dist_nonneg (x := x) (y := y)]
    calc |(q : ℝ)| * |bumpMax s ps x - bumpMax s ps y| ≤ |(q : ℝ)| * (dist x y / |(q : ℝ)|) :=
          mul_le_mul_of_nonneg_left (hΔ.trans hB) hqpos.le
      _ = dist x y := by field_simp

theorem addendumFamily_countable (s : ℕ → D) : (addendumFamily s).Countable := by
  refine (countable_range fun qp : ℚ × List (ℕ × ℚ) => fun x => (qp.1 : ℝ) * bumpMax s qp.2 x).mono
    ?_
  rintro f ⟨q, ps, -, -, rfl⟩
  exact ⟨(q, ps), rfl⟩

theorem neg_mem_addendumFamily {s : ℕ → D} {f : D → ℝ} (hf : f ∈ addendumFamily s) :
    (fun x => -f x) ∈ addendumFamily s := by
  obtain ⟨q, ps, hq, hps, rfl⟩ := hf
  exact ⟨-q, ps, by rwa [abs_neg], fun np h => by rw [abs_neg]; exact hps np h,
    by funext x; push_cast; ring⟩

/-- A `bumpMax` over pairs with `p > 0` is a positive multiple of a member of the class of
Addendum 1.12.3 and of the negative of one ("every `f_m` is a multiple of a function in `F`",
p. 71). -/
theorem exists_mul_mem_addendumFamily (s : ℕ → D) {ps : List (ℕ × ℚ)}
    (hps : ∀ np ∈ ps, 0 < np.2) :
    ∃ Q : ℝ, 0 < Q ∧ (fun x => -(Q⁻¹) * bumpMax s ps x) ∈ addendumFamily s := by
  set Q : ℚ := (ps.map Prod.snd).foldr max 0 + 1 with hQ
  have hQ1 : 1 ≤ Q := by linarith [foldr_max_ge (ps.map Prod.snd) (0 : ℚ)]
  have hQpos : 0 < Q := by linarith
  have hpQ : ∀ np ∈ ps, np.2 ≤ Q := fun np h => by
    have := le_foldr_max (0 : ℚ) (List.mem_map_of_mem (f := Prod.snd) h)
    linarith
  refine ⟨Q, by exact_mod_cast hQpos, -(Q⁻¹), ps, ?_, fun np h => ⟨hps np h, ?_⟩, ?_⟩
  · rw [abs_neg, abs_of_pos (inv_pos.2 hQpos)]
    exact inv_le_one_of_one_le₀ hQ1
  · rw [abs_neg, abs_of_pos (inv_pos.2 hQpos), inv_mul_le_iff₀ hQpos, mul_one]
    exact hpQ np h
  · funext x; push_cast; ring

end Addendum

section Theorem1122

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [PseudoMetricSpace D]
  [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
  [IsProbabilityMeasure L]

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
/-- Bumps inside an open set approximate its indicator on `closure (range s)`: for `x ∈ G` in
the closure of the range of `s` and `δ > 0` there is `(n, p)` with `p > 0`,
`B(s_n, 1/p) ⊂ G` and `(1 − p d(x, s_n))⁺ > 1 − δ` (proof of Theorem 1.12.2, p. 71). -/
theorem exists_bump_gt {s : ℕ → D} {G : Set D} (hG : IsOpen G) {x : D} (hxG : x ∈ G)
    (hxs : x ∈ closure (range s)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ np : ℕ × ℚ, (0 < np.2 ∧ ball (s np.1) (1 / (np.2 : ℝ)) ⊆ G) ∧ 1 - δ < bump s np x := by
  obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.1 hG x hxG
  obtain ⟨p, hp⟩ := exists_rat_gt (2 / r)
  have hp0 : (0 : ℝ) < p := lt_trans (by positivity) hp
  obtain ⟨n, hn⟩ := mem_closure_range_iff.1 hxs (min (r / 4) (δ / p)) (by positivity)
  refine ⟨(n, p), ⟨by exact_mod_cast hp0, fun y hy => hrG ?_⟩, ?_⟩
  · have h1 : 1 / (p : ℝ) < r / 2 := by
      rw [div_lt_iff₀ hp0]; rw [div_lt_iff₀ hr] at hp; linarith
    have hy' : dist y (s n) < 1 / (p : ℝ) := hy
    rw [mem_ball]
    calc dist y x ≤ dist y (s n) + dist x (s n) := dist_triangle_right _ _ _
      _ < r / 2 + r / 4 := add_lt_add (hy'.trans h1) (hn.trans_le (min_le_left _ _))
      _ < r := by linarith
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have h2 : (p : ℝ) * dist x (s n) < p * (δ / p) :=
      mul_lt_mul_of_pos_left (hn.trans_le (min_le_right _ _)) hp0
    rw [mul_div_cancel₀ _ hp0.ne'] at h2
    show 1 - δ < 1 - (p : ℝ) * dist x (s n)
    linarith

omit [IsProbabilityMeasure L] [OpensMeasurableSpace D] in
/-- Convergence of `E*` along the class of Addendum 1.12.3 gives convergence of `E_*` of every
`bumpMax` with positive slopes. -/
theorem tendsto_innerExp_bumpMax_of_tendsto {s : ℕ → D}
    (h : ∀ f ∈ addendumFamily s,
      Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L)))
    {ps : List (ℕ × ℚ)} (hps : ∀ np ∈ ps, 0 < np.2) :
    Tendsto (fun i => innerExp (μ i) fun ω => bumpMax s ps (X i ω)) l
      (𝓝 (∫ x, bumpMax s ps x ∂L)) := by
  obtain ⟨Q, hQ, hmem⟩ := exists_mul_mem_addendumFamily s hps
  have h1 := (h _ hmem).const_mul Q
  have hb : ∀ i, IsBoundedMap fun ω => -(Q⁻¹) * bumpMax s ps (X i ω) := fun i =>
    isBoundedMap_const_mul ⟨1, fun ω => by
      rw [abs_of_nonneg (bumpMax_nonneg s ps _)]
      exact bumpMax_le_one s (fun np h => (hps np h).le) _⟩ _
  have heq : ∀ i, innerExp (μ i) (fun ω => bumpMax s ps (X i ω)) =
      -(Q * outerExp (μ i) fun ω => -(Q⁻¹) * bumpMax s ps (X i ω)) := fun i => by
    rw [← outerExp_const_mul (hb i) hQ, innerExp]
    congr 2; funext ω; field_simp
  have hI : ∫ x, bumpMax s ps x ∂L = -(Q * ∫ x, -(Q⁻¹) * bumpMax s ps x ∂L) := by
    rw [integral_const_mul]; field_simp
  rw [hI]
  exact h1.neg.congr fun i => (heq i).symm

/-- **Theorem 1.12.2, (ii) ⇒ (i), with the class of Addendum 1.12.3** (p. 71): let `s` be a
sequence whose closure carries `L`. If `E* f(Xα) → ∫ f dL` for every `f` in the countable
class `addendumFamily s`, then `Xα ⇝ L`. (The book writes `liminf P*(Xα ∈ G)` and
`E* f_m(Xα)`; the portmanteau theorem needs `P_*` and `E_*`, which the argument gives because
the class is closed under `f ↦ −f`.) -/
theorem weakConv_of_tendsto_addendumFamily {s : ℕ → D} (hL : L (closure (range s))ᶜ = 0)
    (h : ∀ f ∈ addendumFamily s,
      Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L))) :
    WeakConv μ X l L := by
  classical
  refine weakConv_of_forall_isOpen fun G hG => ?_
  have hGm : MeasurableSet G := hG.measurableSet
  -- an increasing sequence of `bumpMax`s below `1_G` converging to `1_G` on `closure (range s)`
  set good : ℕ × ℚ → Prop := fun np => 0 < np.2 ∧ ball (s np.1) (1 / (np.2 : ℝ)) ⊆ G
  set e : ℕ → ℕ × ℚ := fun m => (Encodable.decode (α := ℕ × ℚ) m).getD (0, 0)
  set ps : ℕ → List (ℕ × ℚ) := fun m => ((List.range m).map e).filter fun np => good np
  have hps : ∀ m, ∀ np ∈ ps m, good np := fun m np h => by
    simpa using (List.mem_filter.1 h).2
  have hps0 : ∀ m, ∀ np ∈ ps m, 0 < np.2 := fun m np h => (hps m np h).1
  have hle : ∀ m x, bumpMax s (ps m) x ≤ G.indicator 1 x := by
    intro m x
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact bumpMax_le_one s (fun np h => (hps0 m np h).le) x
    · rw [indicator_of_notMem hx]
      refine foldr_max_le le_rfl fun a ha => ?_
      obtain ⟨np, hnp, rfl⟩ := List.mem_map.1 ha
      refine max_le le_rfl (not_lt.1 fun hlt => hx ((hps m np hnp).2 ?_))
      have hp : (0 : ℝ) < np.2 := by exact_mod_cast (hps m np hnp).1
      rw [mem_ball, lt_div_iff₀ hp]
      linarith [mul_comm (np.2 : ℝ) (dist x (s np.1))]
  have hlim : ∀ x ∈ closure (range s),
      Tendsto (fun m => bumpMax s (ps m) x) atTop (𝓝 (G.indicator 1 x)) := by
    intro x hxs
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx, Pi.one_apply]
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun m =>
        lt_of_le_of_lt (bumpMax_le_one s (fun np h => (hps0 m np h).le) x) ha⟩
      obtain ⟨np, hgood, hnp⟩ := exists_bump_gt hG hx hxs (show 0 < 1 - a by linarith)
      refine eventually_atTop.2 ⟨Encodable.encode np + 1, fun m hm => ?_⟩
      have hmem : np ∈ ps m := by
        refine List.mem_filter.2 ⟨List.mem_map.2 ⟨Encodable.encode np,
          List.mem_range.2 (by omega), by
            show (Encodable.decode (Encodable.encode np)).getD (0, 0) = np
            rw [Encodable.encodek]; rfl⟩, decide_eq_true hgood⟩
      have := le_foldr_max (0 : ℝ) (List.mem_map_of_mem (f := fun np => bump s np x) hmem)
      unfold bumpMax
      linarith
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr fun m => ?_
      have := hle m x
      rw [indicator_of_notMem hx] at this
      exact le_antisymm (bumpMax_nonneg s _ x) this
  have hint : Tendsto (fun m => ∫ x, bumpMax s (ps m) x ∂L) atTop
      (𝓝 (∫ x, G.indicator 1 x ∂L)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (continuous_bumpMax s _).aestronglyMeasurable) (integrable_const 1)
      (fun m => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (bumpMax_nonneg s _ x)]
      exact bumpMax_le_one s (fun np h => (hps0 m np h).le) x
    · refine measure_mono_null (fun x hx => ?_) hL
      exact fun hxs => hx (hlim x hxs)
  rw [integral_indicator_one hGm] at hint
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hcG : c.toReal < L.real G := by
    rw [measureReal_def]
    exact ENNReal.toReal_strict_mono (measure_ne_top _ _) hc
  obtain ⟨m, hm⟩ := (hint.eventually (lt_mem_nhds hcG)).exists
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [(tendsto_innerExp_bumpMax_of_tendsto h (hps0 m)).eventually
    (lt_mem_nhds hm)] with i hi
  have hb1 : IsBoundedMap fun ω => bumpMax s (ps m) (X i ω) := ⟨1, fun ω => by
    rw [abs_of_nonneg (bumpMax_nonneg s _ _)]
    exact bumpMax_le_one s (fun np h => (hps0 m np h).le) _⟩
  have hb2 : IsBoundedMap ({ω | X i ω ∈ G}.indicator fun _ => (1 : ℝ)) := ⟨1, fun ω => by
    by_cases h' : ω ∈ {ω | X i ω ∈ G} <;> simp [h']⟩
  have hmono := innerExp_mono (μ := μ i) hb1 hb2 fun ω => by
    have := hle m (X i ω)
    by_cases h' : X i ω ∈ G
    · rw [indicator_of_mem h', Pi.one_apply] at this
      rw [indicator_of_mem (show ω ∈ {ω | X i ω ∈ G} from h')]
      exact this
    · rw [indicator_of_notMem h'] at this
      rw [indicator_of_notMem (show ω ∉ {ω | X i ω ∈ G} from h')]
      exact this
  rw [innerExp_indicator_one] at hmono
  have hc' : c ≠ ⊤ := ne_top_of_lt (hc.trans_le prob_le_one)
  have hlt : c.toReal ≤ 1 - (μ i {ω | X i ω ∉ G}).toReal := by
    have : {ω | X i ω ∈ G}ᶜ = {ω | X i ω ∉ G} := rfl
    rw [this] at hmono
    linarith
  calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc').symm
    _ ≤ ENNReal.ofReal (1 - (μ i {ω | X i ω ∉ G}).toReal) := ENNReal.ofReal_le_ofReal hlt
    _ = 1 - μ i {ω | X i ω ∉ G} := by
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Theorem 1.12.2 with Addendum 1.12.3** (p. 71): let `s` be a sequence and `L` a Borel
probability measure carried by the closure of the range of `s` (for instance `s` dense in a
separable `D0` with `L(D0ᶜ) = 0`). For the countable class `F = addendumFamily s ⊂ BL₁`, the
following are equivalent: (i) `Xα ⇝ L`; (ii) `E* f(Xα) → ∫ f dL` for every `f ∈ F`;
(iii) `E* f(Xα) → ∫ f dL` uniformly in `f ∈ F`. -/
theorem weakConv_tfae_addendumFamily {s : ℕ → D} (hL : L (closure (range s))ᶜ = 0) :
    List.TFAE [WeakConv μ X l L,
      ∀ f ∈ addendumFamily s,
        Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L)),
      TendstoUniformlyOn (fun i f => outerExp (μ i) fun ω => f (X i ω))
        (fun f => ∫ x, f x ∂L) l (addendumFamily s)] := by
  tfae_have 1 → 3 := fun h =>
    h.tendstoUniformlyOn_of_lipschitz ((countable_range s).isSeparable.closure) hL
      (M := 1) (K := 1) (fun f hf => (addendumFamily_subset_BL1 s hf).1)
      (fun f hf => BL1.abs_sub_le (addendumFamily_subset_BL1 s hf))
  tfae_have 3 → 2 := fun h f hf => h.tendsto_at hf
  tfae_have 2 → 1 := weakConv_of_tendsto_addendumFamily hL
  tfae_finish

end Theorem1122

universe u v


/-- **Theorem 1.12.2** (p. 71): for every separable `D0 ⊂ D` there is a countable class
`F ⊂ BL₁(D)` (so uniformly bounded and uniformly equicontinuous) such that for every net of maps
`Xα` and every Borel probability measure `L` with `L((cl D0)ᶜ) = 0` (implied by the book's
`P(X ∈ D0) = 1`), the statements (i) `Xα ⇝ L`,
(ii) `E* f(Xα) → ∫ f dL` for every `f ∈ F`, (iii) the same uniformly in `f ∈ F`, are
equivalent. `F` is the class of Addendum 1.12.3 for a dense sequence of `D0`
(`weakConv_tfae_addendumFamily`). -/
theorem exists_countable_subset_BL1_tfae {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {D0 : Set D} (hD0 : TopologicalSpace.IsSeparable D0) :
    ∃ F : Set (D → ℝ), F.Countable ∧ F ⊆ BL1 D ∧
      ∀ {ι : Type u} {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
        [∀ i, IsProbabilityMeasure (μ i)] (X : ∀ i, Ω i → D) (l : Filter ι) (L : Measure D)
        [IsProbabilityMeasure L], L (closure D0)ᶜ = 0 →
        List.TFAE [WeakConv μ X l L,
          ∀ f ∈ F, Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L)),
          TendstoUniformlyOn (fun i f => outerExp (μ i) fun ω => f (X i ω))
            (fun f => ∫ x, f x ∂L) l F] := by
  rcases D0.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, countable_empty, empty_subset _, fun μ _ X l L _ hL => ?_⟩
    rw [closure_empty, compl_empty, measure_univ] at hL
    exact absurd hL one_ne_zero
  have : TopologicalSpace.SeparableSpace D0 := hD0.separableSpace
  have : Nonempty D0 := hne.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq D0
  set s : ℕ → D := fun n => (u n : D)
  have hsub : D0 ⊆ closure (range s) := fun x hx => mem_closure_range_iff.2 fun ε hε => by
    obtain ⟨n, hn⟩ := hu.exists_dist_lt ⟨x, hx⟩ hε
    exact ⟨n, hn⟩
  refine ⟨addendumFamily s, addendumFamily_countable s, addendumFamily_subset_BL1 s,
    fun μ _ X l L _ hL => weakConv_tfae_addendumFamily ?_⟩
  exact measure_mono_null (compl_subset_compl.2 (closure_minimal hsub isClosed_closure)) hL

/-! ### Theorem 1.12.4 and Problem 1.12.5: the bounded Lipschitz metric on measures -/

section Measures

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- For measurable maps (here the identity on `(D, μ_α)`), `sup_{f ∈ BL₁} |E* f − ∫ f dL|` is
the bounded Lipschitz distance. -/
theorem supBL1_id_eq_dBL {ι : Type*} (μs : ι → Measure D) [∀ i, IsProbabilityMeasure (μs i)]
    (L : Measure D) (i : ι) :
    supBL1 (Ω := fun _ => D) μs (fun _ => id) L i = dBL (μs i) L := by
  unfold supBL1 dBL
  congr 1; funext f
  rw [show (fun ω => (f : D → ℝ) ((fun _ => id) i ω)) = fun ω => (f : D → ℝ) ω from rfl,
    outerExp_eq_integral (μ := μs i) (T := fun ω => (f : D → ℝ) ω) ⟨1, fun ω => f.2.1 ω⟩
      (BL1.toBCF f.2).continuous.measurable]

/-- Weak convergence of Borel probability measures is `WeakConv` of the identity maps. -/
theorem tendsto_iff_weakConv_id {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure D}
    {μ : ProbabilityMeasure D} :
    Tendsto μs l (𝓝 μ) ↔
      WeakConv (Ω := fun _ => D) (fun i => (μs i : Measure D)) (fun _ => id) l μ := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun f => ?_
  have h : ∀ i, outerExp (μs i : Measure D) (fun ω => f (id ω)) = ∫ x, f x ∂(μs i : Measure D) :=
    fun i => outerExp_eq_integral (isBoundedMap_comp f id) (f.continuous.measurable.comp
      measurable_id)
  simp only [h]

/-- **Theorem 1.12.4, metrization part** (p. 72), for a separable limit on an arbitrary
(pseudo)metric space and along an arbitrary filter: `μ_α → μ` weakly iff
`d_BL(μ_α, μ) → 0`, whenever `μ` is concentrated on a separable set. This generalizes
`tendsto_iff_tendsto_dBL` (separable `D`, countably generated filter). -/
theorem tendsto_iff_tendsto_dBL_of_isSeparable {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure D} {μ : ProbabilityMeasure D} {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hμS : (μ : Measure D) Sᶜ = 0) :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i => dBL (μs i : Measure D) μ) l (𝓝 0) := by
  rw [tendsto_iff_weakConv_id, weakConv_iff_tendsto_supBL1 hS hμS]
  simp only [funext (supBL1_id_eq_dBL (fun i => (μs i : Measure D)) (μ : Measure D))]

/-- **`d_BL` is a metric on Borel probability measures** (p. 72): `d_BL(μ, ν) = 0` iff
`μ = ν`, on a (pseudo)metric space with its Borel σ-field. If `d_BL(μ, ν) = 0`, the constant net
`μ` converges weakly to `ν` (`weakConv_of_tendsto_supBL1`, which needs no separability), so
bounded continuous functions have equal integrals. Together with `dBL_comm` and `dBL_triangle`,
this makes `d_BL` a metric. -/
theorem dBL_eq_zero_iff [BorelSpace D] (μ ν : Measure D) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : dBL μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hw : WeakConv (Ω := fun _ : ℕ => D) (fun _ => μ) (fun _ => id) atTop ν := by
      refine weakConv_of_tendsto_supBL1 ?_
      have h0 : supBL1 (Ω := fun _ : ℕ => D) (fun _ => μ) (fun _ => id) ν = fun _ => 0 :=
        funext fun i => (supBL1_id_eq_dBL (fun _ : ℕ => μ) ν i).trans h
      rw [h0]
      exact tendsto_const_nhds
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have h1 := hw f
    have h2 : outerExp μ (fun ω => f (id ω)) = ∫ x, f x ∂μ :=
      outerExp_eq_integral (isBoundedMap_comp f id) (f.continuous.measurable.comp measurable_id)
    simp only [h2] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  · subst h
    exact le_antisymm (Real.iSup_le (fun f => by simp) le_rfl) (dBL_nonneg _ _)

/-- **Problem 1.12.5** (p. 75): `d_BL(δ_x, δ_y) = d(x, y) ∧ 2`. -/
theorem dBL_dirac (x y : D) : dBL (Measure.dirac x) (Measure.dirac y) = min (dist x y) 2 := by
  have hint : ∀ {f : D → ℝ}, f ∈ BL1 D → ∀ z, ∫ w, f w ∂(Measure.dirac z) = f z := fun hf z =>
    integral_dirac' _ z (BL1.toBCF hf).continuous.stronglyMeasurable
  refine le_antisymm (Real.iSup_le (fun f => ?_) (by positivity)) ?_
  · rw [hint f.2, hint f.2]
    refine le_min (by simpa using BL1.abs_sub_le f.2 x y) ?_
    exact (abs_sub _ _).trans (by linarith [f.2.1 x, f.2.1 y])
  · set f0 : D → ℝ := fun z => min (dist x z - 1) 1 with hf0
    have hf0BL : f0 ∈ BL1 D := by
      refine ⟨fun z => ?_, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
      · rw [abs_le]; constructor
        · exact le_min (by linarith [dist_nonneg (x := x) (y := z)]) (by norm_num)
        · exact min_le_right _ _
      · rw [NNReal.coe_one, one_mul, Real.dist_eq]
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
        have h := abs_dist_sub_le z w x
        rw [dist_comm z x, dist_comm w x] at h
        calc _ = |dist x z - dist x w| := by congr 1; ring
          _ ≤ dist z w := h
    have h := abs_integral_sub_le_dBL (μ := Measure.dirac x) (ν := Measure.dirac y) hf0BL
    rw [hint hf0BL, hint hf0BL] at h
    have hx : f0 x = -1 := by simp [hf0]
    rw [hx] at h
    have hy : |-1 - f0 y| = min (dist x y) 2 := by
      rw [hf0, abs_sub_comm, show min (dist x y - 1) 1 - -1 = min (dist x y - 1) 1 + 1 by ring,
        abs_of_nonneg (by
          have := le_min (show -1 ≤ dist x y - 1 by linarith [dist_nonneg (x := x) (y := y)])
            (show (-1 : ℝ) ≤ 1 by norm_num)
          linarith), ← min_add_add_right]
      norm_num
    rwa [hy] at h

/-- **Theorem 1.12.4, separability, "only if"** (p. 72): if some countable set of Borel
probability measures approximates every Dirac measure in the bounded Lipschitz distance (as is
the case if the separable Borel probability measures form a separable set under `d_BL`), then
`D` is separable. -/
theorem separableSpace_of_dBL_approx {C : Set (Measure D)} (hC : C.Countable)
    (happ : ∀ x : D, ∀ ε > 0, ∃ ν ∈ C, IsProbabilityMeasure ν ∧ dBL ν (Measure.dirac x) < ε) :
    TopologicalSpace.SeparableSpace D := by
  classical
  rcases isEmpty_or_nonempty D with hD | ⟨⟨x₀⟩⟩
  · exact ⟨⟨∅, countable_empty, fun x => isEmptyElim x⟩⟩
  -- for each `ν ∈ C` and `n`, a point `y` with `d_BL(ν, δ_y) < 1/(n+1)`, if there is one
  have hpick : ∀ p : C × ℕ, ∃ y : D, (∃ x : D, IsProbabilityMeasure (p.1 : Measure D) ∧
      dBL (p.1 : Measure D) (Measure.dirac x) < 1 / ((p.2 : ℝ) + 1)) →
      IsProbabilityMeasure (p.1 : Measure D) ∧
        dBL (p.1 : Measure D) (Measure.dirac y) < 1 / ((p.2 : ℝ) + 1) := by
    intro p
    by_cases h : ∃ x : D, IsProbabilityMeasure (p.1 : Measure D) ∧
      dBL (p.1 : Measure D) (Measure.dirac x) < 1 / ((p.2 : ℝ) + 1)
    · obtain ⟨x, hx⟩ := h; exact ⟨x, fun _ => hx⟩
    · exact ⟨x₀, fun h' => absurd h' h⟩
  choose y hy using hpick
  have : Countable C := hC.to_subtype
  refine ⟨⟨range y, countable_range y, Metric.dense_iff.2 fun x r hr => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min r 2 / 2 by positivity)
  obtain ⟨ν, hνC, hνP, hν⟩ := happ x (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨hP, hyn⟩ := hy (⟨ν, hνC⟩, n) ⟨x, hνP, hν⟩
  have := hνP
  refine ⟨y (⟨ν, hνC⟩, n), ?_, mem_range_self _⟩
  have htri := dBL_triangle (Measure.dirac x) ν (Measure.dirac (y (⟨ν, hνC⟩, n)))
  rw [dBL_dirac, dBL_comm (Measure.dirac x)] at htri
  have hlt : min (dist x (y (⟨ν, hνC⟩, n))) 2 < min r 2 := by simp only at hyn; linarith
  rw [mem_ball, dist_comm]
  by_contra hge
  push Not at hge
  exact absurd hlt (not_lt.2 (min_le_min_right 2 hge))

end Measures

section Completeness

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- **Theorem 1.12.4, completeness, "only if"** (p. 73), in the stronger form that only
Cauchy sequences of Dirac measures are used and their limits need not be separable: if every
`d_BL`-Cauchy sequence of Dirac measures converges in `d_BL` to some Borel probability measure,
then `D` is complete. -/
theorem completeSpace_of_dBL_complete
    (h : ∀ x : ℕ → D, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        dBL (Measure.dirac (x m)) (Measure.dirac (x n)) < ε) →
      ∃ P : ProbabilityMeasure D,
        Tendsto (fun n => dBL (Measure.dirac (x n)) (P : Measure D)) atTop (𝓝 0)) :
    CompleteSpace D := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  obtain ⟨P, hP⟩ := h x fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx ε hε
    exact ⟨N, fun m hm n hn => by rw [dBL_dirac]; exact (min_le_left _ _).trans_lt (hN m hm n hn)⟩
  set δs : ℕ → ProbabilityMeasure D := fun n => ⟨Measure.dirac (x n), inferInstance⟩
  have hw : Tendsto δs atTop (𝓝 P) := tendsto_of_tendsto_dBL hP
  choose N hN using fun m : ℕ => Metric.cauchySeq_iff'.1 hx (1 / ((m : ℝ) + 1))
    Nat.one_div_pos_of_nat
  set F : ℕ → Set D := fun m => closedBall (x (N m)) (1 / ((m : ℝ) + 1))
  have hF1 : ∀ m, (P : Measure D) (F m) = 1 := by
    intro m
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw
      (isClosed_closedBall (x := x (N m)) (ε := 1 / ((m : ℝ) + 1)))
    have hev : ∀ᶠ n in atTop, ((δs n : ProbabilityMeasure D) : Measure D) (F m) = 1 :=
      eventually_atTop.2 ⟨N m, fun n hn => Measure.dirac_apply_of_mem
        (mem_closedBall.2 (hN m n hn).le)⟩
    rw [limsup_congr hev, limsup_const] at hlim
    exact le_antisymm prob_le_one hlim
  have hcompl : (P : Measure D) (⋂ m, F m)ᶜ = 0 := by
    rw [compl_iInter]
    refine measure_iUnion_null fun m => ?_
    rw [prob_compl_eq_zero_iff₀ isClosed_closedBall.measurableSet.nullMeasurableSet]
    exact hF1 m
  have hne : (⋂ m, F m).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, compl_empty, measure_univ] at hcompl
    exact one_ne_zero hcompl
  obtain ⟨z, hz⟩ := hne
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  refine ⟨N m, fun n hn => ?_⟩
  have h1 := hN m n hn
  have h2 : dist z (x (N m)) ≤ 1 / ((m : ℝ) + 1) := mem_closedBall.1 (mem_iInter.1 hz m)
  calc dist (x n) z ≤ dist (x n) (x (N m)) + dist z (x (N m)) := dist_triangle_right _ _ _
    _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by linarith
    _ < ε := by linarith

end Completeness

end EmpiricalProcess
