/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.TailBoundsBernstein

/-!
# Bernstein-type tail bounds for `‖𝔾ₙ‖_F` under polynomial uniform entropy

van der Vaart and Wellner (2023), §2.14.6, **Theorem 2.14.36** (printed p. 348) and its proof
(pp. 354–355): for a pointwise separable class `F` of measurable functions `f : 𝒳 → [0, 1]`
with polynomial `L₂` covering numbers (2.14.25), `σ_F² ≤ σ² ≤ 1` and `δ > 0`,
`P(‖𝔾ₙ‖_F > t) ≤ C (1/σ)^{2V} (1 ∨ t/σ)^{3V + δ} exp(−(1/2) t²/(σ² + (3 + t)/√n))`
for every `t > 0`, with `C` depending on `K`, `V` and `δ` only.

## Main results

* `exists_net_subset_restrict`: a net with arbitrary centres at radius `r` yields one of the same
  size, at radius `2r`, whose centres are restrictions of members of the class.
* `hasPolyEmpiricalCovering_sq`: the squares `{f² : f ∈ F}` of a `[0, 1]`-valued class satisfy
  (2.14.25) with `2K` in place of `K` (p. 355: `N(ε, F², L₂(Q)) ≤ N(ε/2, F, L₂(Q))`).
* `measure_exists_popVar_gt_le_three`: `P^N(∃ f, ℙ_N(f − ℙ_N f)² > σ² + 3ρ)` is at most
  the sum of the probabilities that `ℙ_N − P` exceeds `ρ` on `F²` and on `F`.
* `one_sub_mul_measure_le_chaining_bernstein_of_mem`: the master inequality of the proof with
  the coarsest net taken inside the class, so that the variance in the Hoeffding–Bernstein step
  is `v₀` itself.
* `measure_lt_iSup_abs_empProc_le_polyCovering_bernstein`: **Theorem 2.14.36**.

## Deviations from the book

* The tuning constants are the library's own. With `y = t/(2σ)`: `m = ⌈y²⌉ + 1`,
  `a = b = 1 − y^{−2}`, `s = 3/√n`, geometric nets `ε_q = 2σ y^{−3−κ} 2^{−q}`
  (`κ = δ/(V + 1)`) and weights `η_q = y^{−2}(1/4)(3/4)^q`. The book's choice
  `m = ⌊(t/σ)²⌋`, `a = 1 − (t/σ)^{−2}` (p. 354) makes the factor
  `1 − nσ²/((1 − a)²t²n')` of Lemma 2.14.41 equal to `1 − (t/σ)²/(m − 1) < 0`, so that the
  inequality obtained from it is void (p. 355 calls it bounded). The proof here takes
  `1 − a = y^{−2} = 4(t/σ)^{−2}` and `m − 1 ≥ y²`, so that the factor is
  `1 − y²/(4(m − 1)) ≥ 3/4`. (Keeping the book's `a` and taking `m − 1 > (t/σ)²` would also
  make the factor positive.)
* The coarsest net is taken inside the class (at the cost of halving its radius), so that the
  variance bound `P(f − Pf)² + s` on the event `C_n` applies to the net element itself; the
  book applies it to `π_{q₀} f` without comment.
* `P*(C_n)` is bounded through `s ≤ ‖ℙ_N − P‖_{F²} + 2‖ℙ_N − P‖_F` with the threshold `s/3`
  on both terms, and then by Theorem 2.14.28 in the form proved in the library (power `3V + δ`)
  applied at sample size `N = mn` to the countable classes `G` and `G²`.
* (2.14.25) is needed only for the empirical measures of finite populations, with arbitrary
  centres (`HasPolyEmpiricalCovering`); `K > 0`, `V ≥ 0`. The variance bound is assumed only
  for `σ > 0`, `σ ≤ 1`.

## Non-vacuity

The example at the end of the file applies the theorem to a single measurable `[0, 1]`-valued
function with any `0 < σ ≤ 1` bounding its standard deviation (`σ = 1/2` always does); the bound
tends to `0` as `t → ∞`.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Nets inside the class and the class of squares -/

omit [MeasurableSpace 𝒳] in
/-- A net with centres anywhere at radius `r` (in `L₂(ℙ_N)`) yields a net with at most as many
elements, at radius `2r`, whose centres are restrictions `f(z)` of members `f` of the class. -/
theorem exists_net_subset_restrict {F : Set (𝒳 → ℝ)} {N : ℕ} {z : Fin N → 𝒳}
    {T : Finset (Fin N → ℝ)} {r : ℝ}
    (hT : ∀ f ∈ F, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ N * r ^ 2) :
    ∃ T₀ : Finset (Fin N → ℝ), T₀.card ≤ T.card ∧
      (∀ g ∈ T₀, ∃ f ∈ F, g = fun i => f (z i)) ∧
      ∀ f ∈ F, ∃ g ∈ T₀, ∑ i, (f (z i) - g i) ^ 2 ≤ N * (2 * r) ^ 2 := by
  classical
  let Pr : (Fin N → ℝ) → Prop := fun g => ∃ f ∈ F, ∑ i, (f (z i) - g i) ^ 2 ≤ N * r ^ 2
  let c : (Fin N → ℝ) → (Fin N → ℝ) := fun g =>
    if h : Pr g then fun i => h.choose (z i) else g
  refine ⟨(T.filter Pr).image c, Finset.card_image_le.trans (Finset.card_filter_le _ _), ?_, ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
    have hP : Pr g' := (Finset.mem_filter.1 hg').2
    exact ⟨hP.choose, hP.choose_spec.1, by simp only [c, hP, ↓reduceDIte]⟩
  · intro f hf
    obtain ⟨g, hgT, hfg⟩ := hT f hf
    have hP : Pr g := ⟨f, hf, hfg⟩
    refine ⟨c g, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hgT, hP⟩), ?_⟩
    simp only [c, hP, ↓reduceDIte]
    have h2 := hP.choose_spec.2
    calc ∑ i, (f (z i) - hP.choose (z i)) ^ 2
        ≤ ∑ i, (2 * (f (z i) - g i) ^ 2 + 2 * (hP.choose (z i) - g i) ^ 2) :=
          Finset.sum_le_sum fun i _ => by
            nlinarith [sq_nonneg (f (z i) + hP.choose (z i) - 2 * g i)]
      _ = 2 * ∑ i, (f (z i) - g i) ^ 2 + 2 * ∑ i, (hP.choose (z i) - g i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ N * (2 * r) ^ 2 := by nlinarith

/-- `(a² − c²)² ≤ 4(a − c)²` for `a, c ∈ [0, 1]`. -/
private theorem sq_sub_sq_sq_le {a c : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    (a ^ 2 - c ^ 2) ^ 2 ≤ 4 * (a - c) ^ 2 := by
  have e : (a ^ 2 - c ^ 2) ^ 2 = (a - c) ^ 2 * (a + c) ^ 2 := by ring
  have h4 : (a + c) ^ 2 ≤ 4 := by nlinarith
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (a - c))]

omit [MeasurableSpace 𝒳] in
/-- A net for `F` at radius `ε/2` gives a net for the squares `F²` at radius `ε` (p. 355), with
centres the squares of the clipped centres. -/
theorem exists_net_sq {F : Set (𝒳 → ℝ)} (hF01 : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) {N : ℕ}
    {z : Fin N → 𝒳} {T : Finset (Fin N → ℝ)} {ε : ℝ}
    (hT : ∀ f ∈ F, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ N * (ε / 2) ^ 2) :
    ∀ f ∈ (fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' F,
      ∃ g ∈ T.image (fun g : Fin N → ℝ => fun i => clipUnit g i ^ 2),
        ∑ i, (f (z i) - g i) ^ 2 ≤ N * ε ^ 2 := by
  classical
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg, hfg⟩ := hT f hf
  refine ⟨_, Finset.mem_image_of_mem _ hg, ?_⟩
  have hc := sum_sq_sub_clipUnit_le (fun i => f (z i)) g fun i => hF01 f hf (z i)
  calc ∑ i, (f (z i) ^ 2 - clipUnit g i ^ 2) ^ 2
      ≤ ∑ i, 4 * (f (z i) - clipUnit g i) ^ 2 :=
        Finset.sum_le_sum fun i _ => sq_sub_sq_sq_le (hF01 f hf (z i)) (clipUnit_mem g i)
    _ = 4 * ∑ i, (f (z i) - clipUnit g i) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (N * (ε / 2) ^ 2) := by gcongr; exact hc.trans hfg
    _ = N * ε ^ 2 := by ring

omit [MeasurableSpace 𝒳] in
/-- The squares of a `[0, 1]`-valued class with polynomial empirical covering numbers `(K/ε)^V`
have polynomial empirical covering numbers `(2K/ε)^V` (p. 355). -/
theorem hasPolyEmpiricalCovering_sq {F : Set (𝒳 → ℝ)}
    (hF01 : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) {K V : ℝ} (hcov : HasPolyEmpiricalCovering F K V) :
    HasPolyEmpiricalCovering ((fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' F) (2 * K) V := by
  classical
  intro N z ε hε hεK
  obtain ⟨T, hTc, hT⟩ := hcov N z (ε / 2) (by positivity) (by linarith)
  refine ⟨T.image fun g => fun i => clipUnit g i ^ 2, ?_, exists_net_sq hF01 hT⟩
  refine (Nat.cast_le.2 Finset.card_image_le).trans (hTc.trans (le_of_eq ?_))
  congr 1
  field_simp

/-! ### The event `C_n` -/

/-- The event `Cᶜ` of the proof of Theorems 2.14.36–2.14.37 (p. 355), with the threshold `s/3`
on both terms of `s 1{C_n} ≤ ‖ℙ_N − P‖_{F²} + 2‖ℙ_N − P‖_F`: for `[0, 1]`-valued measurable `f`
with `Var_P f ≤ σ²` and any real `ρ`, if `ℙ_N(f − ℙ_N f)² > σ² + 3ρ` for some `f ∈ F`, then
`|ℙ_N f² − P f²| > ρ` or `|ℙ_N f − P f| > ρ` for some `f ∈ F`. -/
theorem measure_exists_popVar_gt_le_three (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f) (hF01 : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {σ2 : ℝ} (hvar : ∀ f ∈ F, variance f P ≤ σ2) {N : ℕ} {ρ : ℝ} :
    (Measure.pi fun _ : Fin N => P) {z | ∃ f ∈ F, σ2 + 3 * ρ < popVar (fun i => f (z i))} ≤
      (Measure.pi fun _ : Fin N => P)
          {z | ∃ f ∈ (fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' F,
            ρ < |(∑ i, f (z i)) / N - ∫ x, f x ∂P|} +
        (Measure.pi fun _ : Fin N => P)
          {z | ∃ f ∈ F, ρ < |(∑ i, f (z i)) / N - ∫ x, f x ∂P|} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro z hz
  obtain ⟨f, hf, hlt⟩ := hz
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt,
    Set.mem_image, forall_exists_index, and_imp] at hcon
  obtain ⟨h2, h1⟩ := hcon
  have hsq := h2 _ f hf rfl
  have hlin := h1 f hf
  have hV := variance_eq_sub (memLp_two_of_unit (P := P) (hFm f hf) (hF01 f hf))
  have hV' : variance f P = ∫ x, f x ^ 2 ∂P - (∫ x, f x ∂P) ^ 2 := by
    rw [hV]; rfl
  set m := (∑ i, f (z i)) / N with hm
  set μ := ∫ x, f x ∂P with hμ
  have hpm : popMean (fun i => f (z i)) = m := rfl
  have hpv := popVar_eq_sub (fun i => f (z i))
  rw [hpm] at hpv
  have hm01 : 0 ≤ m ∧ m ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp [hm]
    have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
    have h := popMean_mem_Icc_inf'_sup' (fun i => f (z i)) hne
    rw [hpm] at h
    exact ⟨((Finset.le_inf'_iff _ _).2 fun j _ => (hF01 f hf (z j)).1).trans h.1,
      h.2.trans ((Finset.sup'_le_iff _ _).2 fun j _ => (hF01 f hf (z j)).2)⟩
  have hμ01 : 0 ≤ μ ∧ μ ≤ 1 := by
    constructor
    · exact integral_nonneg fun x => (hF01 f hf x).1
    · have hfi : Integrable f P :=
        (memLp_two_of_unit (P := P) (hFm f hf) (hF01 f hf)).integrable one_le_two
      calc μ ≤ ∫ _x, (1 : ℝ) ∂P :=
            integral_mono hfi (integrable_const 1) fun x => (hF01 f hf x).2
        _ = 1 := by simp
  have hdiff : μ ^ 2 - m ^ 2 ≤ 2 * |m - μ| := by
    have : μ ^ 2 - m ^ 2 = (μ - m) * (μ + m) := by ring
    rw [this]
    have h3 : (μ - m) * (μ + m) ≤ |μ - m| * (μ + m) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    rw [abs_sub_comm] at h3
    nlinarith [abs_nonneg (m - μ)]
  have hsq' := (abs_le.1 hsq).2
  have := hvar f hf
  rw [hV'] at this
  linarith

/-- For a `[0, 1]`-valued measurable `g`, `|ℙ_N g − P g| ≤ 1`. -/
private theorem abs_mean_sub_integral_le_one (P : Measure 𝒳) [IsProbabilityMeasure P] {g : 𝒳 → ℝ}
    (hg : Measurable g) (h01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) {N : ℕ} (hN : 0 < N)
    (z : Fin N → 𝒳) : |(∑ i, g (z i)) / N - ∫ x, g x ∂P| ≤ 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hs0 : 0 ≤ ∑ i, g (z i) := Finset.sum_nonneg fun i _ => (h01 (z i)).1
  have hs1 : ∑ i, g (z i) ≤ N := by
    calc ∑ i, g (z i) ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h01 (z i)).2
      _ = N := by simp
  have hm0 : 0 ≤ (∑ i, g (z i)) / N := div_nonneg hs0 hNr.le
  have hm1 : (∑ i, g (z i)) / N ≤ 1 := (div_le_one hNr).2 hs1
  have hi0 : 0 ≤ ∫ x, g x ∂P := integral_nonneg fun x => (h01 x).1
  have hi1 : ∫ x, g x ∂P ≤ 1 := by
    have hgi : Integrable g P := (memLp_two_of_unit (P := P) hg h01).integrable one_le_two
    calc ∫ x, g x ∂P ≤ ∫ _x, (1 : ℝ) ∂P := integral_mono hgi (integrable_const 1) fun x => (h01 x).2
      _ = 1 := by simp
  rw [abs_le]; constructor <;> linarith

/-- A deviation `|ℙ_N f − P f| > R/√N` of some `f` in a `[0, 1]`-valued class `H` is a
deviation `‖𝔾_N‖_H > R`. -/
theorem measure_exists_lt_abs_le_measure_lt_iSup (P : Measure 𝒳) [IsProbabilityMeasure P]
    {H : Set (𝒳 → ℝ)} (hHm : ∀ f ∈ H, Measurable f) (hH01 : ∀ f ∈ H, ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {N : ℕ} (hN : 0 < N) (R : ℝ) :
    (Measure.pi fun _ : Fin N => P)
        {z | ∃ f ∈ H, R / √N < |(∑ i, f (z i)) / N - ∫ x, f x ∂P|} ≤
      (Measure.pi fun _ : Fin N => P) {y | R < ⨆ f : H, |empProc P (f : 𝒳 → ℝ) y|} := by
  refine measure_mono fun z hz => ?_
  obtain ⟨f, hf, hlt⟩ := hz
  have hsqrt : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hbdd : BddAbove (Set.range fun g : H => |empProc P (g : 𝒳 → ℝ) z|) := by
    refine ⟨√(N : ℝ), ?_⟩
    rintro _ ⟨g, rfl⟩
    show |empProc P (g : 𝒳 → ℝ) z| ≤ √(N : ℝ)
    rw [empProc_eq_sqrt_mul_div_sub P hN, abs_mul, abs_of_pos hsqrt]
    have := abs_mean_sub_integral_le_one P (hHm g g.2) (hH01 g g.2) hN z
    nlinarith
  refine lt_of_lt_of_le ?_ (le_ciSup hbdd ⟨f, hf⟩)
  show R < |empProc P f z|
  rw [empProc_eq_sqrt_mul_div_sub P hN, abs_mul, abs_of_pos hsqrt]
  rw [div_lt_iff₀ hsqrt] at hlt
  linarith

/-! ### The master inequality with the coarsest net inside the class -/

open Classical in
/-- The Bernstein-type master inequality of the proof of **Theorems 2.14.36 and 2.14.37**
(p. 354), with the coarsest net consisting of restrictions `f(z)` of members `f ∈ F`: then on
the event `C = {z : ∀ f ∈ F, ℙ_N(f − ℙ_N f)² ≤ v₀}` the net elements themselves have variance
at most `v₀`, and with `u = τ a n'/N`,
`(1 − σ²/((1 − a)²τ²n')) Pⁿ(∃ f ∈ F, |ℙₙ f − P f| > τ)` is at most
`2 N₀ exp(−nu²b²/(2v₀ + 2ub/3)) + ∑_q 2 N_{q+1} N_q exp(−nu²η_q²/(2m(ε_{q+1}² + ε_q²)))
  + P^N(Cᶜ)`. The hypotheses are those of `one_sub_mul_measure_le_chaining_bernstein`, with the
additional net `hnet0` at level `0`. -/
theorem one_sub_mul_measure_le_chaining_bernstein_of_mem (P : Measure 𝒳)
    [IsProbabilityMeasure P] {F : Set (𝒳 → ℝ)} (hF : F.Countable) (hFm : ∀ f ∈ F, Measurable f)
    (hF01 : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) {σ2 : ℝ} (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    {n m : ℕ} (hn : 0 < n) (hm : 1 < m)
    {τ a b : ℝ} (hτ : 0 < τ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (η : ℕ → ℝ)
    (hη : ∀ q, 0 ≤ η q) (hbη : ∀ Q, b + ∑ q ∈ range Q, η q ≤ 1) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) {v₀ : ℝ} (hv₀ : 0 < v₀) (Nc : ℕ → ℝ)
    (hnet : ∀ (z : Fin (m * n) → 𝒳) (q : ℕ), ∃ T : Finset (Fin (m * n) → ℝ),
      (T.card : ℝ) ≤ Nc q ∧ ∀ f ∈ F, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2)
    (hnet0 : ∀ z : Fin (m * n) → 𝒳, ∃ T : Finset (Fin (m * n) → ℝ),
      (T.card : ℝ) ≤ Nc 0 ∧ (∀ g ∈ T, ∃ f ∈ F, g = fun i => f (z i)) ∧
        ∀ f ∈ F, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ (m * n : ℕ) * ε 0 ^ 2) :
    (1 - ENNReal.ofReal (σ2 / ((1 - a) ^ 2 * τ ^ 2 * ((m - 1) * n : ℕ)))) *
        (Measure.pi fun _ : Fin n => P)
          {x | ∃ f ∈ F, τ < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} ≤
      ENNReal.ofReal (2 * Nc 0 *
          exp (-(n * (τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) * b) ^ 2) /
            (2 * v₀ + 2 * (τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) * b) * 1 / 3)))
        + ∑' q, ENNReal.ofReal (2 * (Nc (q + 1) * Nc q) *
          exp (-(n * (τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) * η q) ^ 2) /
            (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2)))))
        + (Measure.pi fun _ : Fin (m * n) => P)
            {z | ∃ f ∈ F, v₀ < popVar (fun i => f (z i))} := by
  have hm0 : 0 < m := by omega
  have hN : 0 < m * n := Nat.mul_pos hm0 hn
  have hn' : 0 < (m - 1) * n := Nat.mul_pos (by omega) hn
  have hsum : n + (m - 1) * n = m * n := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hD := one_sub_mul_measure_le_lintegral_card P hsum hF hFm
    (fun f hf => memLp_two_of_unit (hFm f hf) (hF01 f hf)) hvar hn hn' hτ ha1
  refine hD.trans ?_
  set u := τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) with hu
  have hu0 : 0 ≤ u := by positivity
  set R := ENNReal.ofReal (2 * Nc 0 * exp (-(n * (u * b) ^ 2) / (2 * v₀ + 2 * (u * b) * 1 / 3)))
    + ∑' q, ENNReal.ofReal (2 * (Nc (q + 1) * Nc q) *
      exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))) with hR
  set C : Set (Fin (m * n) → 𝒳) := {z | ∃ f ∈ F, v₀ < popVar (fun i => f (z i))} with hC
  have hfac0 : ((m * n).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfact : ((m * n).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set Φ : (Fin (m * n) → 𝒳) → ℝ≥0∞ := fun z =>
    ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) => ∃ f ∈ F,
        u < |permSampleMean (fun i => f (z i)) (firstEmb hsum) σ -
          popMean (fun i => f (z i))|).card : ℝ≥0∞) / ((m * n).factorial : ℝ≥0∞) with hΦ
  -- on the good event
  have hgood : ∀ z, z ∉ C → Φ z ≤ R := by
    intro z hz
    simp only [hC, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hz
    simp only [hΦ]
    rw [ENNReal.div_le_iff hfac0 hfact, mul_comm R]
    choose T hTc hTf using hnet z
    obtain ⟨T0, hT0c, hT0F, hT0f⟩ := hnet0 z
    set G : Set (Fin (m * n) → ℝ) := (fun f : 𝒳 → ℝ => fun i => f (z i)) '' F with hG
    set pr : ℕ → (Fin (m * n) → ℝ) → Fin (m * n) → ℝ := fun q g =>
      if q = 0 then
        (if h : ∃ g' ∈ T0, ∑ i, (g i - g' i) ^ 2 ≤ (m * n : ℕ) * ε 0 ^ 2 then h.choose else g)
      else if h : ∃ g' ∈ T q, ∑ i, (g i - g' i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 then
        clipUnit h.choose else g with hpr
    have hGmem : ∀ q, ∀ g ∈ G, ∃ g' ∈ T q,
        ∑ i, (g i - g' i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 := by
      rintro q _ ⟨f, hf, rfl⟩
      exact hTf q f hf
    have hGmem0 : ∀ g ∈ G, ∃ g' ∈ T0, ∑ i, (g i - g' i) ^ 2 ≤ (m * n : ℕ) * ε 0 ^ 2 := by
      rintro _ ⟨f, hf, rfl⟩
      exact hT0f f hf
    have hG01 : ∀ g ∈ G, ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by
      rintro _ ⟨f, hf, rfl⟩ i
      exact hF01 f hf (z i)
    set T' : ℕ → Finset (Fin (m * n) → ℝ) := fun q =>
      if q = 0 then T0 else (T q).image clipUnit with hT'
    have hprd : ∀ q, ∀ g ∈ G, ∑ i, (g i - pr q g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 := by
      intro q g hg
      by_cases hq : q = 0
      · subst hq
        have h := hGmem0 g hg
        simp only [hpr, ↓reduceIte, h, ↓reduceDIte]
        exact h.choose_spec.2
      · have h := hGmem q g hg
        simp only [hpr, hq, ↓reduceIte, h, ↓reduceDIte]
        exact (sum_sq_sub_clipUnit_le g _ (hG01 g hg)).trans h.choose_spec.2
    have hprT : ∀ q, ∀ g ∈ G, pr q g ∈ T' q := by
      intro q g hg
      by_cases hq : q = 0
      · subst hq
        have h := hGmem0 g hg
        simp only [hpr, hT', ↓reduceIte, h, ↓reduceDIte]
        exact h.choose_spec.1
      · have h := hGmem q g hg
        simp only [hpr, hT', hq, ↓reduceIte, h, ↓reduceDIte]
        exact Finset.mem_image_of_mem _ h.choose_spec.1
    have hT'0 : ∀ g ∈ T' 0, ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by
      intro g hg i
      simp only [hT', ↓reduceIte] at hg
      obtain ⟨f, hf, rfl⟩ := hT0F g hg
      exact hF01 f hf (z i)
    have hT'0v : ∀ g ∈ T' 0, popVar g ≤ v₀ := by
      intro g hg
      simp only [hT', ↓reduceIte] at hg
      obtain ⟨f, hf, rfl⟩ := hT0F g hg
      exact hz f hf
    have hcard : ∀ q, ((T' q).card : ℝ) ≤ Nc q := by
      intro q
      by_cases hq : q = 0
      · subst hq; simp only [hT', ↓reduceIte]; exact hT0c
      · simp only [hT', hq, ↓reduceIte]
        exact (by exact_mod_cast Finset.card_image_le :
          (((T q).image clipUnit).card : ℝ) ≤ (T q).card).trans (hTc q)
    have hch := card_exists_lt_abs_le_chaining_bernstein hm0 hn (firstEmb hsum) G T' pr hprT
      ε hε hprd hT'0 hv₀ hT'0v hb η hη hbη hu0
    have hset : (univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        ∃ g ∈ G, u < |permSampleMean g (firstEmb hsum) σ - popMean g|) =
        univ.filter fun σ : Equiv.Perm (Fin (m * n)) => ∃ f ∈ F,
          u < |permSampleMean (fun i => f (z i)) (firstEmb hsum) σ -
            popMean (fun i => f (z i))| := by
      ext σ; simp [hG]
    rw [hset] at hch
    refine hch.trans (mul_le_mul_right ?_ _)
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.tsum_le_tsum fun q =>
      ENNReal.ofReal_le_ofReal ?_)
    · have := hcard 0
      have he := (exp_pos (-(n * (u * b) ^ 2) / (2 * v₀ + 2 * (u * b) * 1 / 3))).le
      nlinarith
    · have he := (exp_pos (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))).le
      have h1 := hcard (q + 1)
      have h2 := hcard q
      have h3 : ((T' (q + 1)).card : ℝ) * (T' q).card ≤ Nc (q + 1) * Nc q :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
      nlinarith [mul_le_mul_of_nonneg_right h3 he]
  -- everywhere
  have hle1 : ∀ z, Φ z ≤ 1 := by
    intro z
    simp only [hΦ]
    rw [ENNReal.div_le_iff hfac0 hfact, one_mul]
    have : (univ.filter fun σ : Equiv.Perm (Fin (m * n)) => ∃ f ∈ F,
        u < |permSampleMean (fun i => f (z i)) (firstEmb hsum) σ -
          popMean (fun i => f (z i))|).card ≤ (m * n).factorial := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast this
  set μN := Measure.pi fun _ : Fin (m * n) => P
  set M := toMeasurable μN C with hM
  have hpt : ∀ z, Φ z ≤ R + M.indicator 1 z := by
    intro z
    by_cases hz : z ∈ C
    · have hzM : z ∈ M := subset_toMeasurable μN C hz
      rw [Set.indicator_of_mem hzM, Pi.one_apply]
      exact (hle1 z).trans le_add_self
    · exact (hgood z hz).trans le_self_add
  calc ∫⁻ z, Φ z ∂μN ≤ ∫⁻ z, (R + M.indicator 1 z) ∂μN := lintegral_mono hpt
    _ = R + μN C := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one (measurableSet_toMeasurable μN C), measure_toMeasurable]

/-! ### Arithmetic for Theorem 2.14.36 -/

/-- From `(3/4) μ ≤ X` to `μ ≤ (4/3) X`. -/
theorem le_ofReal_of_three_quarters_mul_le {μ : ℝ≥0∞} {X : ℝ}
    (h : ENNReal.ofReal (3 / 4) * μ ≤ ENNReal.ofReal X) : μ ≤ ENNReal.ofReal (4 / 3 * X) := by
  have : μ = ENNReal.ofReal (4 / 3) * (ENNReal.ofReal (3 / 4) * μ) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [this]
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]

/-- The Devroye factor for the tuning constants of Theorem 2.14.36:
`σ²/((1 − a)²τ²n') ≤ 1/4` with `τ = 2σy/√n`. -/
theorem bern_devroye_le {y σ : ℝ} (hy : 2 ≤ y) (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) :
    σ ^ 2 / ((1 - tailA y) ^ 2 * (2 * σ * y / √n) ^ 2 * (((tailM y - 1) * n : ℕ) : ℝ)) ≤
      1 / 4 := by
  have h := tail_devroye_le hy hn
  have hσ' := hσ.ne'
  have e : (1 - tailA y) ^ 2 * (2 * σ * y / √n) ^ 2 * (((tailM y - 1) * n : ℕ) : ℝ) =
      (4 * σ ^ 2) * ((1 - tailA y) ^ 2 * (y / √n) ^ 2 * (((tailM y - 1) * n : ℕ) : ℝ)) := by
    ring
  rw [e, div_mul_eq_div_div, show σ ^ 2 / (4 * σ ^ 2) = 1 / 4 by field_simp]
  exact h

/-- `u b ≤ τ` for the tuning constants: `2σ · tailU y n · a ≤ 2σy/√n`. -/
private theorem two_mul_tailU_mul_le {y σ : ℝ} (hy : 2 ≤ y) (hσ : 0 < σ) (n : ℕ) :
    0 ≤ 2 * σ * tailU y n * tailA y ∧ 2 * σ * tailU y n * tailA y ≤ 2 * σ * y / √n := by
  have hA := tailA_bounds hy
  have ha0 : 0 ≤ tailA y := by linarith
  set r := (((tailM y - 1) * n : ℕ) : ℝ) / ((tailM y * n : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact div_le_one_of_le₀ (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
      (Nat.cast_nonneg _)
  have e : 2 * σ * tailU y n * tailA y = 2 * σ * y / √n * (tailA y * r * tailA y) := by
    unfold tailU; rw [hr]; ring
  have hp : tailA y * r * tailA y ≤ 1 := by
    have h1 : tailA y * r ≤ 1 := by nlinarith
    have h2 : 0 ≤ tailA y * r := by positivity
    nlinarith
  have hy0 : 0 ≤ 2 * σ * y / √n := by
    have : 0 ≤ y := by linarith
    positivity
  rw [e]
  exact ⟨by positivity, mul_le_of_le_one_right hy0 hp⟩

/-- The Bernstein exponent for the tuning constants of Theorem 2.14.36: with `u = 2σ tailU y n`,
`b = a = 1 − y^{−2}` and `v₀ = σ² + 3/√n`, the exponent `nu²b²/(2v₀ + 2ub/3)` is at least
`(1/2)(2σy)²/(σ² + (3 + 2σy)/√n) − 12`. -/
theorem bern_poly_exponent_le {y σ : ℝ} (hy : 3 ≤ y) (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    {U ρ : ℝ} (hU : U = 2 * σ * tailU y n) (hρ : ρ = 1 / √n) :
    -(n * (U * tailA y) ^ 2) / (2 * (σ ^ 2 + 3 * ρ) + 2 * (U * tailA y) * 1 / 3) ≤
      12 + -(1 / 2 * (2 * σ * y) ^ 2 / (σ ^ 2 + (3 + 2 * σ * y) / √n)) := by
  have hy2 : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hnu := n_mul_tailU_sq hy0 hn
  have hH := tail_hoeffding_exponent_ge hy2 (tail_rho_bounds hy2).1
  have ha : tailA y = 1 - 1 / y ^ 2 := rfl
  obtain ⟨hUb0, hUb⟩ := two_mul_tailU_mul_le hy2 hσ n
  rw [← hU] at hUb0 hUb
  set a := tailA y
  set ρm := ((tailM y : ℝ) - 1) / tailM y
  set Num := (n : ℝ) * (U * a) ^ 2 with hNum
  have hNum' : Num = 4 * σ ^ 2 * (y ^ 2 * a ^ 4 * ρm ^ 2) := by
    rw [hNum, hU, show (n : ℝ) * (2 * σ * tailU y n * a) ^ 2 =
      4 * σ ^ 2 * ((n : ℝ) * tailU y n ^ 2) * a ^ 2 by ring, hnu]
    ring
  have hlow : 4 * σ ^ 2 * (y ^ 2 - 6) ≤ Num := by
    rw [hNum']
    have : y ^ 2 - 6 ≤ y ^ 2 * a ^ 4 * ρm ^ 2 := by rw [ha]; nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hlow0 : 0 ≤ 4 * σ ^ 2 * (y ^ 2 - 6) := by
    have : 9 ≤ y ^ 2 := by nlinarith
    have : 0 ≤ y ^ 2 - 6 := by linarith
    positivity
  set w := 1 / √(n : ℝ) with hw
  have hw0 : 0 < w := by positivity
  set D := 2 * (σ ^ 2 + 3 * ρ) + 2 * (U * a) * 1 / 3 with hD
  set DT := 2 * (σ ^ 2 + (3 + 2 * σ * y) / √n) with hDT
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hD0 : 0 < D := by rw [hD, hρ]; positivity
  have hDDT : D ≤ DT := by
    have e1 : (3 + 2 * σ * y) / √(n : ℝ) = 3 * w + 2 * σ * y / √n := by rw [hw]; ring
    rw [hD, hDT, hρ, e1]
    linarith
  have hDT2 : 2 * σ ^ 2 ≤ DT := by
    rw [hDT]
    have : 0 ≤ (3 + 2 * σ * y) / √(n : ℝ) := by positivity
    linarith
  have h1 : 4 * σ ^ 2 * (y ^ 2 - 6) / DT ≤ Num / D :=
    div_le_div₀ (hlow0.trans hlow) hlow hD0 hDDT
  have h2 : 24 * σ ^ 2 / DT ≤ 12 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have e2 : 1 / 2 * (2 * σ * y) ^ 2 / (σ ^ 2 + (3 + 2 * σ * y) / √n) =
      (2 * σ * y) ^ 2 / DT := by rw [hDT, one_div_mul_eq_div, div_div]
  have e3 : 4 * σ ^ 2 * (y ^ 2 - 6) / DT = (2 * σ * y) ^ 2 / DT - 24 * σ ^ 2 / DT := by ring
  rw [neg_div, e2]
  linarith

/-- The series of link terms for the tuning constants of Theorem 2.14.36: with nets of size
`(K/(σ tailEps))^V` at radii `2σ tailEps` and `u = 2σ tailU y n`, the series is at most
`σ^{−2V} 4 · 2^V e^{−2y²}`. -/
theorem bern_poly_series_le {y σ κ K V : ℝ} (hy : 2 ≤ y) (hσ : 0 < σ) (hK : 0 < K)
    (hV : 0 ≤ V) (hκ : 0 ≤ κ) (hLM : 320 * tailConstM K V κ ≤ y ^ κ) {n : ℕ} (hn : 0 < n)
    {U : ℝ} (hU : U = 2 * σ * tailU y n) :
    ∑' q, ENNReal.ofReal (2 * ((K / (σ * tailEps y κ (q + 1))) ^ V *
        (K / (σ * tailEps y κ q)) ^ V) *
        exp (-(n * (U * tailEta y q) ^ 2) /
          (tailM y * (2 * ((2 * (σ * tailEps y κ (q + 1))) ^ 2 +
            (2 * (σ * tailEps y κ q)) ^ 2))))) ≤
      ENNReal.ofReal (((1 / σ) ^ V) ^ 2 * (4 * (2 : ℝ) ^ V * exp (-(2 * y ^ 2)))) := by
  have hy0 : 0 < y := by linarith
  set c := ((1 / σ) ^ V) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ q : ℕ, 2 * ((K / (σ * tailEps y κ (q + 1))) ^ V *
        (K / (σ * tailEps y κ q)) ^ V) *
        exp (-(n * (U * tailEta y q) ^ 2) /
          (tailM y * (2 * ((2 * (σ * tailEps y κ (q + 1))) ^ 2 +
            (2 * (σ * tailEps y κ q)) ^ 2)))) =
      c * (2 * ((K / tailEps y κ (q + 1)) ^ V * (K / tailEps y κ q) ^ V) *
        exp (-(n * (tailU y n * tailEta y q) ^ 2) /
          (tailM y * (2 * (tailEps y κ (q + 1) ^ 2 + tailEps y κ q ^ 2))))) := by
    intro q
    have hdiv : ∀ e : ℝ, 0 < e → (K / (σ * e)) ^ V = (1 / σ) ^ V * (K / e) ^ V := by
      intro e he
      rw [show K / (σ * e) = (1 / σ) * (K / e) by field_simp]
      exact Real.mul_rpow (by positivity) (by positivity)
    rw [hdiv _ (tailEps_pos hy0 _), hdiv _ (tailEps_pos hy0 _)]
    have h4 : (4 * σ ^ 2) ≠ 0 := by positivity
    have eN : (n : ℝ) * (U * tailEta y q) ^ 2 =
        (4 * σ ^ 2) * ((n : ℝ) * (tailU y n * tailEta y q) ^ 2) := by rw [hU]; ring
    have eD : (tailM y : ℝ) * (2 * ((2 * (σ * tailEps y κ (q + 1))) ^ 2 +
        (2 * (σ * tailEps y κ q)) ^ 2)) = (4 * σ ^ 2) *
          ((tailM y : ℝ) * (2 * (tailEps y κ (q + 1) ^ 2 + tailEps y κ q ^ 2))) := by ring
    rw [neg_div, neg_div, eN, eD, mul_div_mul_left _ _ h4, hc]
    ring
  simp_rw [key]
  simp_rw [ENNReal.ofReal_mul hc0]
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact tail_series_le hy hK hV hκ hLM hn

/-! ### Theorem 2.14.36 -/

universe u

/-- **Theorem 2.14.36** (p. 348): for `K > 0`, `V ≥ 0` and `δ > 0` there is a constant `C`
(depending on `K`, `V`, `δ` only) such that for every probability space `(𝒳, P)`, every class
`F` of measurable functions `f : 𝒳 → [0, 1]` that is pointwise separable (through some
countable `G ⊆ F`) and has polynomial empirical covering numbers `(K/ε)^V`
(`HasPolyEmpiricalCovering`, the case `Q = ℙ_N` of (2.14.25)), every `0 < σ ≤ 1` with
`σ_F² = sup_{f ∈ F} Var_P f ≤ σ²`, every `n ≥ 1` and every `t > 0`,
`P(‖𝔾ₙ‖_F > t) ≤ C (1/σ)^{2V} (1 ∨ t/σ)^{3V + δ} exp(−(1/2) t²/(σ² + (3 + t)/√n))`.
The proof uses tuning constants different from the book's (see the module docstring), for which
the factor of Lemma 2.14.41 is at least `3/4`. -/
theorem measure_lt_iSup_abs_empProc_le_polyCovering_bernstein {K V δ : ℝ} (hK : 0 < K)
    (hV : 0 ≤ V) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
      [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
      (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      HasPolyEmpiricalCovering F K V → ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      (∀ f ∈ F, variance f P ≤ σ ^ 2) → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * (1 / σ) ^ (2 * V) * max 1 (t / σ) ^ (3 * V + δ) *
          exp (-(1 / 2 * t ^ 2 / (σ ^ 2 + (3 + t) / √n)))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := measure_lt_iSup_abs_empProc_le_polyCovering.{u} hK hV hδ
  obtain ⟨C₂, hC₂, h₂⟩ :=
    measure_lt_iSup_abs_empProc_le_polyCovering.{u} (by positivity : 0 < 2 * K) hV hδ
  set κ := δ / (V + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκδ : κ * V ≤ δ := by
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  set M := tailConstM K V κ with hM
  have hM1 : 1 ≤ M := one_le_tailConstM hV hκ0.le
  set y0 := max (max 3 (1 / K + 1)) ((320 * M) ^ κ⁻¹) with hy0
  set p := 3 * V + δ with hp
  have hp0 : 0 ≤ p := by positivity
  set B := 2 * exp 12 * K ^ V + 4 * 2 ^ V + C₁ + C₂ with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (4 / 3 * B) (exp (2 * y0 ^ 2)), lt_max_of_lt_right (exp_pos _), ?_⟩
  intro 𝒳 _ P _ F G hFG hFm hF01 hcov σ hσ hσ1 hvar n hn t ht
  have hCB : 4 / 3 * B ≤ max (4 / 3 * B) (exp (2 * y0 ^ 2)) := le_max_left _ _
  have hCe : exp (2 * y0 ^ 2) ≤ max (4 / 3 * B) (exp (2 * y0 ^ 2)) := le_max_right _ _
  set C := max (4 / 3 * B) (exp (2 * y0 ^ 2))
  obtain ⟨y, rfl⟩ : ∃ y, t = 2 * σ * y := ⟨t / (2 * σ), by field_simp⟩
  have hy : 0 < y := by
    by_contra h; push Not at h
    have : 2 * σ * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hx : 2 * σ * y / σ = 2 * y := by field_simp
  rw [hx]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  set T := 1 / 2 * (2 * σ * y) ^ 2 / (σ ^ 2 + (3 + 2 * σ * y) / √n) with hT
  have hTle : T ≤ 2 * y ^ 2 := by
    have hA : σ ^ 2 ≤ σ ^ 2 + (3 + 2 * σ * y) / √n := by
      have : 0 ≤ (3 + 2 * σ * y) / √(n : ℝ) := by positivity
      linarith
    calc T ≤ 1 / 2 * (2 * σ * y) ^ 2 / σ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hA
      _ = 2 * y ^ 2 := by field_simp
  have hσV : 1 ≤ (1 / σ) ^ (2 * V) :=
    Real.one_le_rpow (by rw [le_div_iff₀ hσ]; linarith) (by positivity)
  have hE0 : 0 < exp (-T) := exp_pos _
  by_cases hsmall : y < y0
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ max 1 (2 * y) ^ p := Real.one_le_rpow (le_max_left _ _) hp0
    have h2 : 1 ≤ exp (2 * y0 ^ 2) * exp (-T) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have : y ^ 2 ≤ y0 ^ 2 := pow_le_pow_left₀ hy.le hsmall.le 2
      linarith
    have hC0 : 0 ≤ C := (exp_pos _).le.trans hCe
    calc (1 : ℝ) ≤ exp (2 * y0 ^ 2) * exp (-T) := h2
      _ ≤ C * exp (-T) := by gcongr
      _ = C * 1 * 1 * exp (-T) := by ring
      _ ≤ C * (1 / σ) ^ (2 * V) * max 1 (2 * y) ^ p * exp (-T) := by gcongr
  push Not at hsmall
  have hy3 : 3 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
  have hy2 : 2 ≤ y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hyK : 1 / K + 1 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
  have hLM : 320 * M ≤ y ^ κ :=
    tail_le_rpow hκ0 (by positivity) (le_trans (le_max_right _ _) hsmall)
  have hmx : max 1 (2 * y) = 2 * y := max_eq_right (by linarith)
  rw [hmx]
  have hsep := measure_lt_iSup_abs_empProc_le_of_pointwiseSeparable P hFG
    (fun f hf => memLp_two_of_unit (hFm f hf) (hF01 f hf)) hn ht.le
  -- the countable class
  obtain ⟨hGF, hGc, -⟩ := hFG
  have hGm : ∀ g ∈ G, Measurable g := fun g hg => hFm g (hGF hg)
  have hG01 : ∀ g ∈ G, ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun g hg => hF01 g (hGF hg)
  have hGvar : ∀ g ∈ G, variance g P ≤ σ ^ 2 := fun g hg => hvar g (hGF hg)
  have hGcov : HasPolyEmpiricalCovering G K V := fun N z ε h1 h2 => by
    obtain ⟨T, hT, hTf⟩ := hcov N z ε h1 h2
    exact ⟨T, hT, fun f hf => hTf f (hGF hf)⟩
  -- tuning constants
  set m := tailM y with hmdef
  have hm1 : 1 < m := one_lt_tailM hy
  obtain ⟨hmlo, hmhi⟩ := tailM_bounds hy2
  have hN : 0 < m * n := Nat.mul_pos (by omega) hn
  have hA := tailA_bounds hy2
  set ε : ℕ → ℝ := fun q => 2 * (σ * tailEps y κ q) with hεdef
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := ((tendsto_tailEps y κ).const_mul σ).const_mul 2
    simpa only [mul_zero] using this
  set Nc : ℕ → ℝ := fun q => (K / (σ * tailEps y κ q)) ^ V with hNcdef
  have hrad : ∀ q, 0 < σ * tailEps y κ q ∧ σ * tailEps y κ q < K := by
    intro q
    have he := tailEps_pos (κ := κ) hy q
    have hlt := tailEps_lt hy1 hκ0.le hK hyK q
    refine ⟨by positivity, ?_⟩
    calc σ * tailEps y κ q ≤ 1 * tailEps y κ q := by gcongr
      _ < K := by linarith
  have hnet : ∀ (z : Fin (m * n) → 𝒳) (q : ℕ), ∃ T : Finset (Fin (m * n) → ℝ),
      (T.card : ℝ) ≤ Nc q ∧ ∀ f ∈ G, ∃ g ∈ T,
        ∑ i, (f (z i) - g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 := by
    intro z q
    obtain ⟨T, hTc, hTf⟩ := hGcov (m * n) z _ (hrad q).1 (hrad q).2
    refine ⟨T, hTc, fun f hf => ?_⟩
    obtain ⟨g, hg, hfg⟩ := hTf f hf
    refine ⟨g, hg, hfg.trans ?_⟩
    have : (σ * tailEps y κ q) ^ 2 ≤ ε q ^ 2 := by
      simp only [hεdef]
      have := (hrad q).1
      nlinarith
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hnet0 : ∀ z : Fin (m * n) → 𝒳, ∃ T : Finset (Fin (m * n) → ℝ),
      (T.card : ℝ) ≤ Nc 0 ∧ (∀ g ∈ T, ∃ f ∈ G, g = fun i => f (z i)) ∧
        ∀ f ∈ G, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ (m * n : ℕ) * ε 0 ^ 2 := by
    intro z
    obtain ⟨T, hTc, hTf⟩ := hGcov (m * n) z _ (hrad 0).1 (hrad 0).2
    obtain ⟨T₀, hT₀c, hT₀F, hT₀f⟩ := exists_net_subset_restrict hTf
    exact ⟨T₀, (by exact_mod_cast hT₀c : (T₀.card : ℝ) ≤ T.card).trans hTc, hT₀F, hT₀f⟩
  set ρ := √(m : ℝ) / √((m * n : ℕ) : ℝ) with hρdef
  have hρ : ρ = 1 / √n := by
    have hm0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m))
    rw [hρdef, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hv₀ : 0 < σ ^ 2 + 3 * ρ := by positivity
  have hmaster := one_sub_mul_measure_le_chaining_bernstein_of_mem P hGc hGm hG01 hGvar hn hm1
    (by positivity : 0 < 2 * σ * y / √n) (by linarith : (0 : ℝ) ≤ tailA y) hA.2
    (by linarith : (0 : ℝ) ≤ tailA y) (tailEta y) (fun q => by unfold tailEta; positivity)
    (tailA_add_sum_tailEta_le hy2) ε hε hv₀ Nc hnet hnet0
  -- the three pieces
  set S := (1 / σ) ^ (2 * V) with hS
  set X := (2 * y) ^ p with hX
  set E := exp (-T) with hE
  have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith) hp0
  have hS0 : 0 ≤ S := by positivity
  have hU : 2 * σ * y / √n * tailA y * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) =
      2 * σ * tailU y n := by rw [hmdef]; unfold tailU; ring
  have hσVS : (1 / σ) ^ V ≤ S :=
    Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hσ]; linarith) (by linarith)
  have hyX : y ^ p ≤ X := Real.rpow_le_rpow (by linarith) (by linarith) hp0
  have hey : exp (-(2 * y ^ 2)) ≤ E := Real.exp_le_exp.2 (by linarith)
  -- the Hoeffding–Bernstein term
  have hBern : 2 * Nc 0 * exp (-(n * (2 * σ * y / √n * tailA y *
      (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) * tailA y) ^ 2) /
        (2 * (σ ^ 2 + 3 * ρ) + 2 * (2 * σ * y / √n * tailA y *
          (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) * tailA y) * 1 / 3)) ≤
      2 * exp 12 * K ^ V * S * X * E := by
    have harg := bern_poly_exponent_le hy3 hσ hn hU hρ
    have hNc : Nc 0 ≤ K ^ V * X * S := by
      simp only [hNcdef]
      rw [show K / (σ * tailEps y κ 0) = (1 / σ) * (K / tailEps y κ 0) by field_simp,
        Real.mul_rpow (by positivity) (by have := tailEps_pos (κ := κ) hy 0; positivity),
        rpow_div_tailEps hy hK 0, pow_zero, mul_one]
      have h1 := tail_rpow_le hy1 hK hκδ
      have h2 : (K * y ^ 3 * y ^ κ) ^ V ≤ K ^ V * X :=
        h1.trans (mul_le_mul_of_nonneg_left hyX (by positivity))
      have h3 : 0 ≤ (K * y ^ 3 * y ^ κ) ^ V := by positivity
      calc (1 / σ) ^ V * (K * y ^ 3 * y ^ κ) ^ V ≤ S * (K ^ V * X) :=
            mul_le_mul hσVS h2 h3 hS0
        _ = K ^ V * X * S := by ring
    have hNc0 : 0 ≤ Nc 0 :=
      Real.rpow_nonneg (by have := tailEps_pos (κ := κ) hy 0; positivity) _
    calc _ ≤ 2 * Nc 0 * exp (12 + -T) := by gcongr
      _ = 2 * Nc 0 * exp 12 * E := by rw [Real.exp_add]; ring
      _ ≤ 2 * (K ^ V * X * S) * exp 12 * E := by gcongr
      _ = 2 * exp 12 * K ^ V * S * X * E := by ring
  -- the chaining series
  have hSer := bern_poly_series_le hy2 hσ hK hV hκ0.le hLM hn hU
  have hSer' : ((1 / σ) ^ V) ^ 2 * (4 * (2 : ℝ) ^ V * exp (-(2 * y ^ 2))) ≤
      4 * 2 ^ V * S * X * E := by
    have e : ((1 / σ) ^ V) ^ 2 = S := by
      rw [hS, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
    rw [e]
    have : 0 ≤ 4 * (2 : ℝ) ^ V * S := by positivity
    calc S * (4 * 2 ^ V * exp (-(2 * y ^ 2))) = 4 * 2 ^ V * S * exp (-(2 * y ^ 2)) := by ring
      _ ≤ 4 * 2 ^ V * S * (X * E) := by
          gcongr
          calc exp (-(2 * y ^ 2)) ≤ 1 * E := by rw [one_mul]; exact hey
            _ ≤ X * E := by gcongr
      _ = 4 * 2 ^ V * S * X * E := by ring
  -- the event `Cᶜ`
  set H := (fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' G with hH
  have hHm : ∀ f ∈ H, Measurable f := by
    rintro _ ⟨f, hf, rfl⟩; exact (hGm f hf).pow_const 2
  have hH01 : ∀ f ∈ H, ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    rintro _ ⟨f, hf, rfl⟩ x
    exact ⟨by positivity, pow_le_one₀ (hG01 f hf x).1 (hG01 f hf x).2⟩
  have hsepH : IsPointwiseSeparable P H H :=
    isPointwiseSeparable_of_forall subset_rfl (hGc.image _)
      fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun z => tendsto_const_nhds⟩
  have hsepG : IsPointwiseSeparable P G G :=
    isPointwiseSeparable_of_forall subset_rfl hGc
      fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun z => tendsto_const_nhds⟩
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m))
  have hCreal : ∀ C' : ℝ, 0 < C' →
      C' * max 1 √(m : ℝ) ^ p * exp (-(2 * √(m : ℝ) ^ 2)) ≤ C' * S * X * E := by
    intro C' hC'
    have hmax : max 1 √(m : ℝ) ≤ 2 * y := by
      refine max_le (by linarith) ?_
      have e : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
      have hy2' : 0 ≤ y ^ 2 := sq_nonneg y
      calc √(m : ℝ) ≤ √((2 * y) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * y := Real.sqrt_sq (by linarith)
    have h1 : max 1 √(m : ℝ) ^ p ≤ X := Real.rpow_le_rpow (by positivity) hmax hp0
    have h2 : exp (-(2 * √(m : ℝ) ^ 2)) ≤ E := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact (Real.exp_le_exp.2 (by linarith)).trans hey
    calc C' * max 1 √(m : ℝ) ^ p * exp (-(2 * √(m : ℝ) ^ 2)) ≤ C' * X * E := by gcongr
      _ = C' * 1 * X * E := by ring
      _ ≤ C' * S * X * E := by gcongr
  have hCc : (Measure.pi fun _ : Fin (m * n) => P)
      {z | ∃ f ∈ G, σ ^ 2 + 3 * ρ < popVar (fun i => f (z i))} ≤
      ENNReal.ofReal (C₂ * S * X * E) + ENNReal.ofReal (C₁ * S * X * E) := by
    refine (measure_exists_popVar_gt_le_three P hGm hG01 hGvar).trans (add_le_add ?_ ?_)
    · refine (measure_exists_lt_abs_le_measure_lt_iSup P hHm hH01 hN √(m : ℝ)).trans ?_
      refine (h₂ P H H hsepH hHm hH01 (hasPolyEmpiricalCovering_sq hG01 hGcov) (m * n) hN
        √(m : ℝ) hsm).trans (ENNReal.ofReal_le_ofReal (hCreal C₂ hC₂))
    · refine (measure_exists_lt_abs_le_measure_lt_iSup P hGm hG01 hN √(m : ℝ)).trans ?_
      refine (h₁ P G G hsepG hGm hG01 hGcov (m * n) hN √(m : ℝ) hsm).trans
        (ENNReal.ofReal_le_ofReal (hCreal C₁ hC₁))
  -- assembly
  have h34 : ENNReal.ofReal (3 / 4) * (Measure.pi fun _ : Fin n => P)
      {x | ∃ f ∈ G, 2 * σ * y / √n < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} ≤
      ENNReal.ofReal (B * S * X * E) := by
    refine le_trans ?_ (hmaster.trans ?_)
    · gcongr
      rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, ENNReal.ofReal_sub _ (by norm_num),
        ENNReal.ofReal_one]
      exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (bern_devroye_le hy2 hσ hn)) 1
    · refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hBern)
        (hSer.trans (ENNReal.ofReal_le_ofReal hSer'))) hCc).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hB]; ring
  refine hsep.trans ((le_ofReal_of_three_quarters_mul_le h34).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have : 0 ≤ S * X * E := by positivity
  calc 4 / 3 * (B * S * X * E) = 4 / 3 * B * (S * X * E) := by ring
    _ ≤ C * (S * X * E) := by gcongr
    _ = C * S * X * E := by ring

/-- Non-vacuity of **Theorem 2.14.36**: for a single measurable function `f : 𝒳 → [0, 1]`
(`K = 1`, `V = 0`, `δ = 1`) and any `0 < σ ≤ 1` with `Var_P f ≤ σ²` (for instance `σ = 1/2`,
by `variance_le_quarter`), `P(|𝔾ₙ f| > t) ≤ C (1 ∨ t/σ) exp(−(1/2)t²/(σ² + (3 + t)/√n))`, which
tends to `0` as `t → ∞` for fixed `n`. The class is a single function with `V = 0`, so
polynomial covering numbers and chaining with `V > 0` are not exercised by this example. -/
example {𝒳 : Type} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → variance f P ≤ σ ^ 2 →
      ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P)
          {y | t < ⨆ g : ({f} : Set (𝒳 → ℝ)), |empProc P (g : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * (1 / σ) ^ (2 * (0 : ℝ)) * max 1 (t / σ) ^ (3 * (0 : ℝ) + 1) *
          exp (-(1 / 2 * t ^ 2 / (σ ^ 2 + (3 + t) / √n)))) := by
  obtain ⟨C, hC, h⟩ := measure_lt_iSup_abs_empProc_le_polyCovering_bernstein (K := 1) (V := 0)
    (δ := 1) one_pos le_rfl one_pos
  refine ⟨C, hC, fun σ hσ hσ1 hvar n hn t ht => h P {f} {f} ?_ (by simpa using hf)
    (by simpa using hb) (hasPolyEmpiricalCovering_singleton f) σ hσ hσ1
    (by simpa using hvar) n hn t ht⟩
  exact isPointwiseSeparable_of_forall subset_rfl (Set.countable_singleton f)
    fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun z => tendsto_const_nhds⟩

/-- The hypothesis `Var_P f ≤ σ²` of the non-vacuity example holds with `σ = 1/2` for every
measurable `f : 𝒳 → [0, 1]`. -/
example {𝒳 : Type} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    variance f P ≤ (1 / 2 : ℝ) ^ 2 := by
  have := variance_le_quarter (P := P) hf hb
  norm_num at this ⊢; linarith

end EmpiricalProcess.SamplingWithoutReplacement
