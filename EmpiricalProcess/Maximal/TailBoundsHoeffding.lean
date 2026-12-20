/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.SamplingSymmetrization
import EmpiricalProcess.Donsker.Reduction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hoeffding-type tail bounds for `‖𝔾ₙ‖_F` under polynomial uniform entropy

van der Vaart and Wellner (2023), §2.14.6, **Theorem 2.14.28** (printed p. 346) in the form the
book proves (p. 350 and pp. 352–353): for a pointwise separable class `F` of measurable functions
`f : 𝒳 → [0, 1]` with polynomial `L₂` covering numbers (2.14.25),
`P(‖𝔾ₙ‖_F > t) ≤ C (1 ∨ t)^{3V + δ} e^{−2t²}` for every `δ > 0` and `t > 0`, with `C` depending
on `K`, `V` and `δ` only.

## Main results

* `HasPolyEmpiricalCovering`: (2.14.25) for the empirical measures `ℙ_N` of finite populations,
  with centers anywhere in `ℝ^N` (the only covering numbers the proof uses).
* `one_sub_mul_measure_le_chaining`: the master inequality of the proof (Lemma 2.14.41 with
  (2.14.43) and (2.14.44)) for countable classes, with arbitrary tuning constants.
* `measure_lt_iSup_abs_empProc_le_polyCovering`: **Theorem 2.14.28** with the power `3V + δ`.

## Deviations from the book

* The book states Theorem 2.14.28 with the power `V` of `t` and refers to Talagrand (1994) for
  its proof; it proves (p. 350) the power `3V + δ`, under (2.14.25). This file proves the latter.
  Condition (2.14.26) (bracketing) is not treated.
* (2.14.25) is needed only for the empirical measures of finite populations, with arbitrary
  centers; `K > 0` and `V ≥ 0` replace `K ≥ 1` and `V ≥ 1`.
* The tuning constants are the library's own: `m = ⌈t²⌉ + 1`, `a = b = 1 − t^{−2}`,
  geometric nets `ε_q = t^{−3−κ} 2^{−q}` with `κ = δ/(V + 1)`, and weights
  `η_q = t^{−2} (1/4)(3/4)^q`, in place of the book's polynomial choices; the series is summed
  as a geometric series rather than by Problem 2.14.3.
* Book note (p. 353): "The quotient `n'/n = 1 − 1/m`" should read `n'/N = 1 − 1/m`, since
  `n' = N − n = (m − 1)n` (p. 351) and `N = mn`.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Polynomial `L₂(ℙ_N)` covering numbers of a class at every finite population
(condition (2.14.25), p. 346, for the empirical measures `Q = ℙ_N`): for every `N`, every
population `z : Fin N → 𝒳` and every `0 < ε < K` there is a set of at most `(K/ε)^V` vectors
`g ∈ ℝ^N` such that every `f ∈ F` satisfies `ℙ_N(f − g)² ≤ ε²` for one of them. -/
def HasPolyEmpiricalCovering (F : Set (𝒳 → ℝ)) (K V : ℝ) : Prop :=
  ∀ (N : ℕ) (z : Fin N → 𝒳) (ε : ℝ), 0 < ε → ε < K →
    ∃ T : Finset (Fin N → ℝ), (T.card : ℝ) ≤ (K / ε) ^ V ∧
      ∀ f ∈ F, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ N * ε ^ 2

/-- Truncation of a vector to `[0, 1]`. -/
def clipUnit {N : ℕ} (g : Fin N → ℝ) : Fin N → ℝ := fun i => max 0 (min 1 (g i))

theorem clipUnit_mem {N : ℕ} (g : Fin N → ℝ) (i : Fin N) :
    0 ≤ clipUnit g i ∧ clipUnit g i ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem sq_sub_clip_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - max 0 (min 1 y)) ^ 2 ≤ (x - y) ^ 2 := by
  rcases le_total y 1 with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total 0 y with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0]; nlinarith
  · rw [min_eq_left h1, max_eq_right zero_le_one]; nlinarith

theorem sum_sq_sub_clipUnit_le {N : ℕ} (c g : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    ∑ i, (c i - clipUnit g i) ^ 2 ≤ ∑ i, (c i - g i) ^ 2 :=
  Finset.sum_le_sum fun i _ => sq_sub_clip_le (hc i).1 (hc i).2

/-- The variance of a `[0, 1]`-valued measurable function is at most `1/4`. -/
theorem variance_le_quarter {P : Measure 𝒳} [IsProbabilityMeasure P] {f : 𝒳 → ℝ}
    (hf : Measurable f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : variance f P ≤ 1 / 4 := by
  have := variance_le_sq_of_bounded (μ := P) (a := 0) (b := 1)
    (ae_of_all _ fun x => ⟨(h01 x).1, (h01 x).2⟩) hf.aemeasurable
  norm_num at this ⊢; linarith

theorem memLp_two_of_unit {P : Measure 𝒳} [IsProbabilityMeasure P] {f : 𝒳 → ℝ}
    (hf : Measurable f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : MemLp f 2 P :=
  MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h01 x])

/-! ### The master inequality -/

open Classical in
/-- The master inequality of the proof of Theorems 2.14.28 and 2.14.29 (pp. 352–353): Lemma
2.14.41 combined with the chaining bound (2.14.43)–(2.14.44). For a countable class `F` of
measurable `[0, 1]`-valued functions, `n ≥ 1`, `m ≥ 2` (`N = mn`, `n' = (m − 1)n`), `τ > 0`,
`0 ≤ a < 1`, weights `b ≥ 0`, `η_q ≥ 0` with `b + ∑_{q<Q} η_q ≤ 1`, levels `ε_q → 0`, and, at every
population `z ∈ 𝒳^N` and level `q`, a net of at most `N_q` vectors with `ℙ_N(f − g)² ≤ ε_q²`:
with `u = τ a n'/N`,
`(1 − 1/(4(1 − a)²τ²n')) Pⁿ(∃ f ∈ F, |ℙₙ f − P f| > τ)` is at most
`2 N₀ e^{−2nu²b²} + ∑_q 2 N_{q+1} N_q exp(−nu²η_q²/(2m(ε_{q+1}² + ε_q²)))`. -/
theorem one_sub_mul_measure_le_chaining (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : Set (𝒳 → ℝ)} (hF : F.Countable) (hFm : ∀ f ∈ F, Measurable f)
    (hF01 : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) {n m : ℕ} (hn : 0 < n) (hm : 1 < m)
    {τ a b : ℝ} (hτ : 0 < τ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (η : ℕ → ℝ)
    (hη : ∀ q, 0 ≤ η q) (hbη : ∀ Q, b + ∑ q ∈ range Q, η q ≤ 1) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (Nc : ℕ → ℝ)
    (hnet : ∀ (z : Fin (m * n) → 𝒳) (q : ℕ), ∃ T : Finset (Fin (m * n) → ℝ),
      (T.card : ℝ) ≤ Nc q ∧ ∀ f ∈ F, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2) :
    (1 - ENNReal.ofReal ((1 / 4) / ((1 - a) ^ 2 * τ ^ 2 * ((m - 1) * n : ℕ)))) *
        (Measure.pi fun _ : Fin n => P)
          {x | ∃ f ∈ F, τ < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} ≤
      ENNReal.ofReal (2 * Nc 0 *
          exp (-(2 * n * (τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) * b) ^ 2))) +
        ∑' q, ENNReal.ofReal (2 * (Nc (q + 1) * Nc q) *
          exp (-(n * (τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) * η q) ^ 2) /
            (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))) := by
  have hm0 : 0 < m := by omega
  have hn' : 0 < (m - 1) * n := Nat.mul_pos (by omega) hn
  have hsum : n + (m - 1) * n = m * n := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hD := one_sub_mul_measure_le_lintegral_card P hsum hF hFm
    (fun f hf => memLp_two_of_unit (hFm f hf) (hF01 f hf))
    (fun f hf => variance_le_quarter (P := P) (hFm f hf) (hF01 f hf)) hn hn' hτ ha1
  refine hD.trans ?_
  set u := τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) with hu
  have hu0 : 0 ≤ u := by positivity
  set R := ENNReal.ofReal (2 * Nc 0 * exp (-(2 * n * (u * b) ^ 2))) +
    ∑' q, ENNReal.ofReal (2 * (Nc (q + 1) * Nc q) *
      exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))) with hR
  have hfac0 : ((m * n).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfact : ((m * n).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpt : ∀ z : Fin (m * n) → 𝒳,
      ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) => ∃ f ∈ F,
          u < |permSampleMean (fun i => f (z i)) (firstEmb hsum) σ -
            popMean (fun i => f (z i))|).card : ℝ≥0∞) / ((m * n).factorial : ℝ≥0∞) ≤ R := by
    intro z
    rw [ENNReal.div_le_iff hfac0 hfact, mul_comm R]
    choose T hTc hTf using hnet z
    set G : Set (Fin (m * n) → ℝ) := (fun f : 𝒳 → ℝ => fun i => f (z i)) '' F with hG
    -- the projections
    set pr : ℕ → (Fin (m * n) → ℝ) → Fin (m * n) → ℝ := fun q g =>
      if h : ∃ g' ∈ T q, ∑ i, (g i - g' i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 then
        clipUnit h.choose else g with hpr
    have hGmem : ∀ q, ∀ g ∈ G, ∃ g' ∈ T q, ∑ i, (g i - g' i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 := by
      rintro q _ ⟨f, hf, rfl⟩
      exact hTf q f hf
    have hG01 : ∀ g ∈ G, ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by
      rintro _ ⟨f, hf, rfl⟩ i
      exact hF01 f hf (z i)
    set T' : ℕ → Finset (Fin (m * n) → ℝ) := fun q => (T q).image clipUnit with hT'
    have hprT : ∀ q, ∀ g ∈ G, pr q g ∈ T' q := by
      intro q g hg
      have h := hGmem q g hg
      simp only [hpr, h, ↓reduceDIte, hT']
      exact Finset.mem_image_of_mem _ h.choose_spec.1
    have hprd : ∀ q, ∀ g ∈ G, ∑ i, (g i - pr q g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 := by
      intro q g hg
      have h := hGmem q g hg
      simp only [hpr, h, ↓reduceDIte]
      exact (sum_sq_sub_clipUnit_le g _ (hG01 g hg)).trans h.choose_spec.2
    have hT'0 : ∀ g ∈ T' 0, ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by
      intro g hg i
      simp only [hT', Finset.mem_image] at hg
      obtain ⟨g', -, rfl⟩ := hg
      exact clipUnit_mem g' i
    have hcard : ∀ q, ((T' q).card : ℝ) ≤ Nc q := fun q =>
      (by exact_mod_cast Finset.card_image_le : ((T' q).card : ℝ) ≤ (T q).card).trans (hTc q)
    have hch := card_exists_lt_abs_le_chaining hm0 hn (firstEmb hsum) G T' pr hprT ε hε hprd
      hT'0 hb η hη hbη hu0
    have hset : (univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        ∃ g ∈ G, u < |permSampleMean g (firstEmb hsum) σ - popMean g|) =
        univ.filter fun σ : Equiv.Perm (Fin (m * n)) => ∃ f ∈ F,
          u < |permSampleMean (fun i => f (z i)) (firstEmb hsum) σ -
            popMean (fun i => f (z i))| := by
      ext σ; simp [hG]
    rw [hset] at hch
    refine hch.trans (mul_le_mul_right ?_ _)
    have hT0n : (0 : ℝ) ≤ (T' 0).card := Nat.cast_nonneg _
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.tsum_le_tsum fun q =>
      ENNReal.ofReal_le_ofReal ?_)
    · have := hcard 0
      have he := (exp_pos (-(2 * n * (u * b) ^ 2))).le
      nlinarith
    · have he := (exp_pos (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))).le
      have h1 := hcard (q + 1)
      have h2 := hcard q
      have h3 : ((T' (q + 1)).card : ℝ) * (T' q).card ≤ Nc (q + 1) * Nc q :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
      nlinarith [mul_le_mul_of_nonneg_right h3 he]
  calc ∫⁻ z, _ ∂(Measure.pi fun _ : Fin (m * n) => P) ≤
        ∫⁻ _z, R ∂(Measure.pi fun _ : Fin (m * n) => P) := lintegral_mono fun z => by
          have := hpt z
          convert this using 4
    _ = R := by rw [lintegral_const, measure_univ, mul_one]

/-! ### Reduction to a countable class -/

/-- If `t ≥ 0` is below a real supremum, some term exceeds `t`. -/
theorem exists_lt_of_lt_iSup_real {ι' : Type*} {g : ι' → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : t < ⨆ i, g i) : ∃ i, t < g i := by
  by_contra hc
  push Not at hc
  exact absurd (Real.iSup_le hc ht) (not_le.2 h)

theorem empProc_eq_sqrt_mul_div_sub (P : Measure 𝒳) {n : ℕ} (hn : 0 < n) (f : 𝒳 → ℝ)
    (y : Fin n → 𝒳) : empProc P f y = √n * ((∑ k, f (y k)) / n - ∫ z, f z ∂P) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  rw [empProc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have key : ∀ r S I N : ℝ, r ≠ 0 → r * r = N →
      r⁻¹ * (S - N * I) = r * (S / N - I) := by
    intro r S I N hr hN
    subst hN
    field_simp
  exact key _ _ _ _ hs hss

/-- For a class `F` pointwise separable through `G` (§2.3.3), `Pⁿ(‖𝔾ₙ‖_F > t)` is at most
`Pⁿ(∃ g ∈ G, |ℙₙ g − P g| > t/√n)` (`t ≥ 0`, `n ≥ 1`). -/
theorem measure_lt_iSup_abs_empProc_le_of_pointwiseSeparable (P : Measure 𝒳)
    [IsProbabilityMeasure P] {F G : Set (𝒳 → ℝ)} (hFG : IsPointwiseSeparable P F G)
    (hFL : ∀ f ∈ F, MemLp f 2 P) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      (Measure.pi fun _ : Fin n => P)
        {x | ∃ g ∈ G, t / √n < |(∑ k, g (x k)) / n - ∫ z, g z ∂P|} := by
  obtain ⟨hGF, -, hN⟩ := hFG
  obtain ⟨Nn, hN0, hNy⟩ := hN n
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsub : {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ⊆
      {x | ∃ g ∈ G, t / √n < |(∑ k, g (x k)) / n - ∫ z, g z ∂P|} ∪ Nn := by
    intro y hy
    by_cases hyN : y ∈ Nn
    · exact Or.inr hyN
    left
    obtain ⟨⟨f, hf⟩, hlt⟩ := exists_lt_of_lt_iSup_real ht hy
    obtain ⟨g, hgG, hL2, hpt⟩ := hNy y hyN f hf
    have hint := tendsto_integral_of_eLpNorm_two (fun m => hFL _ (hGF (hgG m))) (hFL f hf) hL2
    have hconv : Tendsto (fun m => |empProc P (g m) y|) atTop (𝓝 |empProc P f y|) := by
      unfold empProc
      exact (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (hpt i).sub hint)).abs
    obtain ⟨k, hk⟩ := (hconv.eventually (lt_mem_nhds hlt)).exists
    refine ⟨g k, hgG k, ?_⟩
    rw [empProc_eq_sqrt_mul_div_sub P hn, abs_mul, abs_of_pos hsqrt] at hk
    rw [div_lt_iff₀ hsqrt]; linarith
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hN0, add_zero]))

/-! ### Arithmetic of the tuning constants -/

/-- The Hoeffding exponent: `2t² w⁴ ρ² ≥ 2t² − 12` for `w = 1 − t^{−2}`, `w ≤ ρ`, `t ≥ 2`. -/
theorem tail_hoeffding_exponent_ge {t ρ : ℝ} (ht : 2 ≤ t) (hρ : 1 - 1 / t ^ 2 ≤ ρ) :
    2 * t ^ 2 - 12 ≤ 2 * t ^ 2 * (1 - 1 / t ^ 2) ^ 4 * ρ ^ 2 := by
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have hx : 1 / t ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hx0 : 0 < 1 / t ^ 2 := by positivity
  set w := 1 - 1 / t ^ 2 with hw
  have hw0 : 0 ≤ w := by linarith
  have hρ2 : w ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hw0 hρ 2
  have hb := one_add_mul_le_pow (a := -(1 / t ^ 2)) (by linarith) 6
  have h6 : 1 - 6 * (1 / t ^ 2) ≤ w ^ 6 := by
    rw [hw, sub_eq_add_neg]; push_cast at hb; linarith
  have : 2 * t ^ 2 * w ^ 6 ≤ 2 * t ^ 2 * w ^ 4 * ρ ^ 2 := by
    have : w ^ 6 = w ^ 4 * w ^ 2 := by ring
    rw [this]
    have h4 : 0 ≤ 2 * t ^ 2 * w ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hρ2 h4]
  have e : 2 * t ^ 2 * (1 - 6 * (1 / t ^ 2)) = 2 * t ^ 2 - 12 := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * t ^ 2)]

/-- The link exponent: with `nu² = t² w² ρ²`, `η_q = t^{−2}(1/4)(3/4)^q`,
`ε_q = ε₀ 2^{−q}`, `ε₀ = 1/(t³L)`, `m ≤ 2t²` and `w, ρ ≥ 3/4`, the exponent
`nu²η_q²/(m · 2(ε_{q+1}² + ε_q²))` is at least `(q + 1) t²L²/320`. -/
theorem tail_link_exponent_ge {t L w ρ mr : ℝ} (ht : 0 < t) (hL : 0 < L) (hw : 3 / 4 ≤ w)
    (hρ : 3 / 4 ≤ ρ) (hm0 : 0 < mr) (hm : mr ≤ 2 * t ^ 2) (q : ℕ) :
    (q + 1) * (t ^ 2 * L ^ 2 / 320) ≤
      t ^ 2 * w ^ 2 * ρ ^ 2 * (1 / t ^ 2 * (1 / 4) * (3 / 4) ^ q) ^ 2 /
        (mr * (2 * ((1 / (t ^ 3 * L) * (1 / 2) ^ (q + 1)) ^ 2 +
          (1 / (t ^ 3 * L) * (1 / 2) ^ q) ^ 2))) := by
  have e1 : ((3 : ℝ) / 4) ^ q = (3 / 2) ^ q * (1 / 2) ^ q := by rw [← mul_pow]; norm_num
  set h := ((1 : ℝ) / 2) ^ q with hh
  set g := ((3 : ℝ) / 2) ^ q with hg
  have hh0 : 0 < h := by positivity
  have hg2 : (q + 1 : ℝ) ≤ g ^ 2 := by
    have := one_add_mul_le_pow (a := (5 / 4 : ℝ)) (by norm_num) q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hg9 : g ^ 2 = (9 / 4 : ℝ) ^ q := by rw [hg, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hg9]; norm_num at this ⊢; nlinarith
  have hp : ((1 : ℝ) / 2) ^ (q + 1) = h * (1 / 2) := by rw [pow_succ]
  rw [e1, hp]
  have key : t ^ 2 * w ^ 2 * ρ ^ 2 * (1 / t ^ 2 * (1 / 4) * (g * h)) ^ 2 /
      (mr * (2 * ((1 / (t ^ 3 * L) * (h * (1 / 2))) ^ 2 + (1 / (t ^ 3 * L) * h) ^ 2))) =
      w ^ 2 * ρ ^ 2 * g ^ 2 * t ^ 4 * L ^ 2 / (40 * mr) := by
    field_simp
    ring
  rw [key, le_div_iff₀ (by positivity)]
  have hwr : (1 : ℝ) / 4 ≤ w ^ 2 * ρ ^ 2 := by
    have : (3 / 4 : ℝ) ^ 2 * (3 / 4) ^ 2 ≤ w ^ 2 * ρ ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hw 2) (pow_le_pow_left₀ (by norm_num) hρ 2)
        (by positivity) (by positivity)
    norm_num at this; linarith
  have hT : 0 ≤ t ^ 2 * L ^ 2 := by positivity
  have := mul_le_mul hwr hg2 (by positivity) (by positivity)
  have h40 : (q + 1) * (t ^ 2 * L ^ 2 / 320) * (40 * mr) ≤
      (q + 1) * (t ^ 2 * L ^ 2) * t ^ 2 / 4 := by
    have hq0 : (0 : ℝ) ≤ q + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hm (mul_nonneg hq0 hT)
    nlinarith
  have hfin : (q + 1) * (t ^ 2 * L ^ 2) * t ^ 2 / 4 ≤ w ^ 2 * ρ ^ 2 * g ^ 2 * t ^ 4 * L ^ 2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul hwr hg2 (by positivity) (by positivity))
      (by positivity : (0 : ℝ) ≤ t ^ 4 * L ^ 2)
    nlinarith
  linarith

/-- The constant `M = 2V|log K| + 2V(3 + κ) + 2V + 3` of the large-`t` regime. -/
noncomputable def tailConstM (K V κ : ℝ) : ℝ := 2 * V * |log K| + 2 * V * (3 + κ) + 2 * V + 3

theorem one_le_tailConstM {K V κ : ℝ} (hV : 0 ≤ V) (hκ : 0 ≤ κ) : 1 ≤ tailConstM K V κ := by
  unfold tailConstM
  have h1 := mul_nonneg (mul_nonneg zero_le_two hV) (abs_nonneg (log K))
  have h2 := mul_nonneg (mul_nonneg zero_le_two hV) (by linarith : (0 : ℝ) ≤ 3 + κ)
  linarith

/-- The two exponential conditions of the large-`t` regime: if `L ≥ 320 M` and `t ≥ 1`, then
with `A = t²L²/320`, `((Kt³L)^V)² e^{−A} ≤ e^{−2t²}` and `(2^V)² e^{−A} ≤ e^{−1}`. -/
theorem tail_exp_conditions {t K V κ : ℝ} (ht : 1 ≤ t) (hK : 0 < K) (hV : 0 ≤ V) (hκ : 0 ≤ κ)
    (hLM : 320 * tailConstM K V κ ≤ t ^ κ) :
    ((K * t ^ 3 * t ^ κ) ^ V) ^ 2 * exp (-(t ^ 2 * (t ^ κ) ^ 2 / 320)) ≤ exp (-(2 * t ^ 2)) ∧
      ((2 : ℝ) ^ V) ^ 2 * exp (-(t ^ 2 * (t ^ κ) ^ 2 / 320)) ≤ exp (-1) := by
  have ht0 : 0 < t := by linarith
  set L := t ^ κ with hL
  set M := tailConstM K V κ with hM
  have hM1 : 1 ≤ M := one_le_tailConstM hV hκ
  have hL1 : 320 * M ≤ L := hLM
  have hLL : 320 * M ≤ L ^ 2 := by nlinarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hA : M * t ^ 2 ≤ t ^ 2 * L ^ 2 / 320 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hL0 : 0 < L := by positivity
  have hlogt : log t ≤ t ^ 2 := by
    have := Real.log_le_sub_one_of_pos ht0; nlinarith
  have hlogt0 : 0 ≤ log t := Real.log_nonneg ht
  constructor
  · have hpos : 0 < K * t ^ 3 * L := by positivity
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have hlog : log (K * t ^ 3 * L) = log K + 3 * log t + κ * log t := by
      rw [Real.log_mul (by positivity) hL0.ne', Real.log_mul hK.ne' (by positivity),
        Real.log_pow, hL, Real.log_rpow ht0]
      push_cast; ring
    rw [hlog]
    have h1 : log K ≤ |log K| * t ^ 2 := (le_abs_self _).trans (le_mul_of_one_le_right
      (abs_nonneg _) ht2)
    have h3 : log K + 3 * log t + κ * log t ≤ (|log K| + (3 + κ)) * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hlogt hκ]
    have h2 := mul_le_mul_of_nonneg_left h3 hV
    have : M * t ^ 2 = (2 * V * |log K| + 2 * V * (3 + κ) + 2 * V + 3) * t ^ 2 := rfl
    push_cast
    nlinarith
  · rw [Real.rpow_def_of_pos two_pos, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have hl2 : log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have : M = 2 * V * |log K| + 2 * V * (3 + κ) + 2 * V + 3 := rfl
    have hM' : 2 * V + 3 ≤ M := by
      rw [this]; have := abs_nonneg (log K); nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl2.le hV]

/-- `(Kt³t^κ)^V ≤ K^V t^{3V + δ}` for `t ≥ 1` and `κV ≤ δ`. -/
theorem tail_rpow_le {t K V κ δ : ℝ} (ht : 1 ≤ t) (hK : 0 < K) (hκδ : κ * V ≤ δ) :
    (K * t ^ 3 * t ^ κ) ^ V ≤ K ^ V * t ^ (3 * V + δ) := by
  have ht0 : 0 < t := by linarith
  have e3 : (t ^ 3 : ℝ) = t ^ (3 : ℝ) := by norm_cast
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK.le (by positivity), e3,
    ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le, mul_assoc, ← Real.rpow_add ht0,
    Real.rpow_add ht0, Real.rpow_add ht0]
  have hKV : 0 ≤ K ^ V := by positivity
  have h1 : t ^ (κ * V) ≤ t ^ δ := Real.rpow_le_rpow_of_exponent_le ht hκδ
  have h2 : 0 ≤ t ^ (3 * V) := by positivity
  calc K ^ V * (t ^ (3 * V) * t ^ (κ * V)) ≤ K ^ V * (t ^ (3 * V) * t ^ δ) := by gcongr
    _ = _ := by ring

/-- `t ≥ (320M)^{1/κ}` gives `t^κ ≥ 320M`. -/
theorem tail_le_rpow {t κ X : ℝ} (hκ : 0 < κ) (hX : 0 ≤ X) (ht : X ^ κ⁻¹ ≤ t) : X ≤ t ^ κ := by
  have := Real.rpow_le_rpow (by positivity) ht hκ.le
  rwa [Real.rpow_inv_rpow hX hκ.ne'] at this

/-! ### The tuning constants for large `t` -/

/-- The population multiple `m = ⌈t²⌉ + 1`. -/
noncomputable def tailM (t : ℝ) : ℕ := ⌈t ^ 2⌉₊ + 1

/-- The weight `a = b = 1 − t^{−2}`. -/
noncomputable def tailA (t : ℝ) : ℝ := 1 - 1 / t ^ 2

/-- The net radii `ε_q = t^{−3−κ} 2^{−q}`. -/
noncomputable def tailEps (t κ : ℝ) (q : ℕ) : ℝ := 1 / (t ^ 3 * t ^ κ) * (1 / 2) ^ q

/-- The link weights `η_q = t^{−2} (1/4)(3/4)^q`. -/
noncomputable def tailEta (t : ℝ) (q : ℕ) : ℝ := 1 / t ^ 2 * (1 / 4) * (3 / 4) ^ q

/-- The threshold `u = τ a n'/N` of the sample without replacement, `τ = t/√n`. -/
noncomputable def tailU (t : ℝ) (n : ℕ) : ℝ :=
  t / √n * tailA t * (((tailM t - 1) * n : ℕ) : ℝ) / ((tailM t * n : ℕ) : ℝ)

theorem one_lt_tailM {t : ℝ} (ht : 0 < t) : 1 < tailM t := by
  have : 0 < ⌈t ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  unfold tailM; omega

theorem tailM_bounds {t : ℝ} (ht : 2 ≤ t) :
    t ^ 2 ≤ (tailM t : ℝ) - 1 ∧ (tailM t : ℝ) ≤ 2 * t ^ 2 := by
  have hmr : (tailM t : ℝ) = ⌈t ^ 2⌉₊ + 1 := by unfold tailM; push_cast; ring
  refine ⟨by rw [hmr]; simp [Nat.le_ceil], ?_⟩
  rw [hmr]
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ t ^ 2 by positivity)
  nlinarith

theorem tailA_bounds {t : ℝ} (ht : 2 ≤ t) : 3 / 4 ≤ tailA t ∧ tailA t < 1 := by
  have hx4 : 1 / t ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have : 0 < 1 / t ^ 2 := by positivity
  unfold tailA; constructor <;> linarith

theorem tailA_add_sum_tailEta_le {t : ℝ} (ht : 2 ≤ t) (Q : ℕ) :
    tailA t + ∑ q ∈ range Q, tailEta t q ≤ 1 := by
  have hg : ∑ q ∈ range Q, ((3 : ℝ) / 4) ^ q ≤ 4 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (3 / 4) ^ Q := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  simp only [tailEta, ← Finset.mul_sum]
  have h0 : 0 ≤ 1 / t ^ 2 * (1 / 4) := by positivity
  have := mul_le_mul_of_nonneg_left hg h0
  unfold tailA; linarith

theorem tendsto_tailEps (t κ : ℝ) : Tendsto (tailEps t κ) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (1 / (t ^ 3 * t ^ κ))
  rw [show tailEps t κ = fun q => 1 / (t ^ 3 * t ^ κ) * (1 / 2) ^ q from rfl]
  simpa only [mul_zero] using this

theorem tailEps_pos {t κ : ℝ} (ht : 0 < t) (q : ℕ) : 0 < tailEps t κ q := by
  unfold tailEps; positivity

theorem tailEps_lt {t κ K : ℝ} (ht : 1 ≤ t) (hκ : 0 ≤ κ) (hK : 0 < K) (htK : 1 / K + 1 ≤ t)
    (q : ℕ) : tailEps t κ q < K := by
  have ht0 : 0 < t := by linarith
  have hL1 : 1 ≤ t ^ κ := Real.one_le_rpow ht hκ
  have h1 : 1 / (t ^ 3 * t ^ κ) ≤ 1 / t := by
    apply one_div_le_one_div_of_le ht0
    have : t ≤ t ^ 3 := by
      have h := pow_le_pow_right₀ ht (show 1 ≤ 3 by norm_num); simpa using h
    nlinarith
  have h2 : 1 / t < K := by
    rw [div_lt_iff₀ ht0]
    have := (div_lt_iff₀ hK).1 (show 1 / K < t by linarith)
    linarith
  have h3 : tailEps t κ q ≤ 1 / (t ^ 3 * t ^ κ) := by
    unfold tailEps
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  linarith

theorem rpow_div_tailEps {t κ K V : ℝ} (ht : 0 < t) (hK : 0 < K) (q : ℕ) :
    (K / tailEps t κ q) ^ V = (K * t ^ 3 * t ^ κ) ^ V * ((2 : ℝ) ^ V) ^ q := by
  have : K / tailEps t κ q = (K * t ^ 3 * t ^ κ) * 2 ^ q := by
    unfold tailEps; field_simp; rw [← mul_pow]; norm_num
  rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) q,
    ← Real.rpow_mul zero_le_two, mul_comm (q : ℝ) V, Real.rpow_mul zero_le_two,
    Real.rpow_natCast]

/-- The Devroye factor: `(1/4)/((1 − a)²τ²n') ≤ 1/4` for the tuning constants. -/
theorem tail_devroye_le {t : ℝ} (ht : 2 ≤ t) {n : ℕ} (hn : 0 < n) :
    (1 / 4) / ((1 - tailA t) ^ 2 * (t / √n) ^ 2 * (((tailM t - 1) * n : ℕ) : ℝ)) ≤ 1 / 4 := by
  obtain ⟨hmlo, -⟩ := tailM_bounds ht
  have hm1 := one_lt_tailM (by linarith : (0 : ℝ) < t)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (((tailM t - 1) * n : ℕ) : ℝ) = ((tailM t : ℝ) - 1) * n := by
    rw [Nat.cast_mul, Nat.cast_sub hm1.le]; push_cast; ring
  have ht0 : 0 < t := by linarith
  rw [hn', div_pow, Real.sq_sqrt hnr.le, show 1 - tailA t = 1 / t ^ 2 by unfold tailA; ring]
  have e : (1 / t ^ 2) ^ 2 * (t ^ 2 / n) * (((tailM t : ℝ) - 1) * n) =
      ((tailM t : ℝ) - 1) / t ^ 2 := by
    field_simp
  have h1 : 1 ≤ ((tailM t : ℝ) - 1) / t ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [e, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith

/-- `n u² = t² a² ρ²` with `ρ = (m − 1)/m`. -/
theorem n_mul_tailU_sq {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * tailU t n ^ 2 =
      t ^ 2 * tailA t ^ 2 * (((tailM t : ℝ) - 1) / tailM t) ^ 2 := by
  have hm1 := one_lt_tailM ht
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < tailM t := by have : 0 < tailM t := by omega
                                     exact_mod_cast this
  have hn' : (((tailM t - 1) * n : ℕ) : ℝ) = ((tailM t : ℝ) - 1) * n := by
    rw [Nat.cast_mul, Nat.cast_sub hm1.le]; push_cast; ring
  have hnn : (((tailM t * n : ℕ)) : ℝ) = (tailM t : ℝ) * n := by push_cast; ring
  unfold tailU
  rw [hn', hnn]
  field_simp
  rw [Real.sq_sqrt hnr.le]

theorem tail_rho_bounds {t : ℝ} (ht : 2 ≤ t) :
    1 - 1 / t ^ 2 ≤ ((tailM t : ℝ) - 1) / tailM t ∧ 3 / 4 ≤ ((tailM t : ℝ) - 1) / tailM t := by
  obtain ⟨hmlo, -⟩ := tailM_bounds ht
  have hm0 : (0 : ℝ) < tailM t := by linarith [sq_nonneg t]
  have hx4 : 1 / t ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h : 1 - 1 / t ^ 2 ≤ ((tailM t : ℝ) - 1) / tailM t := by
    rw [sub_div, div_self hm0.ne', sub_le_sub_iff_left]
    apply one_div_le_one_div_of_le (by positivity); linarith
  exact ⟨h, by linarith⟩

/-- The Hoeffding term for the tuning constants. -/
theorem tail_hoeffding_term_le {t κ K V : ℝ} (ht : 2 ≤ t) (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    2 * (K / tailEps t κ 0) ^ V * exp (-(2 * n * (tailU t n * tailA t) ^ 2)) ≤
      2 * (K * t ^ 3 * t ^ κ) ^ V * exp 12 * exp (-(2 * t ^ 2)) := by
  have ht0 : 0 < t := by linarith
  rw [rpow_div_tailEps ht0 hK 0, pow_zero, mul_one]
  have hE : exp (-(2 * n * (tailU t n * tailA t) ^ 2)) ≤ exp 12 * exp (-(2 * t ^ 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have := tail_hoeffding_exponent_ge ht (tail_rho_bounds ht).1
    have e : 2 * (n : ℝ) * (tailU t n * tailA t) ^ 2 =
        2 * t ^ 2 * tailA t ^ 4 * (((tailM t : ℝ) - 1) / tailM t) ^ 2 := by
      rw [mul_pow, ← mul_assoc, mul_assoc 2, n_mul_tailU_sq ht0 hn]; ring
    rw [e]
    have ha : tailA t = 1 - 1 / t ^ 2 := rfl
    rw [ha]; linarith
  calc 2 * (K * t ^ 3 * t ^ κ) ^ V * exp (-(2 * n * (tailU t n * tailA t) ^ 2))
      ≤ 2 * (K * t ^ 3 * t ^ κ) ^ V * (exp 12 * exp (-(2 * t ^ 2))) := by gcongr
    _ = _ := by ring

/-- The link terms for the tuning constants, with `A = t²t^{2κ}/320`:
`2 N_{q+1} N_q e^{−E_q} ≤ (2 Kt² β e^{−A}) (β² e^{−A})^q`. -/
theorem tail_link_term_le {t κ K V : ℝ} (ht : 2 ≤ t) (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (q : ℕ) :
    2 * ((K / tailEps t κ (q + 1)) ^ V * (K / tailEps t κ q) ^ V) *
        exp (-(n * (tailU t n * tailEta t q) ^ 2) /
          (tailM t * (2 * (tailEps t κ (q + 1) ^ 2 + tailEps t κ q ^ 2)))) ≤
      (2 * ((K * t ^ 3 * t ^ κ) ^ V) ^ 2 * (2 : ℝ) ^ V *
          exp (-(t ^ 2 * (t ^ κ) ^ 2 / 320))) *
        (((2 : ℝ) ^ V) ^ 2 * exp (-(t ^ 2 * (t ^ κ) ^ 2 / 320))) ^ q := by
  have ht0 : 0 < t := by linarith
  rw [rpow_div_tailEps ht0 hK, rpow_div_tailEps ht0 hK]
  set Kt := (K * t ^ 3 * t ^ κ) ^ V
  set β := (2 : ℝ) ^ V
  set A := t ^ 2 * (t ^ κ) ^ 2 / 320
  have hKt : 0 ≤ Kt := by positivity
  have hβ : 0 ≤ β := by positivity
  have hexp : -(n * (tailU t n * tailEta t q) ^ 2) /
      (tailM t * (2 * (tailEps t κ (q + 1) ^ 2 + tailEps t κ q ^ 2))) ≤ -((q + 1) * A) := by
    rw [neg_div, neg_le_neg_iff]
    obtain ⟨hmlo, hmhi⟩ := tailM_bounds ht
    have hm0 : (0 : ℝ) < tailM t := by nlinarith [sq_nonneg t]
    have := tail_link_exponent_ge ht0 (by positivity : 0 < t ^ κ) (tailA_bounds ht).1
      (tail_rho_bounds ht).2 hm0 hmhi q
    have e : (n : ℝ) * (tailU t n * tailEta t q) ^ 2 = t ^ 2 * tailA t ^ 2 *
        (((tailM t : ℝ) - 1) / tailM t) ^ 2 * (1 / t ^ 2 * (1 / 4) * (3 / 4) ^ q) ^ 2 := by
      rw [mul_pow, ← mul_assoc, n_mul_tailU_sq ht0 hn]; rfl
    rw [e]
    exact this
  calc 2 * (Kt * β ^ (q + 1) * (Kt * β ^ q)) *
        exp (-(n * (tailU t n * tailEta t q) ^ 2) /
          (tailM t * (2 * (tailEps t κ (q + 1) ^ 2 + tailEps t κ q ^ 2))))
      ≤ 2 * (Kt * β ^ (q + 1) * (Kt * β ^ q)) * exp (-((q + 1) * A)) := by gcongr
    _ = (2 * Kt ^ 2 * β * exp (-A)) * (β ^ 2 * exp (-A)) ^ q := by
        rw [mul_pow, ← Real.exp_natCast_mul, show -((q + 1 : ℝ) * A) = -A + q * -A by ring,
          Real.exp_add]
        ring

/-- The series of link terms is at most `4 · 2^V e^{−2t²}` for large `t`. -/
theorem tail_series_le {t κ K V : ℝ} (ht : 2 ≤ t) (hK : 0 < K) (hV : 0 ≤ V) (hκ : 0 ≤ κ)
    (hLM : 320 * tailConstM K V κ ≤ t ^ κ) {n : ℕ} (hn : 0 < n) :
    ∑' q, ENNReal.ofReal (2 * ((K / tailEps t κ (q + 1)) ^ V * (K / tailEps t κ q) ^ V) *
        exp (-(n * (tailU t n * tailEta t q) ^ 2) /
          (tailM t * (2 * (tailEps t κ (q + 1) ^ 2 + tailEps t κ q ^ 2))))) ≤
      ENNReal.ofReal (4 * (2 : ℝ) ^ V * exp (-(2 * t ^ 2))) := by
  obtain ⟨hcond1, hcond2⟩ := tail_exp_conditions (by linarith : (1 : ℝ) ≤ t) hK hV hκ hLM
  set Kt := (K * t ^ 3 * t ^ κ) ^ V
  set β := (2 : ℝ) ^ V
  set A := t ^ 2 * (t ^ κ) ^ 2 / 320
  set r := β ^ 2 * exp (-A) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    have h : exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]; norm_num; linarith
    exact hcond2.trans h
  have hsumm : Summable fun q : ℕ => (2 * Kt ^ 2 * β * exp (-A)) * r ^ q :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left _
  refine (ENNReal.tsum_le_tsum fun q =>
    ENNReal.ofReal_le_ofReal (tail_link_term_le ht hK hn q)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hsumm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
  have h1 : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hβ : 0 ≤ β := by positivity
  calc 2 * Kt ^ 2 * β * exp (-A) * (1 - r)⁻¹ ≤ 2 * Kt ^ 2 * β * exp (-A) * 2 := by
        gcongr
    _ = 4 * β * (Kt ^ 2 * exp (-A)) := by ring
    _ ≤ 4 * β * exp (-(2 * t ^ 2)) := by gcongr

/-- The large-`t` bound for a countable class: `(3/4) Pⁿ(∃ g ∈ G, |ℙₙ g − P g| > t/√n)` is at most
`2 (Kt³t^κ)^V e^{12} e^{−2t²} + 4 · 2^V e^{−2t²}` when `t ≥ 2`, `t ≥ 1/K + 1` and
`t^κ ≥ 320 M`. -/
theorem tail_large_le (P : Measure 𝒳) [IsProbabilityMeasure P] {G : Set (𝒳 → ℝ)}
    (hGc : G.Countable) (hGm : ∀ g ∈ G, Measurable g) (hG01 : ∀ g ∈ G, ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {K V κ : ℝ} (hK : 0 < K) (hV : 0 ≤ V) (hκ : 0 < κ) (hcov : HasPolyEmpiricalCovering G K V)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 2 ≤ t) (htK : 1 / K + 1 ≤ t)
    (hLM : 320 * tailConstM K V κ ≤ t ^ κ) :
    ENNReal.ofReal (3 / 4) * (Measure.pi fun _ : Fin n => P)
        {x | ∃ f ∈ G, t / √n < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} ≤
      ENNReal.ofReal (2 * (K * t ^ 3 * t ^ κ) ^ V * exp 12 * exp (-(2 * t ^ 2)) +
        4 * (2 : ℝ) ^ V * exp (-(2 * t ^ 2))) := by
  have ht0 : 0 < t := by linarith
  have hnet : ∀ (z : Fin (tailM t * n) → 𝒳) (q : ℕ), ∃ T : Finset (Fin (tailM t * n) → ℝ),
      (T.card : ℝ) ≤ (K / tailEps t κ q) ^ V ∧
        ∀ f ∈ G, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤
          (tailM t * n : ℕ) * tailEps t κ q ^ 2 := fun z q =>
    hcov _ z _ (tailEps_pos ht0 q) (tailEps_lt (by linarith) hκ.le hK htK q)
  have hA := tailA_bounds ht
  have hmaster := one_sub_mul_measure_le_chaining P hGc hGm hG01 hn (one_lt_tailM ht0)
    (by positivity : 0 < t / √n) (by linarith : (0 : ℝ) ≤ tailA t) hA.2
    (by linarith : (0 : ℝ) ≤ tailA t) (tailEta t) (fun q => by unfold tailEta; positivity)
    (tailA_add_sum_tailEta_le ht) (tailEps t κ) (tendsto_tailEps t κ)
    (fun q => (K / tailEps t κ q) ^ V) hnet
  refine le_trans ?_ (hmaster.trans ?_)
  · gcongr
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, ENNReal.ofReal_sub _ (by norm_num),
      ENNReal.ofReal_one]
    exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (tail_devroye_le ht hn)) 1
  · rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (tail_hoeffding_term_le ht hK hn))
      (tail_series_le ht hK hV hκ.le hLM hn)

/-- The small-`t` regime: any probability is at most `C (1 ∨ t)^p e^{−2t²}` when `t < t₀`,
`C ≥ e^{2t₀²}` and `p ≥ 0`. -/
theorem tail_small_le (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ} (S : Set (Fin n → 𝒳))
    {t t0 C p : ℝ} (ht : 0 < t) (hsmall : t < t0) (hC : exp (2 * t0 ^ 2) ≤ C) (hp : 0 ≤ p) :
    (Measure.pi fun _ : Fin n => P) S ≤ ENNReal.ofReal (C * max 1 t ^ p * exp (-(2 * t ^ 2))) := by
  refine prob_le_one.trans ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ max 1 t ^ p := Real.one_le_rpow (le_max_left _ _) hp
  have h2 : 1 ≤ exp (2 * t0 ^ 2) * exp (-(2 * t ^ 2)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have : t ^ 2 ≤ t0 ^ 2 := pow_le_pow_left₀ ht.le hsmall.le 2
    linarith
  calc (1 : ℝ) ≤ exp (2 * t0 ^ 2) * exp (-(2 * t ^ 2)) := h2
    _ ≤ C * exp (-(2 * t ^ 2)) := by gcongr
    _ ≤ C * max 1 t ^ p * exp (-(2 * t ^ 2)) := by
        have hC0 : 0 ≤ C := (exp_pos _).le.trans hC
        rw [mul_assoc, mul_comm (max 1 t ^ p), ← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) h1

/-- Assembling the large-`t` bound. -/
theorem tail_assemble {μ1 μ2 : ℝ≥0∞} {Kt Kv β p t C : ℝ} (h1 : μ1 ≤ μ2)
    (h2 : ENNReal.ofReal (3 / 4) * μ2 ≤
      ENNReal.ofReal (2 * Kt * exp 12 * exp (-(2 * t ^ 2)) + 4 * β * exp (-(2 * t ^ 2))))
    (hKt0 : 0 ≤ Kt) (hKt : Kt ≤ Kv * t ^ p) (hβ : 0 ≤ β) (hp : 0 ≤ p) (ht : 1 ≤ t)
    (hC : 2 * (2 * Kv * exp 12 + 4 * β) ≤ C) :
    μ1 ≤ ENNReal.ofReal (C * max 1 t ^ p * exp (-(2 * t ^ 2))) := by
  have hmax : max 1 t = t := max_eq_right ht
  rw [hmax]
  have htp : 1 ≤ t ^ p := Real.one_le_rpow ht hp
  have he : 0 < exp (-(2 * t ^ 2)) := exp_pos _
  set X := 2 * Kt * exp 12 * exp (-(2 * t ^ 2)) + 4 * β * exp (-(2 * t ^ 2))
  have hX : X ≤ (2 * Kv * exp 12 + 4 * β) * t ^ p * exp (-(2 * t ^ 2)) := by
    have e12 : 0 < exp 12 := exp_pos _
    have h4 : 4 * β ≤ 4 * β * t ^ p := le_mul_of_one_le_right (by positivity) htp
    have hK2 : 2 * Kt * exp 12 ≤ 2 * Kv * exp 12 * t ^ p := by nlinarith
    have : X = (2 * Kt * exp 12 + 4 * β) * exp (-(2 * t ^ 2)) := by ring
    rw [this]
    have : (2 * Kv * exp 12 + 4 * β) * t ^ p * exp (-(2 * t ^ 2)) =
        (2 * Kv * exp 12 * t ^ p + 4 * β * t ^ p) * exp (-(2 * t ^ 2)) := by ring
    rw [this]
    gcongr
  have hX0 : 0 ≤ X := by positivity
  have hμ2 : μ2 ≤ ENNReal.ofReal (4 / 3 * X) := by
    have : μ2 = ENNReal.ofReal (4 / 3) * (ENNReal.ofReal (3 / 4) * μ2) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [this, ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right h2 _
  refine h1.trans (hμ2.trans (ENNReal.ofReal_le_ofReal ?_))
  have hB : 0 ≤ (2 * Kv * exp 12 + 4 * β) * t ^ p * exp (-(2 * t ^ 2)) := hX0.trans hX
  have hCt : (2 * (2 * Kv * exp 12 + 4 * β)) * (t ^ p * exp (-(2 * t ^ 2))) ≤
      C * (t ^ p * exp (-(2 * t ^ 2))) := mul_le_mul_of_nonneg_right hC (by positivity)
  nlinarith

/-! ### Theorem 2.14.28 -/

universe u

/-- **Theorem 2.14.28** (p. 346), in the form proved in the book (p. 350: power `3V + δ`), under
(2.14.25): for `K > 0`, `V ≥ 0` and `δ > 0` there is a constant `C` (depending on `K`, `V`, `δ`
only) such that for every probability space `(𝒳, P)`, every class `F` of measurable functions
`f : 𝒳 → [0, 1]` that is pointwise separable (through some countable `G ⊆ F`) and has polynomial
empirical covering numbers `(K/ε)^V` (`HasPolyEmpiricalCovering`, the case `Q = ℙ_N` of
(2.14.25)), every `n ≥ 1` and every `t > 0`,
`P(‖𝔾ₙ‖_F > t) ≤ C (1 ∨ t)^{3V + δ} e^{−2t²}`. -/
theorem measure_lt_iSup_abs_empProc_le_polyCovering {K V δ : ℝ} (hK : 0 < K) (hV : 0 ≤ V)
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
      [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
      (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      HasPolyEmpiricalCovering F K V → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * max 1 t ^ (3 * V + δ) * exp (-(2 * t ^ 2))) := by
  set κ := δ / (V + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκδ : κ * V ≤ δ := by
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  set M := tailConstM K V κ with hM
  have hM1 : 1 ≤ M := one_le_tailConstM hV hκ0.le
  set t0 := max (max 2 (1 / K + 1)) ((320 * M) ^ κ⁻¹) with ht0
  set Cl := 2 * (2 * K ^ V * exp 12 + 4 * 2 ^ V) with hCl
  have hCl0 : 0 < Cl := by positivity
  refine ⟨max Cl (exp (2 * t0 ^ 2)), lt_max_of_lt_left hCl0, ?_⟩
  intro 𝒳 _ P _ F G hFG hFm hF01 hcov n hn t ht
  by_cases hsmall : t < t0
  · exact tail_small_le P _ ht hsmall (le_max_right _ _) (by positivity)
  push Not at hsmall
  have ht2 : 2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
  have htK : 1 / K + 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
  have hLM : 320 * M ≤ t ^ κ :=
    tail_le_rpow hκ0 (by positivity) (le_trans (le_max_right _ _) hsmall)
  have hGcov : HasPolyEmpiricalCovering G K V := fun N z ε h1 h2 => by
    obtain ⟨T, hT, hTf⟩ := hcov N z ε h1 h2
    exact ⟨T, hT, fun f hf => hTf f (hFG.1 hf)⟩
  have hlarge := tail_large_le P hFG.2.1 (fun g hg => hFm g (hFG.1 hg))
    (fun g hg => hF01 g (hFG.1 hg)) hK hV hκ0 hGcov hn ht2 htK hLM
  have hsep := measure_lt_iSup_abs_empProc_le_of_pointwiseSeparable P hFG
    (fun f hf => memLp_two_of_unit (hFm f hf) (hF01 f hf)) hn ht.le
  exact tail_assemble hsep hlarge (by positivity) (tail_rpow_le (by linarith) hK hκδ)
    (by positivity) (by positivity) (by linarith) (le_max_left _ _)

omit [MeasurableSpace 𝒳] in
/-- A single measurable `[0, 1]`-valued function has polynomial empirical covering numbers with
`K = 1`, `V = 0`. -/
theorem hasPolyEmpiricalCovering_singleton (f : 𝒳 → ℝ) :
    HasPolyEmpiricalCovering ({f} : Set (𝒳 → ℝ)) 1 0 := by
  intro N z ε hε _
  refine ⟨{fun i => f (z i)}, by simp, fun g hg => ⟨fun i => f (z i), Finset.mem_singleton_self _,
    ?_⟩⟩
  rw [Set.mem_singleton_iff] at hg
  subst hg
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  positivity

/-- Non-vacuity of **Theorem 2.14.28**: for a single measurable function `f : 𝒳 → [0, 1]`
(`K = 1`, `V = 0`, `δ = 1`), `P(|𝔾ₙ f| > t) ≤ C (1 ∨ t) e^{−2t²}`, which is below `1` for large
`t`. The class is a single function with `V = 0`, so polynomial covering numbers and chaining
with `V > 0` are not exercised by this example. -/
example {𝒳 : Type} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P)
          {y | t < ⨆ g : ({f} : Set (𝒳 → ℝ)), |empProc P (g : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * max 1 t ^ (3 * (0 : ℝ) + 1) * exp (-(2 * t ^ 2))) := by
  obtain ⟨C, hC, h⟩ := measure_lt_iSup_abs_empProc_le_polyCovering (K := 1) (V := 0) (δ := 1)
    one_pos le_rfl one_pos
  refine ⟨C, hC, fun n hn t ht => h P {f} {f} ?_ (by simpa using hf) (by simpa using hb)
    (hasPolyEmpiricalCovering_singleton f) n hn t ht⟩
  refine isPointwiseSeparable_of_forall subset_rfl (Set.countable_singleton f)
    fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun z => tendsto_const_nhds⟩

end EmpiricalProcess.SamplingWithoutReplacement
