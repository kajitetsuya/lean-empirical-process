/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BetaNorm
import DependentEmpiricalProcess.FiniteMaximal
import EmpiricalProcess.Bracketing.Chaining

/-!
# Chaining with brackets for absolutely regular sequences

* `IsAbsolutelyRegular`: a process whose past and future at a gap `k` are absolutely regular with coefficient `b k`.
* `centeredSum`: the centered partial sum of `f (X i)`.
* `lintegral_iSup_centeredSum_le`: the maximal inequality for finitely many functions of norm at most `s` that are
  bounded by the truncation level.
* `exists_chain_bound`: the chaining bound for a sequence of bracket covers, with adaptive truncation.
-/

open MeasureTheory ProbabilityTheory Set StrongMixing EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝒳 : Type*} [MeasurableSpace 𝒳]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ}

/-- The process `X` is adapted to the past `𝒢` and to the future `ℱ`, and the past up to time `t` and the future from
time `t + k` on are absolutely regular with coefficient `b k`. Stationarity is not assumed. -/
structure IsAbsolutelyRegular (μ : Measure Ω) (𝒢 ℱ : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → 𝒳) (b : ℕ → ℝ) : Prop where
  past_mono : Monotone 𝒢
  past_le : ∀ t, 𝒢 t ≤ mΩ
  future_anti : Antitone ℱ
  future_le : ∀ t, ℱ t ≤ mΩ
  measurable_past : ∀ i, Measurable[𝒢 i] (X i)
  measurable_future : ∀ i, Measurable[ℱ i] (X i)
  mixing : ∀ t k, AbsolutelyRegularLE μ (𝒢 t) (ℱ (t + k)) (b k)
  rate_anti : Antitone b
  rate_le_one : ∀ k, b k ≤ 1

namespace IsAbsolutelyRegular

variable (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
include hX

theorem measurable (i : ℕ) : Measurable (X i) := (hX.measurable_past i).mono (hX.past_le i) le_rfl

theorem rate_nonneg (k : ℕ) : 0 ≤ b k := (hX.mixing 0 k).nonneg

end IsAbsolutelyRegular

/-- The centered partial sum `∑_{i < n} (f (X i) - E f (X i))`. -/
noncomputable def centeredSum (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (n : ℕ) (f : 𝒳 → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (f (X i ω) - ∫ ω, f (X i ω) ∂μ)

theorem measurable_centeredSum (hX : ∀ i, Measurable (X i)) (n : ℕ) {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable (centeredSum μ X n f) :=
  Finset.measurable_fun_sum _ fun i _ => (hf.comp (hX i)).sub_const _

section Linear

variable {f g h : 𝒳 → ℝ} {n : ℕ}

omit [MeasurableSpace 𝒳] in
theorem centeredSum_add (hf : ∀ i, Integrable (fun ω => f (X i ω)) μ) (hg : ∀ i, Integrable (fun ω => g (X i ω)) μ)
    (ω : Ω) : centeredSum μ X n (fun x => f x + g x) ω = centeredSum μ X n f ω + centeredSum μ X n g ω := by
  simp only [centeredSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (hf i) (hg i)]; ring

omit [MeasurableSpace 𝒳] in
theorem centeredSum_sub (hf : ∀ i, Integrable (fun ω => f (X i ω)) μ) (hg : ∀ i, Integrable (fun ω => g (X i ω)) μ)
    (ω : Ω) : centeredSum μ X n (fun x => f x - g x) ω = centeredSum μ X n f ω - centeredSum μ X n g ω := by
  simp only [centeredSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (hf i) (hg i)]; ring

omit [MeasurableSpace 𝒳] in
theorem centeredSum_sum {ι : Type*} (s : Finset ι) {f : ι → 𝒳 → ℝ}
    (hf : ∀ j ∈ s, ∀ i, Integrable (fun ω => f j (X i ω)) μ) (ω : Ω) :
    centeredSum μ X n (fun x => ∑ j ∈ s, f j x) ω = ∑ j ∈ s, centeredSum μ X n (f j) ω := by
  simp only [centeredSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j hj => hf j hj i, Finset.sum_sub_distrib]

omit [MeasurableSpace 𝒳] in
/-- The centered sum of a dominated function, in terms of the sum of the bound. -/
theorem eNorm_centeredSum_le (hgh : ∀ x, |g x| ≤ h x) (ω : Ω) :
    ‖centeredSum μ X n g ω‖ₑ ≤
      ∑ i ∈ Finset.range n, ‖h (X i ω)‖ₑ + ∑ i ∈ Finset.range n, ∫⁻ ω, ‖h (X i ω)‖ₑ ∂μ := by
  have h0 : ∀ x, 0 ≤ h x := fun x => (abs_nonneg _).trans (hgh x)
  have hle : ∀ x, ‖g x‖ₑ ≤ ‖h x‖ₑ := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h0 x)]
    exact ENNReal.ofReal_le_ofReal (hgh x)
  refine (eNorm_sum_le _ _).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => eNorm_sub_le.trans (add_le_add (hle _) ?_)
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => hle _)

omit [MeasurableSpace 𝒳] in
/-- The centered sum of a dominated function, in terms of the centered sum of the bound. -/
theorem abs_centeredSum_le_add (hh : ∀ i, Integrable (fun ω => h (X i ω)) μ) (hgh : ∀ x, |g x| ≤ h x) (ω : Ω) :
    |centeredSum μ X n g ω| ≤ |centeredSum μ X n h ω| + 2 * ∑ i ∈ Finset.range n, ∫ ω, h (X i ω) ∂μ := by
  have h2 : |centeredSum μ X n g ω| ≤ ∑ i ∈ Finset.range n, (h (X i ω) + ∫ ω, h (X i ω) ∂μ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (abs_sub _ _).trans
      (add_le_add (hgh _) ?_))
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hh i)
      (.of_forall fun ω => hgh _))
  refine h2.trans (le_trans (le_of_eq ?_) (add_le_add (le_abs_self _) le_rfl))
  rw [centeredSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [MeasurableSpace 𝒳] in
/-- The centered sum of a dominated function, in terms of the centered sum of the bound, with extended norms. -/
theorem eNorm_centeredSum_le_add (hh : ∀ i, Integrable (fun ω => h (X i ω)) μ) (hgh : ∀ x, |g x| ≤ h x) (ω : Ω) :
    ‖centeredSum μ X n g ω‖ₑ ≤
      ‖centeredSum μ X n h ω‖ₑ + 2 * ∑ i ∈ Finset.range n, ∫⁻ ω, ‖h (X i ω)‖ₑ ∂μ := by
  have h0 : ∀ x, 0 ≤ h x := fun x => (abs_nonneg _).trans (hgh x)
  have hm : ∀ i, 0 ≤ ∫ ω, h (X i ω) ∂μ := fun i => integral_nonneg fun ω => h0 _
  have h1 := abs_centeredSum_le_add (n := n) hh hgh ω
  have h3 : ∀ i, ∫⁻ ω, ‖h (X i ω)‖ₑ ∂μ = ENNReal.ofReal (∫ ω, h (X i ω) ∂μ) := fun i => by
    rw [ofReal_integral_eq_lintegral_ofReal (hh i) (.of_forall fun ω => h0 _)]
    exact lintegral_congr fun ω => by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h0 _)]
  simp only [h3]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hm i, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hm i))]
  exact ENNReal.ofReal_le_ofReal h1

end Linear

variable [IsProbabilityMeasure μ]

/-- **Maximal inequality for finitely many functions** of an absolutely regular process. The functions have norm at most
`s` and are bounded by the truncation level. -/
theorem lintegral_iSup_centeredSum_le (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → 𝒳 → ℝ} {s L : ℝ} {n r : ℕ} (hs : 0 < s) (hL : 1 + Real.log (2 * Fintype.card ι) ≤ L)
    (hr : IsBlockLength b L n r) (hg : ∀ j, Measurable (g j)) (hga : ∀ j x, |g j x| ≤ truncLevel s L n r)
    (hgs : ∀ j i, betaNormSq (μ.map (X i)) b (g j) ≤ ENNReal.ofReal (s ^ 2)) :
    ∫⁻ ω, ⨆ j, ‖centeredSum μ X n (g j) ω‖ₑ ∂μ ≤ ENNReal.ofReal (36 * (s * √(n * L))) := by
  have hL1 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ 2 * Fintype.card ι := by
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      linarith
    linarith [Real.log_nonneg h1]
  have hL0 : 0 < L := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hr.one_le.trans hr.le_nat
  set a := truncLevel s L n r with ha
  have ha0 : 0 < a := truncLevel_pos hs hL1 hr
  have hmean : ∀ i j, |∫ ω, g j (X i ω) ∂μ| ≤ a := fun i j => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => g j (X i ω)) (C := a)
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hga j _)
    simpa using this
  have hI : ∀ i j, Integrable (fun ω => g j (X i ω)) μ := fun i j =>
    .of_bound ((hg j).comp (hX.measurable i)).aestronglyMeasurable a (.of_forall fun ω => hga j _)
  have key := lintegral_iSup_sum_le_of_absolutelyRegular (μ := μ) (𝒢 := 𝒢) (ℱ := ℱ) (b := b r) (a := 2 * a)
    (V := 4 * s ^ 2) (L := L) (q := r) (n := n) (ξ := fun i ω j => g j (X i ω) - ∫ ω, g j (X i ω) ∂μ)
    hX.past_mono hX.past_le hX.future_anti
    (fun i => @measurable_pi_iff _ _ _ (𝒢 i) _ _ |>.2 fun j => ((hg j).comp (hX.measurable_past i)).sub_const _)
    (fun i => @measurable_pi_iff _ _ _ (ℱ i) _ _ |>.2 fun j => ((hg j).comp (hX.measurable_future i)).sub_const _)
    hr.one_le (hX.rate_nonneg r) (fun t => hX.mixing t r) (by positivity)
    (fun i ω j => (abs_sub _ _).trans (by linarith [hga j (X i ω), hmean i j]))
    (fun i j => by rw [integral_sub (hI i j) (integrable_const _)]; simp) (by positivity)
    (fun i m j _ => by
      have := integral_sum_sub_sq_le (μ := μ) (Y := fun i ω => g j (X i ω)) (a := a) (s := s) hX.past_le hX.future_le
        (fun i => (hg j).comp (hX.measurable_past i)) (fun i => (hg j).comp (hX.measurable_future i)) hX.mixing
        (fun i ω => hga j _) (fun i => by rw [← betaNormSq_map (hX.measurable i) (hg j)]; exact hgs j i)
        (Finset.Ico i (i + m))
      simpa using this)
    hL hr.le_nat
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hra : r * a * L = 2 * (s * √(n * L)) := by
    have h1 : √(n * L) = √(n / L) * L := by
      rw [show (n : ℝ) * L = n / L * L ^ 2 by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hL0.le]
    rw [h1, ha, truncLevel]; field_simp
  have h1 : √(2 * n * (4 * s ^ 2) * L) ≤ 3 * (s * √(n * L)) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have : 0 ≤ n * s ^ 2 * L := by positivity
    linarith
  have h2 : 4 * n * (2 * a) * b r ≤ 8 * (r * a * L) := by
    have h3 := hr.rate_le
    rw [le_div_iff₀ hn0] at h3
    nlinarith
  have h4 : 2 * r * (2 * a) * L = 4 * (r * a * L) := by ring
  linarith

/-! ### The chaining bound -/

section Chain

variable {F : Set (𝒳 → ℝ)} {C : BracketChain F} {s L : ℕ → ℝ} {r : ℕ → ℕ} {n : ℕ}

/-- **The chaining bound.** For a chain of bracket covers with bracket norms at most `s q` at level `q`, the centered
sums of `f - π₀ f` are bounded, uniformly in `f ∈ F`, by a measurable function whose mean is at most a multiple of
`√n ∑_{q ≤ Q} s q √(L (q + 1))` plus `2 n s Q`, plus the contribution of the brackets of level zero above the first
truncation level. -/
theorem exists_chain_bound (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f)
    (hCm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i)) (hs : ∀ q, 0 < s q)
    (hCs : ∀ q j i, betaNormSq (μ.map (X i)) b (C.u q j - C.l q j) ≤ ENNReal.ofReal (s q ^ 2))
    (hL : ∀ q, 1 + Real.log (2 * Fintype.card (Tup C.N q)) ≤ L q) (hLm : Monotone L)
    (hr : ∀ q, IsBlockLength b (L q) n (r q)) (Q : ℕ) :
    ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧ (∀ (f : F) ω, ‖centeredSum μ X n (fun x => f.1 x - C.proj 0 f x) ω‖ₑ ≤ Ψ ω) ∧
      ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (73 * ∑ q ∈ Finset.range (Q + 1), s q * √(n * L (q + 1)) + 2 * (n * s Q)) +
        2 * ∑ k : Fin (C.N 0), ∑ i ∈ Finset.range n,
          ∫⁻ x in {x | truncLevel (s 0) (L 1) n (r 1) < |(C.u 0 k - C.l 0 k) x|}, ‖(C.u 0 k - C.l 0 k) x‖ₑ
            ∂(μ.map (X i)) := by
  classical
  obtain ⟨f₀, hf₀⟩ := hne
  -- the truncation levels
  set t : ℕ → ℝ := fun q => truncLevel (s q) (L (q + 1)) n (r (q + 1)) with ht
  have hcard : ∀ q, (1 : ℝ) ≤ Fintype.card (Tup C.N q) := fun q => by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨C.idx q ⟨f₀, hf₀⟩⟩
  have hL1 : ∀ q, 1 ≤ L q := fun q => by
    linarith [hL q, Real.log_nonneg (show 1 ≤ 2 * (Fintype.card (Tup C.N q) : ℝ) by linarith [hcard q])]
  have ht0 : ∀ q, 0 < t q := fun q => truncLevel_pos (hs q) (hL1 _) (hr _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hr 0).one_le.trans (hr 0).le_nat
  have hPi : ∀ i, IsProbabilityMeasure (μ.map (X i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX.measurable i).aemeasurable).2 inferInstance
  have hwm := fun q k => BracketChain.measurable_width hCm q k
  -- the classes of cells
  let K : ℕ → Type := fun q => {k : Tup C.N q // C.Realized q k}
  have hKf : ∀ q, Fintype (K q) := fun q => Fintype.ofFinite _
  have hKn : ∀ q, Nonempty (K q) := fun q => ⟨⟨C.idx q ⟨f₀, hf₀⟩, ⟨f₀, hf₀⟩, rfl⟩⟩
  have hKL : ∀ q, 1 + Real.log (2 * Fintype.card (K q)) ≤ L q := fun q => by
    refine le_trans ?_ (hL q)
    have h1 : (Fintype.card (K q) : ℝ) ≤ Fintype.card (Tup C.N q) := by
      exact_mod_cast Fintype.card_le_of_injective _ Subtype.val_injective
    have h2 : (0 : ℝ) < Fintype.card (K q) := by exact_mod_cast Fintype.card_pos
    gcongr
  -- the widths
  have hws : ∀ q (f : F) i, betaNormSq (μ.map (X i)) b (C.width q (C.idx q f)) ≤ ENNReal.ofReal (s q ^ 2) :=
    fun q f i => (betaNormSq_mono_ae (.of_forall fun x => by
      rw [abs_of_nonneg (C.width_idx_nonneg q f x)]
      exact (C.width_idx_le q f x).trans (le_abs_self _))).trans (hCs q (C.cell q f) i)
  have hwn : ∀ q (f : F) i, betaNorm (μ.map (X i)) b (C.width q (C.idx q f)) ≤ ENNReal.ofReal (s q) :=
    fun q f i => (betaNorm_le_ofReal_iff (hs q).le).2 (hws q f i)
  have hwi : ∀ q (f : F) i, Integrable (fun ω => C.width q (C.idx q f) (X i ω)) μ := fun q f i =>
    ((memLp_two_of_betaNorm_ne_top (hwm q _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hwn q f i))).integrable
      one_le_two).comp_measurable (hX.measurable i)
  -- integrals of the pieces
  have hint : ∀ {g : 𝒳 → ℝ} q (f : F), Measurable g → (∀ x, |g x| ≤ C.width q (C.idx q f) x) →
      ∀ i, Integrable (fun ω => g (X i ω)) μ := fun {g} q f hg h i =>
    (hwi q f i).mono' (hg.comp (hX.measurable i)).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h _)
  have hB0 : ∀ q (f : F) x, 0 ≤ C.termB t q (C.idx q f) x := fun q f x =>
    mul_nonneg (C.width_idx_nonneg q f x) (C.indB_nonneg t q _ x)
  have hA0 : ∀ q (f : F) x, 0 ≤ C.termA t q (C.idx q f) x := fun q f x =>
    mul_nonneg (C.width_idx_nonneg q f x) (C.indA_nonneg t q _ x)
  have hBw : ∀ q (f : F) x, |C.termB t q (C.idx q f) x| ≤ C.width q (C.idx q f) x := fun q f x => by
    rw [abs_of_nonneg (hB0 q f x)]
    exact mul_le_of_le_one_right (C.width_idx_nonneg q f x) (C.indB_le_one t q _ x)
  have hAw : ∀ q (f : F) x, |C.termA t q (C.idx q f) x| ≤ C.width q (C.idx q f) x := fun q f x => by
    rw [abs_of_nonneg (hA0 q f x)]
    exact mul_le_of_le_one_right (C.width_idx_nonneg q f x) (C.indA_le_one t q _ x)
  have hlw : ∀ q (f : F) x, |C.link t q (C.idx q f) x| ≤ C.width (q - 1) (C.idx (q - 1) f) x := fun q f x =>
    (C.abs_link_le t q f x).trans
      (mul_le_of_le_one_right (C.width_idx_nonneg _ f x) (C.indA_le_one t _ _ x))
  have hBm := fun q k => BracketChain.measurable_termB t hCm q k
  have hAm := fun q k => BracketChain.measurable_termA t hCm q k
  have hlm := fun q k => BracketChain.measurable_link t hFm hCm q k
  -- the mean of the part above the truncation level
  have hBset : ∀ q (k : Tup C.N q) x, ‖C.termB t q k x‖ₑ ≤
      {x | t q < |C.width q k x|}.indicator (fun x => ‖C.width q k x‖ₑ) x := fun q k x => by
    by_cases hx : t q < C.width q k x
    · rw [indicator_of_mem (show x ∈ {x | t q < |C.width q k x|} from hx.trans_le (le_abs_self _)),
        BracketChain.termB, eNorm_mul]
      refine mul_le_of_le_one_right' ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (C.indB_nonneg t q k x)]
      exact ENNReal.ofReal_le_one.2 (C.indB_le_one t q k x)
    · simp [BracketChain.termB, BracketChain.indB, hx]
  have hBmean : ∀ q (f : F), 2 * ∑ i ∈ Finset.range n, ∫⁻ ω, ‖C.termB t q (C.idx q f) (X i ω)‖ₑ ∂μ ≤
      ENNReal.ofReal (s q * √(n * L (q + 1))) := fun q f => by
    have h1 : ∀ i, ∫⁻ ω, ‖C.termB t q (C.idx q f) (X i ω)‖ₑ ∂μ ≤ ENNReal.ofReal (s q * √(L (q + 1) / n) / 2) :=
      fun i => by
        have hS : MeasurableSet {x | t q < |C.width q (C.idx q f) x|} :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp (hwm q _))
        rw [← lintegral_map (hBm q _).eNorm (hX.measurable i)]
        refine (lintegral_mono (hBset q _)).trans ?_
        rw [lintegral_indicator hS]
        exact setLIntegral_lt_le_of_isBlockLength hX.rate_anti (hs q) (hL1 _) (hr _) (hwm q _) (hws q f i)
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h1 i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul hn0.le, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have h2 : √(n * L (q + 1)) = n * √(L (q + 1) / n) := by
      rw [show (n : ℝ) * L (q + 1) = n ^ 2 * (L (q + 1) / n) by field_simp, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hn0.le]
    rw [h2]; ring
  have hAmean : ∀ q (f : F), 2 * ∑ i ∈ Finset.range n, ∫⁻ ω, ‖C.termA t q (C.idx q f) (X i ω)‖ₑ ∂μ ≤
      ENNReal.ofReal (2 * (n * s q)) := fun q f => by
    have h1 : ∀ i, ∫⁻ ω, ‖C.termA t q (C.idx q f) (X i ω)‖ₑ ∂μ ≤ ENNReal.ofReal (s q) := fun i => by
      rw [← lintegral_map (hAm q _).eNorm (hX.measurable i)]
      refine (lintegral_mono fun x => ?_).trans ((lintegral_eNorm_le_betaNorm (hwm q _)).trans (hwn q f i))
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hAw q f x).trans (le_abs_self _))
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h1 i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul hn0.le, ← ENNReal.ofReal_mul (by norm_num)]
  -- the maximal inequalities
  have hmaxB : ∀ p, ∫⁻ ω, ⨆ k : K (p + 1), ‖centeredSum μ X n (C.termB t (p + 1) k.1) ω‖ₑ ∂μ ≤
      ENNReal.ofReal (36 * (s p * √(n * L (p + 1)))) := fun p => by
    refine lintegral_iSup_centeredSum_le hX (hs p) (hKL _) (hr _) (fun k => hBm _ _) (fun k x => ?_) fun k i => ?_
    · obtain ⟨_, f, rfl⟩ := k
      rw [abs_of_nonneg (hB0 _ f x)]
      exact C.width_mul_indB_le t (Nat.le_add_left 1 p) (ht0 p).le f x
    · obtain ⟨_, f, rfl⟩ := k
      refine (betaNormSq_mono_ae (.of_forall fun x => ?_)).trans (hws p f i)
      exact (hBw _ f x).trans ((C.width_idx_le_pred (p + 1) f x).trans (le_abs_self _))
  have hmaxl : ∀ p, ∫⁻ ω, ⨆ k : K (p + 1), ‖centeredSum μ X n (C.link t (p + 1) k.1) ω‖ₑ ∂μ ≤
      ENNReal.ofReal (36 * (s p * √(n * L (p + 1)))) := fun p => by
    refine lintegral_iSup_centeredSum_le hX (hs p) (hKL _) (hr _) (fun k => hlm _ _) (fun k x => ?_) fun k i => ?_
    · obtain ⟨_, f, rfl⟩ := k
      exact C.abs_link_le_of_nonneg t (p + 1) (ht0 p).le f x
    · obtain ⟨_, f, rfl⟩ := k
      refine (betaNormSq_mono_ae (.of_forall fun x => ?_)).trans (hws p f i)
      exact (hlw (p + 1) f x).trans (le_abs_self _)
  have hmaxA : ∫⁻ ω, ⨆ k : K Q, ‖centeredSum μ X n (C.termA t Q k.1) ω‖ₑ ∂μ ≤
      ENNReal.ofReal (36 * (s Q * √(n * L (Q + 1)))) := by
    refine lintegral_iSup_centeredSum_le hX (hs Q) ((hKL _).trans (hLm Q.le_succ)) (hr _) (fun k => hAm _ _)
      (fun k x => ?_) fun k i => ?_
    · obtain ⟨_, f, rfl⟩ := k
      rw [abs_of_nonneg (hA0 _ f x)]
      exact C.width_mul_indA_le_of_nonneg t (ht0 Q).le _ x
    · obtain ⟨_, f, rfl⟩ := k
      exact (betaNormSq_mono_ae (.of_forall fun x => (hAw _ f x).trans (le_abs_self _))).trans (hws Q f i)
  -- the bound
  let e : Fin (C.N 0) → 𝒳 → ℝ≥0∞ := fun k => {x | t 0 < |(C.u 0 k - C.l 0 k) x|}.indicator
    fun x => ‖(C.u 0 k - C.l 0 k) x‖ₑ
  have hwbm : ∀ k, Measurable (C.u 0 k - C.l 0 k) := fun k => (hCm 0 k).2.sub (hCm 0 k).1
  have hes : ∀ k, MeasurableSet {x | t 0 < |(C.u 0 k - C.l 0 k) x|} := fun k =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hwbm k))
  have hem : ∀ k, Measurable (e k) := fun k => (hwbm k).eNorm.indicator (hes k)
  let A : ℕ → ℝ := fun q => s q * √(n * L (q + 1))
  have hA0' : ∀ q, 0 ≤ A q := fun q => mul_nonneg (hs q).le (Real.sqrt_nonneg _)
  let Ψ₀ : Ω → ℝ≥0∞ := fun ω => ∑ k, ∑ i ∈ Finset.range n, e k (X i ω) +
    ∑ k, ∑ i ∈ Finset.range n, ∫⁻ x, e k x ∂(μ.map (X i))
  let Ψ₁ : ℕ → Ω → ℝ≥0∞ := fun p ω => (⨆ k : K (p + 1), ‖centeredSum μ X n (C.termB t (p + 1) k.1) ω‖ₑ) +
    ENNReal.ofReal (A (p + 1)) + ⨆ k : K (p + 1), ‖centeredSum μ X n (C.link t (p + 1) k.1) ω‖ₑ
  let Ψ₂ : Ω → ℝ≥0∞ := fun ω => (⨆ k : K Q, ‖centeredSum μ X n (C.termA t Q k.1) ω‖ₑ) +
    ENNReal.ofReal (2 * (n * s Q))
  have hsupm : ∀ {ι : Type} [Finite ι] {g : ι → 𝒳 → ℝ}, (∀ k, Measurable (g k)) →
      Measurable fun ω => ⨆ k, ‖centeredSum μ X n (g k) ω‖ₑ := fun hg =>
    .iSup fun k => (measurable_centeredSum hX.measurable n (hg k)).eNorm
  have hΨ₀m : Measurable Ψ₀ := (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun i _ =>
    (hem k).comp (hX.measurable i)).add_const _
  have hΨ₁m : ∀ p, Measurable (Ψ₁ p) := fun p =>
    ((hsupm fun k : K (p + 1) => hBm _ k.1).add_const _).add (hsupm fun k : K (p + 1) => hlm _ k.1)
  have hΨ₂m : Measurable Ψ₂ := (hsupm fun k : K Q => hAm _ k.1).add_const _
  refine ⟨fun ω => Ψ₀ ω + ∑ p ∈ Finset.range Q, Ψ₁ p ω + Ψ₂ ω,
    (hΨ₀m.add (Finset.measurable_fun_sum _ fun p _ => hΨ₁m p)).add hΨ₂m, fun f ω => ?_, ?_⟩
  · -- the decomposition
    let p1 : ℕ → 𝒳 → ℝ := fun q x => (f.1 x - C.proj q f x) * C.indB t q (C.idx q f) x
    let p3 : 𝒳 → ℝ := fun x => (f.1 x - C.proj Q f x) * C.indA t Q (C.idx Q f) x
    have hp1 : ∀ q x, |p1 q x| ≤ C.termB t q (C.idx q f) x := fun q x => C.abs_sub_proj_mul_indB_le t q f x
    have hp3 : ∀ x, |p3 x| ≤ C.termA t Q (C.idx Q f) x := fun x => C.abs_sub_proj_mul_indA_le t Q f x
    have hp1i : ∀ q i, Integrable (fun ω => p1 q (X i ω)) μ := fun q =>
      hint q f (BracketChain.measurable_sub_proj_mul_indB t hFm hCm q f)
        fun x => (hp1 q x).trans ((le_abs_self _).trans (hBw q f x))
    have hp3i : ∀ i, Integrable (fun ω => p3 (X i ω)) μ :=
      hint Q f (BracketChain.measurable_sub_proj_mul_indA t hFm hCm Q f)
        fun x => (hp3 x).trans ((le_abs_self _).trans (hAw Q f x))
    have hli : ∀ p i, Integrable (fun ω => C.link t (p + 1) (C.idx (p + 1) f) (X i ω)) μ := fun p =>
      hint p f (hlm _ _) (hlw (p + 1) f)
    have hBi : ∀ q i, Integrable (fun ω => C.termB t q (C.idx q f) (X i ω)) μ := fun q => hint q f (hBm _ _) (hBw q f)
    have hAi : ∀ i, Integrable (fun ω => C.termA t Q (C.idx Q f) (X i ω)) μ := hint Q f (hAm _ _) (hAw Q f)
    have hdec : (fun x => f.1 x - C.proj 0 f x) = fun x => (p1 0 x +
        ∑ p ∈ Finset.range Q, (p1 (p + 1) x + C.link t (p + 1) (C.idx (p + 1) f) x)) + p3 x := by
      funext x
      have h1 : ∑ q ∈ Finset.Ico 1 (Q + 1),
          (C.proj q f x - C.proj (q - 1) f x) * C.indA t (q - 1) (C.idx (q - 1) f) x =
          ∑ p ∈ Finset.range Q, C.link t (p + 1) (C.idx (p + 1) f) x := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun p _ => congrArg (fun q => C.link t q (C.idx q f) x) (add_comm 1 p)
      rw [C.sub_proj_zero_eq t f Q x, Finset.sum_range_succ', h1, Finset.sum_add_distrib]
      simp only [p1, p3]
      ring
    have hsumi : ∀ i, Integrable (fun ω => ∑ p ∈ Finset.range Q,
        (p1 (p + 1) (X i ω) + C.link t (p + 1) (C.idx (p + 1) f) (X i ω))) μ := fun i =>
      integrable_finsetSum _ fun p _ => (hp1i _ i).add (hli p i)
    let p2 : 𝒳 → ℝ := fun x => ∑ p ∈ Finset.range Q, (p1 (p + 1) x + C.link t (p + 1) (C.idx (p + 1) f) x)
    rw [hdec, centeredSum_add (f := fun x => p1 0 x + p2 x) (g := p3) (fun i => (hp1i 0 i).add (hsumi i)) hp3i,
      centeredSum_add (f := p1 0) (g := p2) (hp1i 0) hsumi,
      centeredSum_sum (f := fun p x => p1 (p + 1) x + C.link t (p + 1) (C.idx (p + 1) f) x) (Finset.range Q)
        fun p _ i => (hp1i (p + 1) i).add (hli p i)]
    refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · -- level zero
      refine (eNorm_centeredSum_le (hp1 0) ω).trans ?_
      have h1 : ∀ x, ‖C.termB t 0 (C.idx 0 f) x‖ₑ ≤ e (C.cell 0 f) x := fun x => by
        refine (hBset 0 _ x).trans ?_
        have h2 := C.width_idx_nonneg 0 f x
        have h3 := C.width_idx_le 0 f x
        have h4 : |C.width 0 (C.idx 0 f) x| ≤ |(C.u 0 (C.cell 0 f) - C.l 0 (C.cell 0 f)) x| := by
          rw [abs_of_nonneg h2]; exact h3.trans (le_abs_self _)
        by_cases hx : t 0 < |C.width 0 (C.idx 0 f) x|
        · rw [indicator_of_mem (by exact hx)]
          simp only [e]
          rw [indicator_of_mem (by exact hx.trans_le h4), Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal h4
        · rw [indicator_of_notMem (by exact hx)]; exact zero_le
      refine add_le_add ?_ ?_
      · exact (Finset.sum_le_sum fun i _ => h1 _).trans
          (Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range n, e k (X i ω)) (fun _ _ => zero_le)
            (Finset.mem_univ (C.cell 0 f)))
      · refine (Finset.sum_le_sum fun i _ => (lintegral_mono fun ω => h1 (X i ω)).trans
          (lintegral_map (hem _) (hX.measurable i)).ge).trans ?_
        exact Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range n, ∫⁻ x, e k x ∂(μ.map (X i)))
          (fun _ _ => zero_le) (Finset.mem_univ (C.cell 0 f))
    · refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [centeredSum_add (f := p1 (p + 1)) (g := C.link t (p + 1) (C.idx (p + 1) f)) (hp1i _) (hli p)]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (eNorm_centeredSum_le_add (hBi _) (hp1 _) ω).trans (add_le_add ?_ (hBmean _ f))
        exact le_iSup (fun k : K (p + 1) => ‖centeredSum μ X n (C.termB t (p + 1) k.1) ω‖ₑ) ⟨_, f, rfl⟩
      · exact le_iSup (fun k : K (p + 1) => ‖centeredSum μ X n (C.link t (p + 1) k.1) ω‖ₑ) ⟨_, f, rfl⟩
    · refine (eNorm_centeredSum_le_add hAi hp3 ω).trans (add_le_add ?_ (hAmean _ f))
      exact le_iSup (fun k : K Q => ‖centeredSum μ X n (C.termA t Q k.1) ω‖ₑ) ⟨_, f, rfl⟩
  · -- the mean
    have h0 : ∫⁻ ω, Ψ₀ ω ∂μ = 2 * ∑ k, ∑ i ∈ Finset.range n, ∫⁻ x, e k x ∂(μ.map (X i)) := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, two_mul,
        lintegral_finsetSum (f := fun k ω => ∑ i ∈ Finset.range n, e k (X i ω)) _
          fun k _ => Finset.measurable_fun_sum _ fun i _ => (hem k).comp (hX.measurable i)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lintegral_finsetSum (f := fun i ω => e k (X i ω)) _ fun i _ => (hem k).comp (hX.measurable i)]
      exact Finset.sum_congr rfl fun i _ => (lintegral_map (hem k) (hX.measurable i)).symm
    have h1 : ∀ p, ∫⁻ ω, Ψ₁ p ω ∂μ ≤ ENNReal.ofReal (72 * A p + A (p + 1)) := fun p => by
      rw [lintegral_add_left ((hsupm fun k : K (p + 1) => hBm _ k.1).add_const _),
        lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      refine (add_le_add (add_le_add (hmaxB p) le_rfl) (hmaxl p)).trans (le_of_eq ?_)
      have := hA0' p; have := hA0' (p + 1)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have h2 : ∫⁻ ω, Ψ₂ ω ∂μ ≤ ENNReal.ofReal (36 * A Q + 2 * (n * s Q)) := by
      have := hA0' Q; have := hs Q
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hmaxA le_rfl
    have h3 : ∀ k i, ∫⁻ x, e k x ∂(μ.map (X i)) = ∫⁻ x in {x | t 0 < |(C.u 0 k - C.l 0 k) x|},
        ‖(C.u 0 k - C.l 0 k) x‖ₑ ∂(μ.map (X i)) := fun k i => lintegral_indicator (hes k) _
    rw [lintegral_add_right _ hΨ₂m, lintegral_add_left hΨ₀m, lintegral_finsetSum _ fun p _ => hΨ₁m p, h0]
    simp only [h3]
    rw [add_assoc, add_comm]
    refine add_le_add ?_ le_rfl
    refine (add_le_add (Finset.sum_le_sum fun p _ => h1 p) h2).trans ?_
    have h4 : ∀ p, 0 ≤ 72 * A p + A (p + 1) := fun p => by have := hA0' p; have := hA0' (p + 1); positivity
    have h5 : 0 ≤ 36 * A Q + 2 * (n * s Q) := by have := hA0' Q; have := hs Q; positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => h4 p, ← ENNReal.ofReal_add (Finset.sum_nonneg fun p _ => h4 p) h5]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : ∑ p ∈ Finset.range Q, A (p + 1) ≤ ∑ p ∈ Finset.range (Q + 1), A p := by
      rw [Finset.sum_range_succ' A Q]; linarith [hA0' 0]
    have h7 : ∑ p ∈ Finset.range (Q + 1), A p = ∑ p ∈ Finset.range Q, A p + A Q := Finset.sum_range_succ _ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ ≤ 73 * ∑ q ∈ Finset.range (Q + 1), A q + 2 * (n * s Q)
    linarith [hA0' Q]

end Chain

end DependentEmpiricalProcess
