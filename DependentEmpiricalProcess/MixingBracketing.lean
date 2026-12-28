/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.EntropyDonsker

/-!
# The Donsker theorem with brackets in `L₁` of the mixing measure

* `BracketLevels`: brackets of a class at every level, with sizes `A / 2 ^ j` in `L₁(Q)`.
* `BracketLevels.exists_cells_eventually_measure_le`: small oscillation on the brackets of one level.
* `exists_weakConv_empProcLInfOf_of_bracketing_lagSum`: the Donsker theorem below, for the measure of any coupling of blocks.
* `exists_weakConv_empProcLInfOf_of_bracketing_mixingMeasure`: **the Donsker theorem** for uniformly bounded classes with
  an entropy condition for the bracketing numbers in `L₁(Q)`, where `Q` is the mixing measure, for strictly stationary
  absolutely regular sequences with summable coefficients. In
  `exists_weakConv_empProcLInfOf_of_lintegral_bracketing_mixingMeasure` the entropy condition is an integral.

The class may be uncountable, and no measurability of suprema is assumed. For each sample size, the class is reduced to
finitely many members, one for each combination of brackets up to a fine level, and to finitely many bracket widths. The
maximal inequality applies to both, with constants that do not depend on their numbers.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess LongRunVariance StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} {X : ℕ → Ω → 𝒳} {T : Type*}
  {lag : ℕ → Measure 𝒳}

/-- Brackets of the functions `f t` at every level `j`, `N j` in number, of size at most `A / 2 ^ j` in `L₁(Q)`, with
values in `[-1/2, 1/2]`. -/
structure BracketLevels (Q : Measure 𝒳) (f : T → 𝒳 → ℝ) (A : ℝ) (N : ℕ → ℕ) where
  /-- The bracket of `f t` at level `j`. -/
  idx : ∀ j, T → Fin (N j)
  /-- The lower functions. -/
  lower : ∀ j, Fin (N j) → 𝒳 → ℝ
  /-- The upper functions. -/
  upper : ∀ j, Fin (N j) → 𝒳 → ℝ
  measurable_lower : ∀ j u, Measurable (lower j u)
  measurable_upper : ∀ j u, Measurable (upper j u)
  lower_le : ∀ j t x, lower j (idx j t) x ≤ f t x
  le_upper : ∀ j t x, f t x ≤ upper j (idx j t) x
  neg_half_le : ∀ j u x, -(1 / 2) ≤ lower j u x
  le_half : ∀ j u x, upper j u x ≤ 1 / 2
  integral_le : ∀ j t, ∫ x, (upper j (idx j t) x - lower j (idx j t) x) ∂Q ≤ A / 2 ^ j

namespace BracketLevels

variable {Q : Measure 𝒳} [IsFiniteMeasure Q] {f : T → 𝒳 → ℝ} {A : ℝ} {N : ℕ → ℕ} (B : BracketLevels Q f A N)

/-- The width of the bracket of `f t` at level `j`. -/
def width (j : ℕ) (u : Fin (N j)) (x : 𝒳) : ℝ := B.upper j u x - B.lower j u x

omit [IsFiniteMeasure Q] in
theorem measurable_width (j : ℕ) (u : Fin (N j)) : Measurable (B.width j u) := (B.measurable_upper j u).sub (B.measurable_lower j u)

omit [IsFiniteMeasure Q] in
theorem width_nonneg (j : ℕ) (t : T) (x : 𝒳) : 0 ≤ B.width j (B.idx j t) x := by
  have := B.lower_le j t x; have := B.le_upper j t x
  rw [width]; linarith

omit [IsFiniteMeasure Q] in
theorem width_le_one (j : ℕ) (u : Fin (N j)) (x : 𝒳) : B.width j u x ≤ 1 := by
  have := B.neg_half_le j u x; have := B.le_half j u x
  rw [width]; linarith

omit [IsFiniteMeasure Q] in
theorem isLevel (hA : 0 ≤ A) (j : ℕ) {H : ℝ} (hH : 1 + Real.log (2 * N j) ≤ H) :
    IsLevel Q (fun _ => 1) (fun t => B.width j (B.idx j t)) (A / 2 ^ j) H where
  measurable _ := B.measurable_width _ _
  nonneg t x := B.width_nonneg j t x
  le_envelope _ _ := B.width_le_one _ _ _
  integral_le t := B.integral_le j t
  exists_partition := ⟨N j, 0, le_rfl, by rw [zero_mul]; positivity, hH, fun ι s p => ⟨B.idx j, fun u v huv => by simp [huv]⟩⟩

omit [IsFiniteMeasure Q] in
theorem log_two_mul_le (hN : ∀ j, 1 ≤ N j) (j : ℕ) : 1 + Real.log (2 * N j) ≤ entropyNumber (cumulativeCard N) j := by
  have h1 : (1 : ℝ) ≤ N j := by exact_mod_cast hN j
  have h2 : (N j : ℝ) ≤ cumulativeCard N j := by exact_mod_cast le_cumulativeCard hN j
  rw [entropyNumber]; gcongr; nlinarith

/-- Restriction to a subfamily. -/
def comp {T' : Type*} (φ : T' → T) : BracketLevels Q (fun t => f (φ t)) A N where
  idx j t := B.idx j (φ t)
  lower := B.lower
  upper := B.upper
  measurable_lower := B.measurable_lower
  measurable_upper := B.measurable_upper
  lower_le j t := B.lower_le j (φ t)
  le_upper j t := B.le_upper j (φ t)
  neg_half_le := B.neg_half_le
  le_half := B.le_half
  integral_le j t := B.integral_le j (φ t)

/-- The approximation of `f t` by the lower functions, from level `k` on. -/
noncomputable def chaining (hA : 0 ≤ A) (hN : ∀ j, 1 ≤ N j) (k : ℕ) :
    ChainingLevels Q f (fun _ => 1) (A / 2 ^ k) fun j => entropyNumber (cumulativeCard N) (j + k) where
  N j := N (j + k)
  cell j := B.idx (j + k)
  center j := B.lower (j + k)
  err j t := B.width (j + k) (B.idx (j + k) t)
  measurable_center j u := B.measurable_lower _ _
  abs_sub_le j t x := by
    rw [abs_of_nonneg (sub_nonneg.2 (B.lower_le _ t x)), width]
    exact sub_le_sub_right (B.le_upper _ t x) _
  isLevel j := by
    have := B.isLevel hA (j + k) (log_two_mul_le hN (j + k))
    rwa [pow_add, mul_comm ((2 : ℝ) ^ j), ← div_div] at this
  log_le j := by
    have h1 : (1 : ℝ) ≤ N (j + k) := by exact_mod_cast hN (j + k)
    have h2 : (N (j + k) : ℝ) ≤ cumulativeCard N (j + k) := by exact_mod_cast le_cumulativeCard hN (j + k)
    rw [entropyNumber]; gcongr

/-- The smallest width of the brackets of `f t` up to level `K`. -/
noncomputable def minWidth (K : ℕ) (c : ∀ i : Fin (K + 1), Fin (N i)) (x : 𝒳) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (K + 1) => B.width i (c i) x

/-- The brackets of `f t` up to level `K`. -/
def code (K : ℕ) (t : T) : ∀ i : Fin (K + 1), Fin (N i) := fun i => B.idx i t

omit [IsFiniteMeasure Q] in
theorem measurable_minWidth (K : ℕ) (c : ∀ i : Fin (K + 1), Fin (N i)) : Measurable (B.minWidth K c) := by
  have h1 : B.minWidth K c = Finset.univ.inf' Finset.univ_nonempty fun i : Fin (K + 1) => B.width i (c i) := by
    ext x; rw [minWidth, Finset.inf'_apply]
  rw [h1]
  exact Finset.inf'_induction _ _ (fun f hf g hg => hf.inf hg) fun i _ => B.measurable_width _ _

omit [IsFiniteMeasure Q] in
theorem minWidth_nonneg (K : ℕ) (t : T) (x : 𝒳) : 0 ≤ B.minWidth K (B.code K t) x :=
  Finset.le_inf' _ _ fun i _ => B.width_nonneg i t x

omit [IsFiniteMeasure Q] in
theorem minWidth_le {K j : ℕ} (hj : j ≤ K) (t : T) (x : 𝒳) : B.minWidth K (B.code K t) x ≤ B.width j (B.idx j t) x :=
  Finset.inf'_le (fun i : Fin (K + 1) => B.width i (B.code K t i) x) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (K + 1)))

omit [IsFiniteMeasure Q] in
theorem abs_sub_le_minWidth {K : ℕ} {s t : T} (hst : B.code K s = B.code K t) (x : 𝒳) :
    |f s x - f t x| ≤ B.minWidth K (B.code K t) x := by
  refine Finset.le_inf' _ _ fun i _ => ?_
  have h1 : B.idx i s = B.idx i t := congrFun hst i
  have h2 := B.lower_le i s x; have h3 := B.le_upper i s x
  have h4 := B.lower_le i t x; have h5 := B.le_upper i t x
  rw [h1] at h2 h3
  rw [width, abs_le]; constructor <;> simp only [code] <;> linarith

omit [IsFiniteMeasure Q] in
/-- The approximation of the smallest widths, by zero up to level `K`, and by themselves afterwards. -/
theorem exists_chaining_minWidth [Nonempty T] (hA : 0 ≤ A) (hN : ∀ j, 1 ≤ N j) {k K : ℕ} (hkK : k ≤ K) :
    ∃ C : ChainingLevels Q (fun t => B.minWidth K (B.code K t)) (fun _ => 1) (A / 2 ^ k)
      (fun j => entropyNumber (cumulativeCard N) (j + k)), ∀ u x, C.center 0 u x = 0 := by
  classical
  let e := Fintype.equivFin (∀ i : Fin (K + 1), Fin (N i))
  have hcard : Fintype.card (∀ i : Fin (K + 1), Fin (N i)) = cumulativeCard N K := by
    rw [Fintype.card_pi, cumulativeCard, ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => Fintype.card_fin _
  have hpow : ∀ j, A / 2 ^ k / 2 ^ j = A / 2 ^ (j + k) := fun j => by rw [pow_add, mul_comm ((2 : ℝ) ^ j), div_div]
  have key : ∀ j, ∃ (n : ℕ) (c : T → Fin n) (a : Fin n → 𝒳 → ℝ) (d : T → 𝒳 → ℝ), (∀ u, Measurable (a u)) ∧
      (∀ t x, |B.minWidth K (B.code K t) x - a (c t) x| ≤ d t x) ∧
      IsLevel Q (fun _ => 1) d (A / 2 ^ k / 2 ^ j) (entropyNumber (cumulativeCard N) (j + k)) ∧
      1 + Real.log (2 * (n : ℝ) ^ 2) ≤ entropyNumber (cumulativeCard N) (j + k) ∧ (j = 0 → ∀ u x, a u x = 0) := fun j => by
    have h1 : (1 : ℝ) ≤ N (j + k) := by exact_mod_cast hN (j + k)
    have hlog : 1 + Real.log (2 * 1) ≤ entropyNumber (cumulativeCard N) (j + k) := by
      refine le_trans ?_ (log_two_mul_le hN (j + k))
      gcongr
    by_cases h : j + k ≤ K
    · refine ⟨1, fun _ => 0, fun _ _ => 0, fun t => B.width (j + k) (B.idx (j + k) t), fun _ => measurable_const, fun t x => ?_, ?_, ?_,
        fun _ _ _ => rfl⟩
      · rw [sub_zero, abs_of_nonneg (B.minWidth_nonneg K t x)]; exact B.minWidth_le h t x
      · rw [hpow]; exact B.isLevel hA (j + k) (log_two_mul_le hN (j + k))
      · simpa using hlog
    · refine ⟨_, fun t => e (B.code K t), fun u => B.minWidth K (e.symm u), fun _ _ => 0, fun u => B.measurable_minWidth K _,
        fun t x => by simp, ?_, ?_, fun hj => absurd (by omega) h⟩
      · exact {
          measurable := fun _ => measurable_const
          nonneg := fun _ _ => le_rfl
          le_envelope := fun _ _ => zero_le_one
          integral_le := fun _ => by rw [integral_zero]; positivity
          exists_partition := ⟨1, 0, le_rfl, by rw [zero_mul]; positivity, by simpa using hlog,
            fun ι s p => ⟨fun _ => 0, fun _ _ _ => by simp⟩⟩ }
      · rw [hcard, entropyNumber]
        have h2 : (cumulativeCard N K : ℝ) ≤ cumulativeCard N (j + k) := by
          exact_mod_cast monotone_cumulativeCard hN (show K ≤ j + k by omega)
        have h3 : (1 : ℝ) ≤ cumulativeCard N K := by exact_mod_cast one_le_cumulativeCard hN K
        gcongr
  choose n c a d h1 h2 h3 h4 h5 using key
  exact ⟨⟨n, c, a, d, h1, h2, h3, h4⟩, h5 0 rfl⟩

/-- **Small oscillation on the brackets of one level**, in mean. The cells and the sample size are the same for all
sequences `Y` with the marginal distribution of `X 0` and couplings with the same measures `lag`. -/
theorem exists_cells_forall_majorant {μ : Measure Ω} [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳] {X : ℕ → Ω → 𝒳}
    (hXm : Measurable (X 0)) [IsFiniteMeasure (lagSum μ X lag)] {f : T → 𝒳 → ℝ} {A : ℝ}
    (hf : ∀ t, Measurable (f t)) (B : BracketLevels (lagSum μ X lag) f A N) (hA : 0 < A) (hN : ∀ j, 1 ≤ N j)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (cell : T → Fin m) (n₀ : ℕ), ∀ n > n₀, ∀ Y : ℕ → Ω → 𝒳, (∀ i, Measurable (Y i)) →
      (∀ i, μ.map (Y i) = μ.map (X 0)) → HasBlockCoupling μ Y lag → ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧
        (∀ s t, cell s = cell t → ∀ ω, ‖centeredSum μ Y n (fun y => f s y - f t y) ω‖ₑ ≤ Ψ ω) ∧
        ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * √n) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨0, fun t => (hT.false t).elim, 0, fun n _ Y _ _ _ => ⟨0, measurable_const, fun s => (hT.false s).elim, by simp⟩⟩
  have hP : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have hsumC := summable_sqrt_entropyNumber_cumulativeCard hN hsum
  have hterm : ∀ k j, √(A / 2 ^ k / 2 ^ j * entropyNumber (cumulativeCard N) (j + k)) =
      √A * √(entropyNumber (cumulativeCard N) (j + k) / 2 ^ (j + k)) := fun k j => by
    rw [← Real.sqrt_mul hA.le, pow_add]; congr 1; field_simp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 207 * (√A * ∑' j, √(entropyNumber (cumulativeCard N) (j + k) / 2 ^ (j + k))) ≤ η / 8 := by
    have h1 := tendsto_sum_nat_add fun j : ℕ => √(entropyNumber (cumulativeCard N) j / 2 ^ j)
    have h2 := (((h1.const_mul √A).const_mul 207))
    simp only [mul_zero] at h2
    exact (h2.eventually (ge_mem_nhds (by positivity : 0 < η / 8))).exists
  have hsum' : Summable fun j => √(A / 2 ^ k / 2 ^ j * entropyNumber (cumulativeCard N) (j + k)) := by
    simp only [hterm]; exact ((summable_nat_add_iff k).2 hsumC).mul_left _
  obtain ⟨n₀, hn₀⟩ := exists_forall_lintegral_iSup_centeredSum_sub_center_le (μ := μ) (lag := lag) X (E := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl) (δ₀ := A / 2 ^ k) (by positivity)
    (H := fun j => entropyNumber (cumulativeCard N) (j + k))
    (fun i j hij => monotone_entropyNumber (monotone_cumulativeCard hN) (by omega)) (one_le_entropyNumber _ _) hsum'
  simp only [hterm, tsum_mul_left] at hn₀
  refine ⟨N k, B.idx k, n₀, fun n hn Y hYm hY hcp => ?_⟩
  have hid : ∀ i, μ.map (Y i) = μ.map (Y 0) := fun i => (hY i).trans (hY 0).symm
  have hPY : IsProbabilityMeasure (μ.map (Y 0)) := by rw [hY]; exact hP
  have hn0 : 0 < n := by omega
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  -- the fine level
  obtain ⟨K, hkK, hK⟩ : ∃ K ≥ k, n * (A / 2 ^ K) ≤ η / 8 * √n := by
    obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (n * A / (η / 8 * √n)) (one_lt_two (α := ℝ))
    refine ⟨max k K₀, le_max_left _ _, ?_⟩
    have h1 : (2 : ℝ) ^ K₀ ≤ 2 ^ max k K₀ := pow_le_pow_right₀ one_le_two (le_max_right _ _)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hK₀
    calc (n : ℝ) * A ≤ 2 ^ K₀ * (η / 8 * √n) := hK₀.le
      _ ≤ η / 8 * √n * 2 ^ max k K₀ := by rw [mul_comm]; gcongr
  -- one member for each combination of brackets
  let R := range (B.code K)
  let r : R → T := fun c => c.2.choose
  have hr : ∀ c : R, B.code K (r c) = c := fun c => c.2.choose_spec
  have hfb : ∀ t y, |f t y| ≤ 1 / 2 := fun t y => abs_le.2
    ⟨(B.neg_half_le 0 _ y).trans (B.lower_le 0 t y), (B.le_upper 0 t y).trans (B.le_half 0 _ y)⟩
  have hRne : Nonempty R := ⟨⟨_, mem_range_self (Classical.arbitrary T)⟩⟩
  obtain ⟨C, hC⟩ : ∃ C : ChainingLevels (lagSum μ X lag) (fun c => f (r c)) (fun _ => 1) (A / 2 ^ k)
      (fun j => entropyNumber (cumulativeCard N) (j + k)), ∀ c, C.center 0 (C.cell 0 c) = B.lower k (B.idx k (r c)) := by
    refine ⟨(B.comp r).chaining hA.le hN k, fun c => ?_⟩
    have h : ∀ m, m = k → B.lower m (B.idx m (r c)) = B.lower k (B.idx k (r c)) := by rintro _ rfl; rfl
    exact h _ (zero_add k)
  have hA1 := hn₀ n hn Y hYm hY hcp R (fun c => f (r c)) (fun c => hf _) C
  simp only [hC] at hA1
  have hdm : ∀ c : R, Measurable (B.minWidth K (B.code K (r c))) := fun c => B.measurable_minWidth K _
  obtain ⟨w, hw⟩ : ∃ w : R → 𝒳 → ℝ, ∀ c, w c = B.minWidth K (B.code K (r c)) := ⟨_, fun _ => rfl⟩
  have hD' : ∃ C : ChainingLevels (lagSum μ X lag) w (fun _ => 1) (A / 2 ^ k)
      (fun j => entropyNumber (cumulativeCard N) (j + k)), ∀ u x, C.center 0 u x = 0 := by
    rw [show w = fun c => (B.comp r).minWidth K ((B.comp r).code K c) from funext hw]
    exact (B.comp r).exists_chaining_minWidth hA.le hN hkK
  obtain ⟨D, hD⟩ := hD'
  have hwm : ∀ c, Measurable (w c) := fun c => hw c ▸ hdm c
  have hA2 := hn₀ n hn Y hYm hY hcp R w hwm D
  simp only [hD, sub_zero] at hA2
  have hlm : ∀ c : R, Measurable fun y => f (r c) y - B.lower k (B.idx k (r c)) y := fun c => (hf _).sub (B.measurable_lower _ _)
  have m1 := measurable_iSup_centeredSum (μ := μ) hYm hlm n
  have m2 := measurable_iSup_centeredSum (μ := μ) hYm hwm n
  have hbd : ∀ (g : 𝒳 → ℝ), Measurable g → ∀ M : ℝ, (∀ y, |g y| ≤ M) → ∀ i, Integrable (fun ω => g (Y i ω)) μ := fun g hg M hM =>
    integrable_comp_of_map_eq hYm hid hg (.of_bound hg.aestronglyMeasurable M (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y))
  have hfi : ∀ t i, Integrable (fun ω => f t (Y i ω)) μ := fun t => hbd _ (hf t) _ (hfb t)
  have hlb : ∀ u y, |B.lower k (B.idx k u) y| ≤ 1 / 2 := fun u y => abs_le.2
    ⟨B.neg_half_le k _ y, ((B.lower_le k u y).trans (B.le_upper k u y)).trans (B.le_half k _ y)⟩
  have hli : ∀ u i, Integrable (fun ω => B.lower k (B.idx k u) (Y i ω)) μ := fun u => hbd _ (B.measurable_lower _ _) _ (hlb u)
  have hwb : ∀ t y, |B.minWidth K (B.code K t) y| ≤ 1 := fun t y => by
    rw [abs_of_nonneg (B.minWidth_nonneg K t y)]
    exact (B.minWidth_le hkK t y).trans (B.width_le_one _ _ _)
  have hwi : ∀ t i, Integrable (fun ω => B.minWidth K (B.code K t) (Y i ω)) μ := fun t => hbd _ (B.measurable_minWidth K _) _ (hwb t)
  have hwI : ∀ t, ∑ i ∈ Finset.range n, ∫ ω, B.minWidth K (B.code K t) (Y i ω) ∂μ ≤ η / 8 * √n := fun t => by
    refine le_trans ?_ hK
    have h1 : ∀ i, ∫ ω, B.minWidth K (B.code K t) (Y i ω) ∂μ ≤ A / 2 ^ K := fun i => by
      rw [← integral_map (hYm i).aemeasurable (B.measurable_minWidth K _).aestronglyMeasurable, hY i]
      have hQi : ∀ (g : 𝒳 → ℝ), Measurable g → (∀ y, |g y| ≤ 1) → Integrable g (lagSum μ X lag) := fun g hg hM =>
        .of_bound hg.aestronglyMeasurable 1 (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)
      refine (integral_mono_measure map_le_lagSum (.of_forall (B.minWidth_nonneg K t))
        (hQi _ (B.measurable_minWidth K _) (hwb t))).trans (le_trans ?_ (B.integral_le K t))
      exact integral_mono (hQi _ (B.measurable_minWidth K _) (hwb t)) (hQi _ (B.measurable_width K _) fun y => by
        rw [← width, abs_of_nonneg (B.width_nonneg K t y)]; exact B.width_le_one _ _ _) (B.minWidth_le le_rfl t)
    exact (Finset.sum_le_sum fun i _ => h1 i).trans (by simp)
  have hη0 : 0 ≤ 2 * (η / 8 * √n) := by positivity
  have m3 : Measurable fun ω => (⨆ c : R, ‖centeredSum μ Y n (fun y => f (r c) y - B.lower k (B.idx k (r c)) y) ω‖ₑ) +
    (⨆ c : R, ‖centeredSum μ Y n (w c) ω‖ₑ) := m1.add m2
  have m4 : Measurable fun ω => (⨆ c : R, ‖centeredSum μ Y n (fun y => f (r c) y - B.lower k (B.idx k (r c)) y) ω‖ₑ) +
    (⨆ c : R, ‖centeredSum μ Y n (w c) ω‖ₑ) + ENNReal.ofReal (2 * (η / 8 * √n)) := m3.add measurable_const
  refine ⟨fun ω => 2 * ((⨆ c : R, ‖centeredSum μ Y n (fun y => f (r c) y - B.lower k (B.idx k (r c)) y) ω‖ₑ) +
    (⨆ c : R, ‖centeredSum μ Y n (w c) ω‖ₑ) + ENNReal.ofReal (2 * (η / 8 * √n))),
    m4.const_mul _, fun s t hst ω => ?_, ?_⟩
  · -- each function is close to the lower function of its bracket
    have hclose : ∀ t, ‖centeredSum μ Y n (f t) ω - centeredSum μ Y n (B.lower k (B.idx k t)) ω‖ₑ ≤
        (⨆ c : R, ‖centeredSum μ Y n (fun y => f (r c) y - B.lower k (B.idx k (r c)) y) ω‖ₑ) +
          (⨆ c : R, ‖centeredSum μ Y n (w c) ω‖ₑ) + ENNReal.ofReal (2 * (η / 8 * √n)) := fun t => by
      let c : R := ⟨B.code K t, mem_range_self t⟩
      have hcode : B.code K t = B.code K (r c) := (hr c).symm
      have hidx : B.idx k t = B.idx k (r c) := congrFun hcode ⟨k, Nat.lt_succ_of_le hkK⟩
      have h5 := abs_centeredSum_le_add (n := n) (hwi (r c)) (B.abs_sub_le_minWidth hcode) ω
      rw [centeredSum_sub (hfi t) (hfi (r c))] at h5
      have h7 := congrArg (fun g => centeredSum μ Y n g ω) (hw c)
      beta_reduce at h7
      have h8 := hwI (r c)
      have h9 := abs_add_le (centeredSum μ Y n (f t) ω - centeredSum μ Y n (f (r c)) ω)
        (centeredSum μ Y n (f (r c)) ω - centeredSum μ Y n (B.lower k (B.idx k t)) ω)
      rw [sub_add_sub_cancel] at h9
      refine le_trans ?_ (add_le_add (add_le_add
        (le_iSup (fun c : R => ‖centeredSum μ Y n (fun y => f (r c) y - B.lower k (B.idx k (r c)) y) ω‖ₑ) c)
        (le_iSup (fun c : R => ‖centeredSum μ Y n (w c) ω‖ₑ) c)) le_rfl)
      rw [centeredSum_sub (hfi (r c)) (hli (r c)), ← hidx, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) hη0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [h7]; linarith
    have h5 := hclose s
    rw [hst] at h5
    rw [centeredSum_sub (hfi s) (hfi t), ← sub_sub_sub_cancel_right _ _ (centeredSum μ Y n (B.lower k (B.idx k t)) ω)]
    exact (eNorm_sub_le.trans (add_le_add h5 (hclose t))).trans (le_of_eq (two_mul _).symm)
  · rw [lintegral_const_mul _ m4, lintegral_add_right _ measurable_const,
      lintegral_add_left m1, lintegral_const, measure_univ, mul_one]
    refine (mul_le_mul_right (add_le_add (add_le_add hA1 hA2) le_rfl) _).trans ?_
    have p1 : 0 ≤ ∑' j, √(entropyNumber (cumulativeCard N) (j + k) / 2 ^ (j + k)) := tsum_nonneg fun _ => Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [mul_le_mul_of_nonneg_left hk hsn.le]

/-- **Small oscillation on the brackets of one level.** -/
theorem exists_cells_eventually_measure_le {μ : Measure Ω} [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳] {X : ℕ → Ω → 𝒳}
    (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0)) (hcp : HasBlockCoupling μ X lag) [IsFiniteMeasure (lagSum μ X lag)] {f : T → 𝒳 → ℝ} {A : ℝ}
    (hf : ∀ t, Measurable (f t)) (B : BracketLevels (lagSum μ X lag) f A N) (hA : 0 < A) (hN : ∀ j, 1 ≤ N j)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ (m : ℕ) (cell : T → Fin m), ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ s t, cell s = cell t ∧ x * √n < |centeredSum μ X n (fun y => f s y - f t y) ω|} ≤ ENNReal.ofReal η := by
  obtain ⟨m, cell, n₀, h⟩ := B.exists_cells_forall_majorant (μ := μ) (lag := lag) (hXm 0) hf hA hN hsum (mul_pos hη hx)
  refine ⟨m, cell, (eventually_gt_atTop n₀).mono fun n hn => ?_⟩
  obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := h n hn X hXm hid hcp
  exact measure_exists_lt_le_of_majorant (by omega) hx hΨm hΨ hΨi

end BracketLevels

omit [MeasurableSpace 𝒳] in
/-- A cover with a given number of brackets. -/
theorem exists_isBracketCover_of_bracketingNumber_le {adm : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop} {size : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ≥0∞}
    {ε : ℝ≥0∞} {𝓕 : Set (𝒳 → ℝ)} (hne : 𝓕.Nonempty) {n : ℕ} (h : bracketingNumber adm size ε 𝓕 ≤ n) :
    ∃ b : Fin n → (𝒳 → ℝ) × (𝒳 → ℝ), IsBracketCover adm size ε 𝓕 b := by
  have htop : bracketingNumber adm size ε 𝓕 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top htop
  have hle : (bracketingNumber adm size ε 𝓕).toNat ≤ n := ENat.toNat_le_of_le_natCast h
  obtain ⟨i₀, -⟩ := hb.2 _ hne.some_mem
  refine ⟨fun i => if hi : (i : ℕ) < _ then b ⟨i, hi⟩ else b i₀, fun i => ?_, fun f hf => ?_⟩
  · dsimp only; split_ifs
    · exact hb.1 _
    · exact hb.1 _
  · obtain ⟨i, hi⟩ := hb.2 f hf
    exact ⟨⟨i, i.2.trans_le hle⟩, by simpa using hi⟩

/-- The brackets of a bounded class, cut off at the bound and rescaled. -/
theorem exists_bracketLevels {Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {N : ℕ → ℕ} (hne : 𝓕.Nonempty) {M' : ℝ} (hM'0 : 0 < M')
    (hfM' : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M')
    (hN : ∀ j, bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 Q) (ENNReal.ofReal (1 / 2 ^ j)) 𝓕 ≤ N j) :
    Nonempty (BracketLevels Q (fun (f : 𝓕) x => (2 * M')⁻¹ * f.1 x) (2 * M')⁻¹ N) ∧ ∀ j, 1 ≤ N j := by
  have : Nonempty 𝓕 := hne.to_subtype
  -- the brackets, cut off at the bound and rescaled
  have hcov : ∀ j, ∃ B : Fin (N j) → (𝒳 → ℝ) × (𝒳 → ℝ), IsBracketCover MeasurableBracket
      (fun l u => eLpNorm (u - l) 1 Q) (ENNReal.ofReal (1 / 2 ^ j)) 𝓕 B := fun j =>
    exists_isBracketCover_of_bracketingNumber_le hne (hN j)
  choose Br hBr using hcov
  have hidx : ∀ j (f : 𝓕), ∃ i, (Br j i).1 ≤ f.1 ∧ f.1 ≤ (Br j i).2 := fun j f => (hBr j).2 f f.2
  choose idx hidx using hidx
  have hN1 : ∀ j, 1 ≤ N j := fun j => (idx j (Classical.arbitrary 𝓕)).pos
  have h2M : 0 < 2 * M' := by positivity
  refine ⟨⟨
    { idx := idx
      lower := fun j i x => (2 * M')⁻¹ * clip M' ((Br j i).1 x)
      upper := fun j i x => (2 * M')⁻¹ * clip M' ((Br j i).2 x)
      measurable_lower := fun j i => ((measurable_clip M').comp ((hBr j).1 i).1.1).const_mul _
      measurable_upper := fun j i => ((measurable_clip M').comp ((hBr j).1 i).1.2).const_mul _
      lower_le := fun j f x => by
        have h1 := monotone_clip M' ((hidx j f).1 x)
        rw [clip_eq (hfM' f f.2 x)] at h1
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      le_upper := fun j f x => by
        have h1 := monotone_clip M' ((hidx j f).2 x)
        rw [clip_eq (hfM' f f.2 x)] at h1
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      neg_half_le := fun j i x => by
        have h1 := (abs_le.1 (abs_clip_le hM'0.le ((Br j i).1 x))).1
        rw [inv_mul_eq_div, le_div_iff₀ h2M]; linarith
      le_half := fun j i x => by
        have h1 := (abs_le.1 (abs_clip_le hM'0.le ((Br j i).2 x))).2
        rw [inv_mul_eq_div, div_le_iff₀ h2M]; linarith
      integral_le := fun j f => by
        obtain ⟨⟨hl, hu⟩, hle, hsz⟩ := (hBr j).1 (idx j f)
        have h0 : ∀ x, 0 ≤ clip M' ((Br j (idx j f)).2 x) - clip M' ((Br j (idx j f)).1 x) := fun x =>
          sub_nonneg.2 (monotone_clip M' (hle x))
        simp only [← mul_sub]
        rw [integral_const_mul, div_eq_mul_inv, ← one_div (2 ^ j : ℝ)]
        gcongr
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0)
          (((measurable_clip M').comp hu).sub ((measurable_clip M').comp hl)).aestronglyMeasurable]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hsz.le)
        beta_reduce
        rw [eLpNorm_one_eq_lintegral_eNorm (hu.sub hl).aestronglyMeasurable]
        refine lintegral_mono fun x => ?_
        rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((clip_sub_clip_le M' (hle x)).trans (le_abs_self _)) }⟩, hN1⟩

/-- **The Donsker theorem with brackets in `L₁` of a measure from any coupling.** For a strictly stationary absolutely regular
sequence with summable coefficients, a uniformly bounded class is Donsker if its bracketing numbers `N j` at `2 ^ (-j)` in
`L₁(Q)`, where `Q` is `lagSum μ X lag`, satisfy `∑ j, √(2 ^ (-j) (1 + log N j)) < ∞`. -/
theorem exists_weakConv_empProcLInfOf_of_bracketing_lagSum [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳]
    (hcp : HasBlockCoupling μ X lag) [hQ : IsFiniteMeasure (lagSum μ X lag)]
    {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {𝓕 : Set (𝒳 → ℝ)} {N : ℕ → ℕ} (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) (hb : Summable b) (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ}
    (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M)
    (hN : ∀ j, bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 (lagSum μ X lag))
      (ENNReal.ofReal (1 / 2 ^ j)) 𝓕 ≤ N j)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) (ν : Measure (LInf 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  have hXm := hX.measurable
  have : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  have : Nonempty 𝓕 := hne.to_subtype
  have h𝒳 : Nonempty 𝒳 := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ.map (X 0))
    simp [univ_eq_empty_iff.2 h] at this
  -- a positive bound
  obtain ⟨M', hM'0, hfM'⟩ : ∃ M' : ℝ, 0 < M' ∧ ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M' :=
    ⟨max M 1, by positivity, fun f hf x => (hfM f hf x).trans (le_max_left _ _)⟩
  have hfb : ∀ f ∈ 𝓕, MemLp f ∞ (μ.map (X 0)) := fun f hf =>
    memLp_top_of_bound (hfm f hf).aestronglyMeasurable M' (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfM' f hf x)
  have hfi : ∀ f ∈ 𝓕, Integrable f (μ.map (X 0)) := fun f hf => (hfb f hf).integrable le_top
  have hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕 := fun x => ⟨2 * M', by
    rintro _ ⟨f, rfl⟩
    have h1 : |∫ z, f.1 z ∂μ.map (X 0)| ≤ M' := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ.map (X 0)) (f := f.1) (C := M') (.of_forall (hfM' _ f.2))
    exact (abs_sub _ _).trans (by linarith [hfM' _ f.2 x])⟩
  obtain ⟨C, -, hC⟩ := betaNorm_le_mul_eLpNorm_top (𝒳 := 𝒳) hX.rate_nonneg hb
  refine ⟨hB, exists_weakConv_empProcLInfOf_of_centeredSum hXm (hst.isPairwiseStationary hXm).map_eq hfm hfi _
    (fun k φ => multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)))
    (fun k φ => tendstoInDistribution_empProc_of_isStronglyMixing hX.isStronglyMixing (hst.isPairwiseStationary hXm)
      (fun j => hfm _ (φ j).2) fun j h => ?_) fun x hx η hη => ?_⟩
  · have h1 : betaNorm (μ.map (X 0)) b (φ j).1 ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfb _ (φ j).2).eLpNorm_ne_top) (hC _ _ (hfm _ (φ j).2))
    exact h1 (by rw [betaNorm, h, ENNReal.top_rpow_of_pos (by norm_num)])
  obtain ⟨⟨B⟩, hN1⟩ := exists_bracketLevels (Q := lagSum μ X lag) hne hM'0 hfM' hN
  obtain ⟨m, cell, hcell⟩ := B.exists_cells_eventually_measure_le hXm (hst.map_eq hXm) hcp (fun f => (hfm _ f.2).const_mul _)
    (by positivity : 0 < (2 * M')⁻¹) hN1 hsum (x := (2 * M')⁻¹ * x) (by positivity) hη
  refine ⟨m, cell, hcell.mono fun n hn => (measure_mono ?_).trans hn⟩
  rintro ω ⟨s, t, hst', hlt⟩
  refine ⟨s, t, hst', ?_⟩
  simp only [← mul_sub]
  rw [centeredSum_const_mul, abs_mul, abs_of_pos (by positivity), mul_assoc]
  exact mul_lt_mul_of_pos_left hlt (by positivity)

/-- **The Donsker theorem with brackets in `L₁` of the mixing measure.** For a strictly stationary absolutely regular
sequence with summable coefficients, a uniformly bounded class is Donsker if its bracketing numbers `N j` at `2 ^ (-j)` in
`L₁(Q)`, where `Q` is the mixing measure, satisfy `∑ j, √(2 ^ (-j) (1 + log N j)) < ∞`. -/
theorem exists_weakConv_empProcLInfOf_of_bracketing_mixingMeasure [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳]
    {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {𝓕 : Set (𝒳 → ℝ)} {N : ℕ → ℕ} (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) (hb : Summable b) (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ}
    (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M)
    (hN : ∀ j, bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 (mixingMeasure μ X))
      (ENNReal.ofReal (1 / 2 ^ j)) 𝓕 ≤ N j)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) (ν : Measure (LInf 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  have hQ : IsFiniteMeasure (lagSum μ X (lagMeasure μ X)) := isFiniteMeasure_mixingMeasure hX hst hb
  have : Nonempty 𝒳 := (nonempty_of_isProbabilityMeasure μ).map (X 0)
  exact exists_weakConv_empProcLInfOf_of_bracketing_lagSum (hasBlockCoupling_lagMeasure hX.measurable hst) hX hst hb hne hfm hfM hN hsum

/-- The entropy condition in the form of an integral gives finite bracketing numbers and the condition in the form of a sum. -/
theorem exists_bracketingNumber_le_of_lintegral_ne_top {Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (hJ : ∫⁻ ε in Ioc (0 : ℝ) 1, entropyIntegrand (bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 Q)
      (ENNReal.ofReal ε) 𝓕) * ENNReal.ofReal (√ε)⁻¹ ≠ ∞) :
    ∃ N : ℕ → ℕ, (∀ j, bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 Q) (ENNReal.ofReal (1 / 2 ^ j)) 𝓕 ≤ N j) ∧
      Summable fun j => √(entropyNumber N j / 2 ^ j) := by
  set W : ℝ → ℕ∞ := fun ε => bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 Q) (ENNReal.ofReal ε) 𝓕 with hW
  have hanti : Antitone fun ε => entropyIntegrand (W ε) := antitone_entropyIntegrand_bracketingNumber 𝓕
  -- the integral over a dyadic interval
  have hint : ∀ j : ℕ, ENNReal.ofReal (1 / 2 * (√(2 ^ j))⁻¹) * entropyIntegrand (W (1 / 2 ^ j)) ≤
      ∫⁻ ε in Ioc (1 / 2 ^ (j + 1) : ℝ) (1 / 2 ^ j), entropyIntegrand (W ε) * ENNReal.ofReal (√ε)⁻¹ := fun j => by
    have h1 : ∀ ε ∈ Ioc (1 / 2 ^ (j + 1) : ℝ) (1 / 2 ^ j),
        entropyIntegrand (W (1 / 2 ^ j)) * ENNReal.ofReal √(2 ^ j) ≤ entropyIntegrand (W ε) * ENNReal.ofReal (√ε)⁻¹ := fun ε hε => by
      have hε0 : 0 < ε := lt_trans (by positivity) hε.1
      refine mul_le_mul' (hanti hε.2) (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      rw [le_inv_comm₀ (by positivity) hε0, ← one_div]
      exact hε.2
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Ioc h1)
    rw [setLIntegral_const, Real.volume_Ioc, mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]
    congr 2
    have h2 : √((2 : ℝ) ^ j) * √(2 ^ j) = 2 ^ j := Real.mul_self_sqrt (by positivity)
    have h3 : √((2 : ℝ) ^ j) ≠ 0 := by positivity
    rw [pow_succ, ← h2]
    field_simp
    norm_num
  have hsum : ∑' j : ℕ, ENNReal.ofReal (1 / 2 * (√(2 ^ j))⁻¹) * entropyIntegrand (W (1 / 2 ^ j)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hJ ((CompleteLattice.summable.tsum_le_tsum hint CompleteLattice.summable).trans ?_)
    have hda : Antitone fun j : ℕ => (1 / 2 ^ j : ℝ) := fun i j hij => by dsimp only; gcongr; exact one_le_two
    have hdis : Pairwise (Function.onFun Disjoint fun j : ℕ => Ioc (1 / 2 ^ (j + 1) : ℝ) (1 / 2 ^ j)) :=
      hda.pairwise_disjoint_on_Ioc_succ
    rw [← lintegral_iUnion (fun j => measurableSet_Ioc) hdis]
    refine lintegral_mono_set (iUnion_subset fun j => Ioc_subset_Ioc (by positivity) ?_)
    simpa using hda (Nat.zero_le j)
  have htop : ∀ j : ℕ, W (1 / 2 ^ j) ≠ ⊤ := fun j h => by
    refine hsum (_root_.tsum_eq_top_of_eq_top ⟨j, ?_⟩)
    rw [entropyIntegrand, ite_eq_left_iff.2 (fun h' => absurd h h')]
    exact ENNReal.mul_top (by simp)
  refine ⟨fun j => (W (1 / 2 ^ j)).toNat, fun j => (ENat.natCast_toNat (htop j)).ge, ?_⟩
  have heq : ∀ j : ℕ, ENNReal.ofReal (1 / 2 * (√(2 ^ j))⁻¹) * entropyIntegrand (W (1 / 2 ^ j)) =
      ENNReal.ofReal (1 / 2 * (√(2 ^ j))⁻¹ * √(1 + Real.log (W (1 / 2 ^ j)).toNat)) := fun j => by
    rw [entropyIntegrand, ite_eq_right_iff.2 (fun h => absurd h (htop j)),
      ← ENNReal.ofReal_mul (p := 1 / 2 * (√(2 ^ j))⁻¹) (by positivity)]
  rw [tsum_congr heq] at hsum
  have hs := ENNReal.summable_toReal hsum
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun j => ?_) (hs.mul_left 4)
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hl0 : 0 ≤ Real.log (W (1 / 2 ^ j)).toNat := Real.log_natCast_nonneg _
  have hle : entropyNumber (fun j => (W (1 / 2 ^ j)).toNat) j ≤ 4 * (1 + Real.log (W (1 / 2 ^ j)).toNat) := by
    rcases Nat.eq_zero_or_pos (W (1 / 2 ^ j)).toNat with h | h
    · simp only [entropyNumber, h]; norm_num
    · have h' : (0 : ℝ) < (W (1 / 2 ^ j)).toNat := by exact_mod_cast h
      rw [entropyNumber, Real.log_mul two_ne_zero (by positivity), Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast; linarith
  calc √(entropyNumber (fun j => (W (1 / 2 ^ j)).toNat) j / 2 ^ j)
      ≤ √(4 * (1 + Real.log (W (1 / 2 ^ j)).toNat) / 2 ^ j) := Real.sqrt_le_sqrt (by gcongr)
    _ = 4 * (1 / 2 * (√(2 ^ j))⁻¹ * √(1 + Real.log (W (1 / 2 ^ j)).toNat)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
        field_simp; norm_num

/-- **The Donsker theorem with brackets in `L₁` of the mixing measure**, with the entropy condition
`∫₀¹ √((1 + log N(ε)) / ε) dε < ∞` for the bracketing numbers in `L₁(Q)`. -/
theorem exists_weakConv_empProcLInfOf_of_lintegral_bracketing_mixingMeasure [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳]
    {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {𝓕 : Set (𝒳 → ℝ)} (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) (hb : Summable b) (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ}
    (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M)
    (hJ : ∫⁻ ε in Ioc (0 : ℝ) 1, entropyIntegrand (bracketingNumber MeasurableBracket
      (fun l u => eLpNorm (u - l) 1 (mixingMeasure μ X)) (ENNReal.ofReal ε) 𝓕) * ENNReal.ofReal (√ε)⁻¹ ≠ ∞) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) (ν : Measure (LInf 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  obtain ⟨N, hN, hsum⟩ := exists_bracketingNumber_le_of_lintegral_ne_top hJ
  exact exists_weakConv_empProcLInfOf_of_bracketing_mixingMeasure hX hst hb hne hfm hfM hN hsum

end DependentEmpiricalProcess
