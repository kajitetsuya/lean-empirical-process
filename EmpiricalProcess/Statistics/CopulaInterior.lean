/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalCopulaOrthant
import EmpiricalProcess.Statistics.CopulaMapPiEmpirical
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interior localization for the original rank copula process

Van der Vaart and Wellner (2023), §3.13.4.3, p. 582 observes that continuous
Frechet differentiability on the OPEN cube suffices on compact interior rectangles.
The displayed open-square statement is bivariate; arbitrary finite coordinate types
here explicitly generalize the following interior-rectangle remark.

The open cube is coordinatewise. A compact buffer gives uniform local Taylor control.
The actual rank-threshold bound puts thresholds in that buffer on an empirical orthant
good event. No closed-cube derivative extension, coordinate-strip smoothness, global
derivative bound or within-vector independence is used. Empty rectangles and the empty
coordinate type remain admitted.
-/

namespace EmpiricalProcess.CopulaInterior

open MeasureTheory ProbabilityTheory Set Filter Topology
open RandomEmpirical
open scoped ENNReal

variable {ι : Type*}

-- IMPORTANT: Ioo (0 : ι → ℝ) 1 is NOT the coordinatewise open cube.
/-- The coordinatewise open unit cube in the strict-interior copula remark of
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Strict Pi order is different. -/
def openCube : Set (ι → ℝ) := {u | ∀ j, u j ∈ Ioo (0 : ℝ) 1}

/-- A closed rectangular buffer for the strict-interior copula argument of
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. -/
def buffer (a b : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  Icc (fun j => a j - δ) (fun j => b j + δ)

variable [Fintype ι]

-- Finset induction includes an empty coordinate type.
private theorem exists_positive_margin (a b : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ < a j ∧ δ < 1 - b j := by
  classical
  have aux : ∀ s : Finset ι, ∃ δ : ℝ, 0 < δ ∧
      ∀ j ∈ s, δ < a j ∧ δ < 1 - b j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert j s _hjs ih =>
        obtain ⟨δ, hδ, hs⟩ := ih
        let e := min δ (min (a j / 2) ((1 - b j) / 2))
        have he : 0 < e := lt_min hδ
          (lt_min (half_pos (ha j)) (half_pos (sub_pos.mpr (hb j))))
        refine ⟨e, he, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with hkj | hk
        · subst k
          have he1 : e ≤ a j / 2 :=
            (min_le_right _ _).trans (min_le_left _ _)
          have he2 : e ≤ (1 - b j) / 2 :=
            (min_le_right _ _).trans (min_le_right _ _)
          constructor <;> linarith [ha j, hb j]
        · exact ⟨lt_of_le_of_lt (min_le_left _ _) (hs k hk).1,
            lt_of_le_of_lt (min_le_left _ _) (hs k hk).2⟩
  obtain ⟨δ, hδ, hall⟩ := aux Finset.univ
  exact ⟨δ, hδ, fun j => hall j (Finset.mem_univ j)⟩

/-- A positive compact convex interior buffer, supporting van der Vaart and
Wellner (2023), p. 582. Neither ordered endpoints nor a nonempty coordinate type is assumed. -/
theorem exists_compact_buffer (a b : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1) :
    ∃ δ : ℝ, 0 < δ ∧ Icc a b ⊆ buffer a b δ ∧
      buffer a b δ ⊆ openCube ∧ IsCompact (buffer a b δ) ∧
      Convex ℝ (buffer a b δ) := by
  obtain ⟨δ, hδ, hd⟩ := exists_positive_margin a b ha hb
  refine ⟨δ, hδ, ?_, ?_, isCompact_Icc, ?_⟩
  · intro u hu
    constructor
    · intro j
      change a j - δ ≤ u j
      have := hu.1 j
      linarith
    · intro j
      change u j ≤ b j + δ
      have := hu.2 j
      linarith
  · intro u hu j
    have hl := hu.1 j
    have hr := hu.2 j
    change a j - δ ≤ u j at hl
    change u j ≤ b j + δ at hr
    exact ⟨by linarith [(hd j).1], by linarith [(hd j).2]⟩
  · change Convex ℝ (Icc (fun j => a j - δ) (fun j => b j + δ))
    rw [← Set.pi_univ_Icc]
    exact convex_pi fun _ _ => convex_Icc _ _

-- Restrict the genuine open derivative to a compact convex subset.
/-- Uniform local first-order control on a compact convex subset of the OPEN cube.
This analytic lemma for van der Vaart and Wellner (2023), p. 582 uses no boundary extension. -/
theorem compact_local_taylor {C : (ι → ℝ) → ℝ}
    {D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {S : Set (ι → ℝ)}
    (hS : IsCompact S) (hconv : Convex ℝ S) (hSO : S ⊆ openCube)
    (hder : ∀ u ∈ openCube, HasFDerivAt C (D u) u)
    (hD : ContinuousOn D openCube) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ S, ∀ c ∈ S, ‖c - u‖ < r →
      |C c - C u - D u (c - u)| ≤ ε * ‖c - u‖ := by
  have huc := hS.uniformContinuousOn_of_continuous (hD.mono hSO)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r, hr, hur⟩ := huc ε hε
  refine ⟨r, hr, fun u hu c hc hcu => ?_⟩
  have hconv' : Convex ℝ (S ∩ Metric.ball u r) :=
    hconv.inter (convex_ball u r)
  have hu' : u ∈ S ∩ Metric.ball u r := ⟨hu, Metric.mem_ball_self hr⟩
  have hc' : c ∈ S ∩ Metric.ball u r :=
    ⟨hc, by rwa [Metric.mem_ball, dist_eq_norm]⟩
  have hdS : ∀ z ∈ S, HasFDerivWithinAt C (D z) S z :=
    fun z hz => (hder z (hSO hz)).hasFDerivWithinAt
  have h := hconv'.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := C) (f' := D) (φ := D u) (C := ε)
    (fun z hz => (hdS z (show z ∈ S ∩ Metric.ball u r from hz).1).mono inter_subset_left)
    (fun z hz => by
      have hd := hur z hz.1 u hu (by simpa [Metric.mem_ball] using hz.2)
      rw [dist_eq_norm] at hd
      exact hd.le) hu' hc'
  rwa [Real.norm_eq_abs] at h

omit [Fintype ι] in
private theorem coordIndicator_mem_extOrthantClass (j : ι) (t : ℝ) :
    (fun x : ι → ℝ => (Iic t).indicator (1 : ℝ → ℝ) (x j)) ∈
      extOrthantClass ι := by
  classical
  refine ⟨Function.update (fun _ => (⊤ : WithTop ℝ)) j (t : WithTop ℝ), ?_⟩
  change (extOrthant (Function.update (fun _ => (⊤ : WithTop ℝ)) j (t : WithTop ℝ))).indicator
    (1 : (ι → ℝ) → ℝ) = _
  rw [extOrthant_update_top]
  funext x
  by_cases h : x j ≤ t <;> simp [Set.indicator, h]

-- A deterministic sample bound; stochastic localization must derive its good event.
/-- The actual original-rank threshold bound in the finite Pi supremum norm.
This deterministic estimate for van der Vaart and Wellner (2023), p. 582 uses no derivative. -/
theorem threshold_norm_bound {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {x | x j ≤ t} = t)
    {n : ℕ} (hn : 0 < n) {y : Fin n → ι → ℝ}
    (hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1)
    (hties : ∀ j k k', y k j = y k' j → k = k')
    {u : ι → ℝ} (hu : u ∈ piUnitCube ι) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ j,
      |empProc Q (fun x => (Iic (copulaThreshold y u j)).indicator
        (1 : ℝ → ℝ) (x j)) y| ≤ M) :
    ‖copulaThreshold y u - u‖ ≤ (M + (Real.sqrt n)⁻¹) / Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hw : 0 ≤ (M + (Real.sqrt n)⁻¹) / Real.sqrt n := by positivity
  refine (pi_norm_le_iff_of_nonneg hw).2 fun j => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  apply (le_div_iff₀ hs).2
  have h := sqrt_mul_abs_copulaThreshold_sub_le hunif hn hy hties hu j
  calc |copulaThreshold y u j - u j| * Real.sqrt n
      = Real.sqrt n * |copulaThreshold y u j - u j| := mul_comm _ _
    _ ≤ |empProc Q (fun x => (Iic (copulaThreshold y u j)).indicator
        (1 : ℝ → ℝ) (x j)) y| + (Real.sqrt n)⁻¹ := h
    _ ≤ M + (Real.sqrt n)⁻¹ := add_le_add (hbound j) le_rfl

/-- Pi supremum-norm control implies buffer membership, including empty rectangles.
This geometric lemma supports van der Vaart and Wellner (2023), p. 582. -/
theorem mem_buffer_of_norm_sub_le {a b u c : ι → ℝ} {δ : ℝ}
    (hu : u ∈ Icc a b) (hcu : ‖c - u‖ ≤ δ) : c ∈ buffer a b δ := by
  have hcoord : ∀ j, |c j - u j| ≤ δ := fun j => by
    have h := (norm_le_pi_norm (c - u) j).trans hcu
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using h
  constructor
  · intro j
    change a j - δ ≤ c j
    linarith [hu.1 j, (abs_le.mp (hcoord j)).1]
  · intro j
    change c j ≤ b j + δ
    linarith [hu.2 j, (abs_le.mp (hcoord j)).2]

-- An application to the actual independence-copula polynomial.
omit [Fintype ι] in
/-- The local Taylor bound for the independence-copula polynomial, using its
explicit derivative. This illustrates the interior argument of van der Vaart and Wellner
(2023), §3.13.4.3, p. 582. -/
theorem exists_localTaylor_independence {S : Set (Fin 2 → ℝ)}
    (hS : IsCompact S) (hconv : Convex ℝ S)
    (hSO : S ⊆ openCube) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ S, ∀ c ∈ S, ‖c - u‖ < r →
      |c 0 * c 1 - u 0 * u 1 - indepCopulaFDeriv u (c - u)| ≤
        ε * ‖c - u‖ :=
  compact_local_taylor hS hconv hSO (fun u _ => hasFDerivAt_indepCopula u)
    continuous_indepCopulaFDeriv.continuousOn hε

-- Literal empty index norm: the only coordinate vector is the empty function.
omit [Fintype ι] in
/-- In dimension zero every Pi displacement has norm zero. This is the explicit
empty-index case of the finite-dimensional generalization of van der Vaart and Wellner
(2023), §3.13.4.3, p. 582. -/
theorem norm_sub_empty (u c : Fin 0 → ℝ) : ‖c - u‖ = 0 := by
  have h : c = u := Subsingleton.elim _ _
  simp [h]

/-- OPEN-cube C1 gives uniform Taylor control on a derived compact interior buffer.
This is the analytic localization step of van der Vaart and Wellner (2023), §3.13.4.3,
p. 582, explicitly generalized to arbitrary finite coordinate types. -/
theorem exists_buffer_local_taylor {C : (ι → ℝ) → ℝ}
    {D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} (a b : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1)
    (hd : ∀ u ∈ openCube, HasFDerivAt C (D u) u)
    (hD : ContinuousOn D openCube) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧
      Icc a b ⊆ buffer a b δ ∧ buffer a b δ ⊆ openCube ∧
      ∀ u ∈ Icc a b, ∀ c ∈ buffer a b δ, ‖c - u‖ < r →
        |C c - C u - D u (c - u)| ≤ ε * ‖c - u‖ := by
  obtain ⟨δ, hδ, hK, hO, hcompact, hconv⟩ := exists_compact_buffer a b ha hb
  obtain ⟨r, hr, hT⟩ := compact_local_taylor hcompact hconv hO hd hD hε
  exact ⟨δ, hδ, r, hr, hK, hO, fun u hu c hc hcu => hT u (hK hu) c hc hcu⟩

/-- An actual extended-orthant empirical bound puts the ORIGINAL rank threshold in an
interior buffer. This deterministic good-event implication for van der Vaart and Wellner
(2023), p. 582 neither supplies a quantile rate nor changes the rank estimator. -/
theorem copulaThreshold_mem_buffer {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {x | x j ≤ t} = t)
    (a b : ι → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1)
    {n : ℕ} (hn : 0 < n) {y : Fin n → ι → ℝ}
    (hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1)
    (hties : ∀ j k k', y k j = y k' j → k = k')
    {M δ : ℝ} (hM : 0 ≤ M)
    (hE : ∀ f ∈ extOrthantClass ι, |empProc Q f y| ≤ M)
    (hsmall : (M + (Real.sqrt n)⁻¹) / Real.sqrt n ≤ δ)
    {u : ι → ℝ} (hu : u ∈ Icc a b) :
    copulaThreshold y u ∈ buffer a b δ ∧
      ‖copulaThreshold y u - u‖ ≤ (M + (Real.sqrt n)⁻¹) / Real.sqrt n := by
  classical
  have hcube : u ∈ piUnitCube ι := mem_piUnitCube.mpr fun j =>
    ⟨(ha j).le.trans (hu.1 j), (hu.2 j).trans (hb j).le⟩
  have hnorm := threshold_norm_bound hunif hn hy hties hcube hM
    (fun j => hE _ (coordIndicator_mem_extOrthantClass j _))
  exact ⟨mem_buffer_of_norm_sub_le hu (hnorm.trans hsmall), hnorm⟩

/-! ### Finite comparison patterns and whole rank profiles -/

/-- The finite comparison positions needed to recover all original marginal ranks
of van der Vaart and Wellner (2023), §3.13.4.3, p. 582. -/
abbrev RankComparisonIndex (n : ℕ) (ι : Type*) := Fin n × Fin n × ι

/-- The finite pattern of actual coordinate comparisons in the original sample.
It also records ties; no randomized rank convention is introduced (p. 582). -/
noncomputable def rankComparisons {n : ℕ} (y : Fin n → ι → ℝ) :
    Finset (RankComparisonIndex n ι) := by
  classical
  exact Finset.univ.filter fun p => y p.2.1 p.2.2 ≤ y p.1 p.2.2

private theorem mem_rankComparisons {n : ℕ} (y : Fin n → ι → ℝ)
    (p : RankComparisonIndex n ι) :
    p ∈ rankComparisons y ↔ y p.2.1 p.2.2 ≤ y p.1 p.2.2 := by
  classical
  simp [rankComparisons]

/-- The marginal rank vector reconstructed from a finite comparison pattern; the
normalization is exactly the empirical-CDF normalization of p. 582. -/
noncomputable def codeCoordinates {n : ℕ} (p : Finset (RankComparisonIndex n ι))
    (k : Fin n) : ι → ℝ := by
  classical
  exact fun j => (n : ℝ)⁻¹ * ∑ l : Fin n, if (k, l, j) ∈ p then 1 else 0

/-- The finite code recovers the actual marginal empirical CDF, even with ties.
This identity preserves the original pseudo-observations of p. 582. -/
theorem codeCoordinates_rankComparisons {n : ℕ} (y : Fin n → ι → ℝ) (k : Fin n) :
    codeCoordinates (rankComparisons y) k = margEmpCdf y (y k) := by
  classical
  funext j
  simp [codeCoordinates, rankComparisons, margEmpCdf, Set.indicator]

/-- The ORIGINAL centered rank-copula scalar field from p. 582, centered by the
actual CDF of `Q`. At zero sample size its literal value is zero. -/
noncomputable def rankValue (Q : Measure (ι → ℝ)) {n : ℕ} (y : Fin n → ι → ℝ)
    (u : ι → ℝ) : ℝ :=
  Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n,
    (Iic u).indicator (1 : (ι → ℝ) → ℝ) (margEmpCdf y (y k)) - Q.real (Iic u))

private theorem abs_indicator_mean_le_one {α : Type*} (s : Set α) {n : ℕ}
    (z : Fin n → α) : |(n : ℝ)⁻¹ * ∑ k, s.indicator (1 : α → ℝ) (z k)| ≤ 1 := by
  classical
  have h0 : 0 ≤ ∑ k, s.indicator (1 : α → ℝ) (z k) :=
    Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : ∑ k, s.indicator (1 : α → ℝ) (z k) ≤ n := by
    have hle : ∀ k : Fin n, s.indicator (1 : α → ℝ) (z k) ≤ 1 := by
      intro k
      by_cases h : z k ∈ s <;> simp [Set.indicator, h]
    simpa using (Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) => hle k)
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) h0)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    simp
  · rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hn), mul_one]
    exact h1

/-- A bounded whole rank profile associated to a finite comparison code. The
bounded-function encoding is exact for actual probability laws, as proved below. -/
noncomputable def profileOfCode (Q : Measure (ι → ℝ)) (K : Set (ι → ℝ)) {n : ℕ}
    (p : Finset (RankComparisonIndex n ι)) : LInf K :=
  linfOfFun fun u : K => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n,
    (Iic (u : ι → ℝ)).indicator (1 : (ι → ℝ) → ℝ) (codeCoordinates p k) -
      Q.real (Iic (u : ι → ℝ)))

omit [Fintype ι] in
private theorem abs_codeValue_le (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    {n : ℕ} (p : Finset (RankComparisonIndex n ι)) (u : ι → ℝ) :
    |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n,
      (Iic u).indicator (1 : (ι → ℝ) → ℝ) (codeCoordinates p k) - Q.real (Iic u))| ≤
        2 * Real.sqrt n := by
  have hm := abs_indicator_mean_le_one (Iic u) (codeCoordinates p)
  have hC : |Q.real (Iic u)| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsub := (abs_sub _ _).trans (add_le_add hm hC)
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

omit [Fintype ι] in
/-- The whole finite-code profile evaluates to the exact centered rank formula,
not a fallback or an almost-everywhere replacement (p. 582). -/
theorem profileOfCode_apply (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (K : Set (ι → ℝ)) {n : ℕ} (p : Finset (RankComparisonIndex n ι)) (u : K) :
    profileOfCode Q K p u = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n,
      (Iic (u : ι → ℝ)).indicator (1 : (ι → ℝ) → ℝ) (codeCoordinates p k) -
        Q.real (Iic (u : ι → ℝ))) :=
  linfOfFun_apply (fun u : K => abs_codeValue_le Q p u) u

/-- The whole ORIGINAL rank profile in the supremum norm on `K` (p. 582).
The code factorization is finite for every sample size, including zero. -/
noncomputable def rankProfile (Q : Measure (ι → ℝ)) (K : Set (ι → ℝ)) {n : ℕ}
    (y : Fin n → ι → ℝ) : LInf K := profileOfCode Q K (rankComparisons y)

/-- Exact pointwise equality of the whole bounded profile and the original rank
statistic, for every sample and every index, not just off a null set (p. 582). -/
theorem rankProfile_apply (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (K : Set (ι → ℝ)) {n : ℕ} (y : Fin n → ι → ℝ) (u : K) :
    rankProfile Q K y u = rankValue Q y u := by
  rw [rankProfile, profileOfCode_apply]
  simp only [codeCoordinates_rankComparisons, rankValue]

/-- The literal zero-sample original rank profile vanishes. This does not identify
the unscaled rank and reference-law empirical-measure conventions (p. 582). -/
theorem rankProfile_zero (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (K : Set (ι → ℝ)) (y : Fin 0 → ι → ℝ) : rankProfile Q K y = 0 := by
  apply lp.ext
  funext u
  rw [rankProfile_apply]
  simp [rankValue]

/-- A deterministic bound for every original whole rank path. Empty index sets
are included; the norm is the uniform norm, not an almost-everywhere quotient. -/
theorem norm_rankProfile_le (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (K : Set (ι → ℝ)) {n : ℕ} (y : Fin n → ι → ℝ) :
    ‖rankProfile Q K y‖ ≤ 2 * Real.sqrt n := by
  apply lp.norm_le_of_forall_le (by positivity)
  intro u
  rw [Real.norm_eq_abs, rankProfile, profileOfCode_apply]
  exact abs_codeValue_le Q _ _

/-- The complete finite comparison code is measurable for measurable observations.
Its fibers are finite intersections of measurable comparison events, so no sample-space
topology or within-vector independence is assumed (p. 582). -/
theorem measurable_rankComparisons {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Y : Fin n → Ω → ι → ℝ) (hY : ∀ k, Measurable (Y k)) :
    Measurable (fun ω => rankComparisons (fun k => Y k ω)) := by
  classical
  apply measurable_to_countable'
  intro s
  have hfiber : (fun ω => rankComparisons (fun k => Y k ω)) ⁻¹' {s} =
      ⋂ p : RankComparisonIndex n ι,
        if p ∈ s then {ω | Y p.2.1 ω p.2.2 ≤ Y p.1 ω p.2.2} else
          {ω | Y p.2.1 ω p.2.2 ≤ Y p.1 ω p.2.2}ᶜ := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iInter]
    constructor
    · intro h p
      by_cases hp : p ∈ s
      · rw [ite_eq_left hp]
        change Y p.2.1 ω p.2.2 ≤ Y p.1 ω p.2.2
        have hc : p ∈ rankComparisons (fun k => Y k ω) := by rw [h]; exact hp
        exact (mem_rankComparisons _ p).mp hc
      · rw [ite_eq_right hp]
        change ¬ Y p.2.1 ω p.2.2 ≤ Y p.1 ω p.2.2
        intro hc
        have hpcode := (mem_rankComparisons (fun k => Y k ω) p).mpr hc
        apply hp
        simpa only [h] using hpcode
    · intro h
      ext p
      by_cases hp : p ∈ s <;> simpa [hp, mem_rankComparisons] using h p
  rw [hfiber]
  apply MeasurableSet.iInter
  intro p
  have hm : MeasurableSet {ω | Y p.2.1 ω p.2.2 ≤ Y p.1 ω p.2.2} :=
    measurableSet_le ((measurable_pi_apply _).comp (hY _))
      ((measurable_pi_apply _).comp (hY _))
  split_ifs
  · exact hm
  · exact hm.compl

/-- The ORIGINAL rank map is measurable for the WHOLE uniform-norm Borel sigma-field.
This follows from a measurable finite code, not from coordinate measurability or
separability of an ambient bounded-function space (p. 582). -/
theorem measurable_rankProfile (Q : Measure (ι → ℝ)) (K : Set (ι → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (Y : Fin n → Ω → ι → ℝ)
    (hY : ∀ k, Measurable (Y k)) :
    Measurable (fun ω => rankProfile Q K (fun k => Y k ω)) :=
  (measurable_of_finite (fun p : Finset (RankComparisonIndex n ι) =>
    profileOfCode Q K p)).comp (measurable_rankComparisons Y hY)

/-- Every finite-sample ORIGINAL rank-profile map has finite range in the WHOLE
uniform-norm space, even allowing ties and arbitrary sample domains (p. 582). -/
theorem finite_range_rankProfile (Q : Measure (ι → ℝ)) (K : Set (ι → ℝ))
    {Ω : Type*} {n : ℕ} (Y : Fin n → Ω → ι → ℝ) :
    (range fun ω => rankProfile Q K (fun k => Y k ω)).Finite := by
  let f : Finset (RankComparisonIndex n ι) → LInf K := fun p => profileOfCode Q K p
  apply (finite_range f).subset
  rintro _ ⟨ω, rfl⟩
  exact ⟨rankComparisons (fun k => Y k ω), rfl⟩

/-! ### The actual extended LEFT-quantile convention -/

omit [Fintype ι] in
/-- The actual extended coordinate CDF at a real threshold equals the CDF of the
actual coordinate pushforward law. This connects the inverse conventions on p. 582. -/
theorem erealMargCdf_coe_eq_cdf (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (j : ι) (t : ℝ) :
    erealMargCdf Q j (t : EReal) = cdf (Q.map fun x => x j) t := by
  have hs : {x : ι → ℝ | (x j : EReal) ≤ (t : EReal)} = {x | x j ≤ t} := by
    ext x
    simp
  rw [erealMargCdf, hs, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_pi_apply j) measurableSet_Iic]
  rfl

private theorem le_cdf_iff_quantile_le (ν : Measure ℝ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ) :
    u ≤ cdf ν t ↔ cdfLeftQuantile (cdf ν) u ≤ t := by
  constructor
  · intro h
    by_contra hq
    have ht := (cdf_lt_iff_lt_cdfLeftQuantile ν hu0 hu1 t).mpr (lt_of_not_ge hq)
    exact (not_lt.mpr h) ht
  · intro h
    by_contra hF
    have ht := (cdf_lt_iff_lt_cdfLeftQuantile ν hu0 hu1 t).mp (lt_of_not_ge hF)
    exact (not_lt.mpr h) ht

omit [Fintype ι] in
/-- The actual extended LEFT quantile is the embedded real LEFT quantile for every
interior probability level. This law identity uses neither continuous marginals nor
strictly increasing CDFs; it is a convention bridge for the original estimator on p. 582. -/
theorem ordQuantile_erealMargCdf_eq (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (j : ι) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ordQuantile (erealMargCdf Q j) u =
      (cdfLeftQuantile (cdf (Q.map fun x => x j)) u : EReal) := by
  let q : ℝ := cdfLeftQuantile (cdf (Q.map fun x => x j)) u
  have hlevel : {t : EReal | u ≤ erealMargCdf Q j t} = Ici (q : EReal) := by
    ext t
    induction t using EReal.rec with
    | bot => simp [erealMargCdf_bot, not_le.mpr hu0]
    | top => simp [erealMargCdf_top, hu1.le]
    | coe t =>
      simp only [mem_ofPred_eq, mem_Ici, EReal.coe_le_coe_iff,
        erealMargCdf_coe_eq_cdf]
      exact le_cdf_iff_quantile_le _ hu0 hu1 t
  change sInf {t : EReal | u ≤ erealMargCdf Q j t} = (q : EReal)
  rw [hlevel, csInf_Ici]

omit [Fintype ι] in
private theorem marginal_empirical_cdf_eq (n : ℕ) (y : Fin n → ι → ℝ) (j : ι)
    (hn : 0 < n) (t : ℝ) :
    cdf ((empiricalMeasure y).map fun x => x j) t =
      (n : ℝ)⁻¹ * ∑ k : Fin n, (Iic t).indicator (1 : ℝ → ℝ) (y k j) := by
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hs : MeasurableSet {x : ι → ℝ | x j ≤ t} :=
    measurableSet_le (measurable_pi_apply j) measurable_const
  have he : (fun x : ι → ℝ => x j) ⁻¹' Iic t = {x | x j ≤ t} := rfl
  rw [cdf_eq_real, measureReal_def, Measure.map_apply (measurable_pi_apply j)
    measurableSet_Iic, he, ← measureReal_def, ← integral_indicator_one hs,
    integral_empiricalMeasure y (measurable_one.indicator hs)]
  congr 1

private noncomputable def scalarMarginal {n : ℕ} (y : Fin n → ι → ℝ)
    (j : ι) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, (Iic t).indicator (1 : ℝ → ℝ) (y k j)

omit [Fintype ι] in
private theorem scalarMarginal_eq_card {n : ℕ} (y : Fin n → ι → ℝ) (j : ι) (t : ℝ) :
    scalarMarginal y j t = ((Finset.univ.filter fun k => y k j ≤ t).card : ℝ) / n := by
  classical
  unfold scalarMarginal
  simp only [indicator_apply, mem_Iic, Pi.one_apply, Finset.sum_boole]
  rw [inv_mul_eq_div]

omit [Fintype ι] in
private theorem scalarMarginal_strict_at_sample {n : ℕ} (hn : 0 < n)
    (y : Fin n → ι → ℝ) (j : ι) (k : Fin n) {q : ℝ} (hq : q < y k j) :
    scalarMarginal y j q < scalarMarginal y j (y k j) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun l => y l j ≤ q
  let T : Finset (Fin n) := Finset.univ.filter fun l => y l j ≤ y k j
  have hST : S ⊂ T := by
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hl).2.trans hq.le⟩
    · intro h
      have hk : k ∈ T := by simp [T]
      have hnot : k ∉ S := by simp [S, not_le.mpr hq]
      exact hnot (h.symm ▸ hk)
  rw [scalarMarginal_eq_card, scalarMarginal_eq_card]
  apply (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mpr
  exact_mod_cast Finset.card_lt_card hST

private theorem card_biUnion_le_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.biUnion f).card ≤ ∑ j ∈ s, (f j).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hjs]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

private theorem indicator_mean_eq_card {α : Type*} (s : Set α) {n : ℕ}
    (y : Fin n → α) :
    (n : ℝ)⁻¹ * ∑ k, s.indicator (1 : α → ℝ) (y k) =
      (by
        classical
        exact ((Finset.univ.filter fun k => y k ∈ s).card : ℝ) / n) := by
  classical
  simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
  rw [inv_mul_eq_div]

/-- The finite ORIGINAL rank/LEFT-quantile discrepancy on a tie-free sample, for
every interior index. The quantile value is computed from the actual empirical law.
The two estimators in van der Vaart and Wellner (2023), p. 582 are not equated. -/
theorem rank_leftQuantile_discrepancy [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (y : Fin n → ι → ℝ) (hties : ∀ j k k', y k j = y k' j → k = k')
    (u : ι → Ioo (0 : ℝ) 1) :
    let q := copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (empiricalMeasure y)) u
    let r := (n : ℝ)⁻¹ * ∑ k : Fin n,
      (Iic (fun j => (u j : ℝ))).indicator (1 : (ι → ℝ) → ℝ) (margEmpCdf y (y k))
    0 ≤ q - r ∧ q - r ≤ (Fintype.card ι : ℝ) / n := by
  classical
  have := isProbabilityMeasure_empiricalMeasure y hn
  let q : ι → ℝ := fun j =>
    cdfLeftQuantile (cdf ((empiricalMeasure y).map fun x => x j)) (u j)
  have hF : ∀ j t, cdf ((empiricalMeasure y).map fun x => x j) t =
      scalarMarginal y j t := fun j t => marginal_empirical_cdf_eq n y j hn t
  have hq : ∀ j, (u j : ℝ) ≤ scalarMarginal y j (q j) := by
    intro j
    rw [← hF]
    exact le_cdf_cdfLeftQuantile _ (u j).2.1 (u j).2.2
  have hbelow : ∀ j t, t < q j → scalarMarginal y j t < (u j : ℝ) := by
    intro j t ht
    rw [← hF]
    exact (cdf_lt_iff_lt_cdfLeftQuantile _ (u j).2.1 (u j).2.2 t).mpr ht
  let A : Finset (Fin n) := Finset.univ.filter fun k =>
    margEmpCdf y (y k) ≤ fun j => (u j : ℝ)
  let B : Finset (Fin n) := Finset.univ.filter fun k => y k ≤ q
  let E : ι → Finset (Fin n) := fun j => Finset.univ.filter fun k =>
    y k j ≤ q j ∧ ¬ scalarMarginal y j (y k j) ≤ (u j : ℝ)
  have hAB : A ⊆ B := by
    intro k hk
    have hrank := (Finset.mem_filter.mp hk).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    by_contra h
    have hstrict := scalarMarginal_strict_at_sample hn y j k (lt_of_not_ge h)
    have hle : scalarMarginal y j (y k j) ≤ (u j : ℝ) := hrank j
    linarith [hq j]
  have hEcard : ∀ j, (E j).card ≤ 1 := by
    intro j
    apply Finset.card_le_one.mpr
    intro k hk l hl
    have hvalue : ∀ i ∈ E j, y i j = q j := by
      intro i hi
      have hmem := (Finset.mem_filter.mp hi).2
      apply le_antisymm hmem.1
      by_contra h
      exact hmem.2 (hbelow j _ (lt_of_not_ge h)).le
    exact hties j k l ((hvalue k hk).trans (hvalue l hl).symm)
  have hdiff : B \ A ⊆ Finset.univ.biUnion E := by
    intro k hk
    have hB := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
    have hnotA := (Finset.mem_sdiff.mp hk).2
    have hnot : ¬ ∀ j, scalarMarginal y j (y k j) ≤ (u j : ℝ) := by
      intro h
      apply hnotA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    obtain ⟨j, hj⟩ := not_forall.mp hnot
    apply Finset.mem_biUnion.mpr
    exact ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB j, hj⟩⟩
  have hcard : (B \ A).card ≤ Fintype.card ι := by
    calc (B \ A).card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hdiff
      _ ≤ ∑ j ∈ Finset.univ, (E j).card := card_biUnion_le_sum _ _
      _ ≤ ∑ _j : ι, 1 := Finset.sum_le_sum fun j _ => hEcard j
      _ = Fintype.card ι := by simp
  have hquant : copulaMapPi (X := fun _ : ι => EReal)
      (erealCdfPi (empiricalMeasure y)) u =
      ((B.card : ℝ) / n) := by
    rw [copulaMapPi_erealCdfPi_apply]
    have hqe : (fun j => ordQuantile (erealMargCdf (empiricalMeasure y) j) (u j)) =
        fun j => (q j : EReal) := funext fun j =>
      ordQuantile_erealMargCdf_eq _ j (u j).2.1 (u j).2.2
    rw [hqe, erealOrthant_coe, ← integral_indicator_one measurableSet_Iic,
      integral_empiricalMeasure y (measurable_one.indicator measurableSet_Iic),
      indicator_mean_eq_card]
    simp only [B, Set.mem_Iic]
  have hrank : (n : ℝ)⁻¹ * ∑ k : Fin n,
      (Iic (fun j => (u j : ℝ))).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf y (y k)) = (A.card : ℝ) / n := by
    rw [indicator_mean_eq_card]
    simp only [A, Set.mem_Iic]
  dsimp only
  rw [hquant, hrank]
  have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcards : (A.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hAB
  have hsum : ((B \ A).card : ℝ) + A.card = B.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hAB
  have hbound : ((B \ A).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  constructor
  · exact sub_nonneg.mpr ((div_le_div_iff_of_pos_right hnreal).mpr hcards)
  · rw [← sub_div]
    apply (div_le_div_iff_of_pos_right hnreal).mpr
    linarith

private theorem sqrt_mul_nat_inv {n : ℕ} (hn : 0 < n) :
    Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [show (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ by rw [← mul_inv, hss],
    ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- The sharp scaled ORIGINAL rank/LEFT-quantile comparison on tie-free samples.
For fixed finite dimension the bound tends to zero, without changing the original
statistic in van der Vaart and Wellner (2023), §3.13.4.3, p. 582. -/
theorem sqrt_mul_rank_leftQuantile_discrepancy_le [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (y : Fin n → ι → ℝ) (hties : ∀ j k k', y k j = y k' j → k = k')
    (u : ι → Ioo (0 : ℝ) 1) :
    |Real.sqrt n * (copulaMapPi (X := fun _ : ι => EReal)
      (erealCdfPi (empiricalMeasure y)) u - (n : ℝ)⁻¹ * ∑ k : Fin n,
        (Iic (fun j => (u j : ℝ))).indicator (1 : (ι → ℝ) → ℝ)
          (margEmpCdf y (y k)))| ≤ (Fintype.card ι : ℝ) / Real.sqrt n := by
  have h := rank_leftQuantile_discrepancy hn y hties u
  dsimp only at h
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h.1]
  calc Real.sqrt n * _ ≤ Real.sqrt n * ((Fintype.card ι : ℝ) / n) :=
      mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)
    _ = (Fintype.card ι : ℝ) * (Real.sqrt n * (n : ℝ)⁻¹) := by ring
    _ = (Fintype.card ι : ℝ) * (Real.sqrt n)⁻¹ := by rw [sqrt_mul_nat_inv hn]
    _ = (Fintype.card ι : ℝ) / Real.sqrt n := by rw [div_eq_mul_inv]

omit [Fintype ι] in
/-- At zero sample size the reference-law LEFT-quantile field, after the literal
sqrt-zero centering, is zero. No unscaled rank/quantile equality is claimed (p. 582). -/
theorem centered_leftQuantile_zero [DecidableEq ι] (Q : Measure (ι → ℝ))
    (ω : ℕ → ι → ℝ) (u : ι → Ioo (0 : ℝ) 1) :
    Real.sqrt (0 : ℝ) * (copulaMapPi (X := fun _ : ι => EReal)
      (erealCdfPi (empiricalMeasureOr Q 0 ω)) u - Q.real (Iic fun j => (u j : ℝ))) = 0 := by
  simp

end EmpiricalProcess.CopulaInterior
