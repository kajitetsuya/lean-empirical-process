/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Monotone
import EmpiricalProcess.Bracketing.Euclidean

/-!
# Bracketing and covering numbers of specific classes (§2.7)

van der Vaart and Wellner (2023), §2.7, pp. 222–252. Results already in the library and not
repeated here: Theorem 2.7.9 (monotone functions, `Bracketing.Monotone*`) and Theorem 2.7.17
with box covering numbers (`Bracketing.Parametric`, `Bracketing.Euclidean`). This file proves
general forms of the devices behind the remaining reachable results, and the Hölder results
for smoothness `0 < α ≤ 1`.

* **Uniform nets give brackets** (proofs of Corollary 2.7.2 and Theorem 2.7.17):
  `lpBracketingNumber_le_of_net` (an arbitrary width function `w`, any measure),
  `lpBracketingNumber_le_of_supNet`, `lpBracketingNumber_le_of_supNet_prob`;
  `lpBracketingNumber_le_of_family` (a finite family of brackets).
* **Theorem 2.7.1 for `α ≤ 1`** (p. 223), in a general form: a class with sup bound `M` and a
  modulus of continuity `ω` on any pseudometric space with a chained `δ`-net
  (`exists_codes_modulusClass`, `exists_supNet_modulusClass`); every `δ`-net of a preconnected
  space can be chained at distance `2δ` (`exists_chained_net`). On a preconnected subset of a
  box in `ℝ^d` (sup metric): `exists_supNet_holder_box`; with Corollary 2.7.2:
  `lpBracketingNumber_holder_box_le`, `log_lpBracketingNumber_holder_box_le`.
* **Corollary 2.7.3** (pp. 225–226), the bracket construction over a countable partition with
  finitely many nontrivial cells: `lpBracketingNumber_le_of_partition`, `eLpNorm_comp_cell`.
* **Corollary 2.7.13** (p. 243), with Lemma 2.7.12 entering through a Hausdorff net:
  `innerParallel_subset_of_hausdorffEDist_lt` (the inclusion `εC ⊆ D` for convex `D`, proved by
  projection), `lpBracketingNumber_convexSets_le`; with the net and the area bound proved (up to
  a factor `log(1/ε)`), `lpBracketingNumber_convexBodies_le` (`Bracketing/BronsteinEntropy.lean`).
* **Corollary 2.7.15** (pp. 244–245), the reduction to convex sets:
  `abs_sub_le_mul_hausdorffDist`, `supNet_of_hausdorffNet_truncEpigraph`.
* **Corollary 2.7.22** (p. 251), subgraphs: `lpBracketingNumber_subgraph_le` (any class with a
  uniform net, any `Q ≤ c (ν ⊗ λ)`), `lpBracketingNumber_holderSubgraph_le` (`α ≤ 1`).

Conventions. Brackets of size strictly below the radius are the book's own convention
(Definition 2.1.6, p. 132); the library adds `l ≤ u` and measurable `L_p` endpoints. The book's
corollary proofs produce brackets of size at most `2ε`, so bounds here are stated at every
radius exceeding the bracket size (e.g. `η > 2ε`). Deviations (the library's own): `ℝ^d` is
`Fin d → ℝ` with the sup metric; explicit constants (`5`, `14`, `7`, box counts
`(2R/δ + 2)^d` in place of `λ(X¹)/δ^d`) are the library's.

Theorem 2.7.1 and Corollary 2.7.2 for every `α > 0` (Taylor expansions of the partial
derivatives) are `exists_supNet_holderBall_box` and `lpBracketingNumber_indicator_holderBall_le`.
Lemma 2.7.12 (Bronštein) is in `Bracketing/BronsteinEntropy.lean`: the lower bound, and the
upper bound with an extra factor `log(1/ε)`; that file also proves the volume bound
`λ(C^ε ∖ εC) ≲ ε` and Corollary 2.7.13 for every `d` and every `L_p` with the same extra
logarithm (`lpBracketingNumber_convexBodies_le`). For `d = 2` a lattice form (exponent `5/3` in
place of `1` for `r = 2`) is in `Bracketing/ConvexSets.lean`.
Sobolev classes: the ellipsoid form of Lemma 2.7.8 and Theorem 2.7.4 for periodic Sobolev balls
on `[0, 1]` (`p = q = r = 2`, integer order) are in `Bracketing/SobolevEntropy.lean`; the
non-periodic Sobolev balls `W^{m,2}[0, 1]` with classical derivatives are in
`Bracketing/SobolevEntropyNonperiodic.lean`.
Not formalized: Besov spaces and the other cases of Theorem 2.7.4, the sharp upper bound of
Lemma 2.7.12 (without the logarithm), Theorem 2.7.14 (convex
functions, cited by the book to Gao and Wellner), Theorem 2.7.16 (analytic functions),
Theorems 2.7.18–2.7.19 and Lemma 2.7.21 (Gaussian mixtures), and Theorem 2.7.23 (smooth sets).
The optimization of the weights `a_j` in Corollary 2.7.3 is
`lpBracketingNumber_le_of_partition_weights` (`Bracketing/ClassesOptimizedWeights.lean`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

/-! ### Uniform nets give `L_p` brackets -/

section NetBrackets

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Nets with a width function give brackets.** If every `f ∈ F` lies within `w` of one of
finitely many measurable centers `g i ∈ L_p(Q)` (`|f − g i| ≤ w` pointwise), then the brackets
`[g i − w, g i + w]` cover `F`, and `N_[](η, F, L_p(Q)) ≤ #S` for every `η > 2‖w‖_{Q,p}`.
This is the device in the proofs of Corollary 2.7.2 (p. 225, `w` constant) and Theorem 2.7.17
(p. 246, `w = εF`), with an arbitrary measure `Q` and an arbitrary width function. -/
theorem lpBracketingNumber_le_of_net {Q : Measure 𝒳} {p : ℝ≥0∞} {F : Set (𝒳 → ℝ)}
    {ι : Type*} (S : Finset ι) {g : ι → 𝒳 → ℝ} {w : 𝒳 → ℝ}
    (hgm : ∀ i ∈ S, Measurable (g i)) (hgL : ∀ i ∈ S, eLpNorm (g i) p Q < ∞)
    (hwm : Measurable w) (hwL : eLpNorm w p Q < ∞) (hw0 : ∀ x, 0 ≤ w x)
    (hnet : ∀ f ∈ F, ∃ i ∈ S, ∀ x, |f x - g i x| ≤ w x)
    {η : ℝ≥0∞} (hη : 2 * eLpNorm w p Q < η) :
    lpBracketingNumber Q p η F ≤ S.card := by
  classical
  let e := S.equivFin
  let b : Fin S.card → (𝒳 → ℝ) × (𝒳 → ℝ) := fun k =>
    (g (e.symm k) - w, g (e.symm k) + w)
  have hsize : ∀ i : ι, eLpNorm ((g i + w) - (g i - w)) p Q = 2 * eLpNorm w p Q := by
    intro i
    have : (g i + w) - (g i - w) = (2 : ℝ) • w := by
      funext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num)]
    norm_num
  refine iInf₂_le_of_le S.card ⟨b, fun k => ⟨?_, ?_, ?_⟩, fun f hf => ?_⟩ le_rfl
  · have hk := (e.symm k).2
    exact ⟨(hgm _ hk).sub hwm, (hgm _ hk).add hwm,
      (eLpNorm_sub_le' p).trans_lt (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
        (ENNReal.add_lt_top.2 ⟨hgL _ hk, hwL⟩)), eLpNorm_add_lt_top (hgL _ hk) hwL⟩
  · intro x
    simp only [b, Pi.sub_apply, Pi.add_apply]
    linarith [hw0 x]
  · show eLpNorm (_ - _) p Q < η
    simp only [b]
    rw [hsize]
    exact hη
  · obtain ⟨i, hi, hfi⟩ := hnet f hf
    refine ⟨e ⟨i, hi⟩, fun x => ?_, fun x => ?_⟩ <;>
      simp only [b, Equiv.symm_apply_apply, Pi.sub_apply, Pi.add_apply] <;>
      linarith [(abs_le.1 (hfi x)).1, (abs_le.1 (hfi x)).2]

/-- **Corollary 2.7.2, the device** (p. 225): a uniform `ε`-net `S` (measurable centers in
`L_p(Q)`) of a class `F` gives `N_[](η, F, L_p(Q)) ≤ #S` for every
`η > 2ε Q(𝒳)^{1/p}` (`Q(𝒳)^{1/p}` read as `1` for `p = ∞`), for any finite measure `Q`. -/
theorem lpBracketingNumber_le_of_supNet {Q : Measure 𝒳} [IsFiniteMeasure Q] {p : ℝ≥0∞}
    {F : Set (𝒳 → ℝ)} (S : Finset (𝒳 → ℝ)) (hSm : ∀ g ∈ S, Measurable g)
    (hSL : ∀ g ∈ S, MemLp g p Q) {ε : ℝ} (hε : 0 ≤ ε)
    (hnet : ∀ f ∈ F, ∃ g ∈ S, ∀ x, |f x - g x| ≤ ε) {η : ℝ≥0∞}
    (hη : 2 * (ENNReal.ofReal ε * Q univ ^ (1 / p.toReal)) < η) :
    lpBracketingNumber Q p η F ≤ S.card := by
  refine lpBracketingNumber_le_of_net (g := id) (w := fun _ => ε) S hSm
    (fun g hg => (hSL g hg).eLpNorm_lt_top) measurable_const
    (memLp_const ε).eLpNorm_lt_top (fun _ => hε) hnet (lt_of_le_of_lt ?_ hη)
  gcongr
  by_cases hp : p = 0
  · subst hp; rw [eLpNorm_exponent_zero aestronglyMeasurable_const]; exact zero_le
  by_cases hQ : Q = 0
  · simp [hQ]
  rw [eLpNorm_const _ hp hQ, Real.eNorm_eq_ofReal hε]

/-- **Corollary 2.7.2, the device, probability measures**: a uniform `ε`-net `S` gives
`N_[](η, F, L_p(Q)) ≤ #S` for every `η > 2ε`, uniformly in the probability measure `Q` and in
`p`. Centers taken from a class of measurable, uniformly bounded functions are admissible. -/
theorem lpBracketingNumber_le_of_supNet_prob {Q : Measure 𝒳} [IsProbabilityMeasure Q]
    {p : ℝ≥0∞} {F : Set (𝒳 → ℝ)} (S : Finset (𝒳 → ℝ)) (hSm : ∀ g ∈ S, Measurable g)
    {B : ℝ} (hSB : ∀ g ∈ S, ∀ x, |g x| ≤ B) {ε : ℝ} (hε : 0 ≤ ε)
    (hnet : ∀ f ∈ F, ∃ g ∈ S, ∀ x, |f x - g x| ≤ ε) {η : ℝ≥0∞}
    (hη : 2 * ENNReal.ofReal ε < η) :
    lpBracketingNumber Q p η F ≤ S.card := by
  refine lpBracketingNumber_le_of_supNet S hSm (fun g hg => ?_) hε hnet ?_
  · exact MemLp.of_bound (hSm g hg).aestronglyMeasurable B
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hSB g hg x)
  · simpa [measure_univ] using hη

end NetBrackets

/-! ### Functions with a modulus of continuity on a metric space (Theorem 2.7.1, `α ≤ 1`) -/

section Modulus

variable {X : Type*} [PseudoMetricSpace X]

/-- The class of functions `f : X → ℝ` with `|f| ≤ M` and `|f x − f y| ≤ ω(d(x, y))`. For
`ω t = L t^α` with `0 < α ≤ 1` this is the Hölder ball of §2.7.1 (p. 222) of order `α` (where
`α̲ = 0`), with sup bound `M` and Hölder constant `L`. For `X ⊆ ℝ^d` with the Euclidean metric
the unit ball `C^α(X)₁` is contained in `modulusClass X 1 (t ↦ t^α)`; with the sup metric on
`Fin d → ℝ` the Hölder constant becomes `d^{α/2}`. -/
def modulusClass (X : Type*) [PseudoMetricSpace X] (M : ℝ) (ω : ℝ → ℝ) : Set (X → ℝ) :=
  {f | (∀ x, |f x| ≤ M) ∧ ∀ x y, |f x - f y| ≤ ω (dist x y)}

/-- The discretized values `⌊f(xᵢ)/η⌋`, `i < n`, of `f` along a sequence of points. -/
noncomputable def gridCode (x : ℕ → X) (η : ℝ) (n : ℕ) (f : X → ℝ) : Fin n → ℤ :=
  fun i => ⌊f (x i) / η⌋

omit [PseudoMetricSpace X] in
theorem gridCode_succ (x : ℕ → X) (η : ℝ) (n : ℕ) (f : X → ℝ) :
    gridCode x η (n + 1) f = Fin.snoc (gridCode x η n f) ⌊f (x n) / η⌋ := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [gridCode]
  · simp [gridCode]

/-- Floors of nearby numbers are close: `|u − v| ≤ a` gives `|⌊u/η⌋ − ⌊v/η⌋| ≤ ⌈a/η⌉₊`. -/
theorem abs_floor_div_sub_le {u v a η : ℝ} (hη : 0 < η) (h : |u - v| ≤ a) :
    |⌊u / η⌋ - ⌊v / η⌋| ≤ (⌈a / η⌉₊ : ℤ) := by
  have hc : a / η ≤ (⌈a / η⌉₊ : ℝ) := Nat.le_ceil _
  have hdiv : |u / η - v / η| ≤ a / η := by
    rw [← sub_div, abs_div, abs_of_pos hη]
    exact div_le_div_of_nonneg_right h hη.le
  have h1 := Int.floor_le (u / η)
  have h2 := Int.lt_floor_add_one (u / η)
  have h3 := Int.floor_le (v / η)
  have h4 := Int.lt_floor_add_one (v / η)
  have hlt1 : ((⌊u / η⌋ - ⌊v / η⌋ : ℤ) : ℝ) < (⌈a / η⌉₊ : ℝ) + 1 := by
    push_cast; linarith [(abs_le.1 hdiv).2]
  have hlt2 : ((⌊v / η⌋ - ⌊u / η⌋ : ℤ) : ℝ) < (⌈a / η⌉₊ : ℝ) + 1 := by
    push_cast; linarith [(abs_le.1 hdiv).1]
  have i1 : ⌊u / η⌋ - ⌊v / η⌋ < (⌈a / η⌉₊ : ℤ) + 1 := by exact_mod_cast hlt1
  have i2 : ⌊v / η⌋ - ⌊u / η⌋ < (⌈a / η⌉₊ : ℤ) + 1 := by exact_mod_cast hlt2
  rw [abs_le]
  constructor <;> omega

/-- **Counting codes along a chained sequence** (the counting step in the proof of Theorem 2.7.1,
p. 224, for `α̲ = 0`). If every `x_j`, `0 < j < m`, lies within `ρ` of an earlier `x_i`, then
the codes `(⌊f(xᵢ)/η⌋)_{i<n}`, `n ≤ m`, of the members of `modulusClass X M ω` take at most
`(2M/η + 2) (2⌈ω(ρ)/η⌉₊ + 1)^{n−1}` values: the first coordinate ranges over an interval, and
each later coordinate lies within `⌈ω(ρ)/η⌉₊` of the coordinate of a chain predecessor. -/
theorem exists_codes_modulusClass {M : ℝ} (hM : 0 ≤ M) {ω : ℝ → ℝ}
    (hω : MonotoneOn ω (Ici 0)) {x : ℕ → X} {m : ℕ} {ρ η : ℝ} (hη : 0 < η)
    (hchain : ∀ j < m, 0 < j → ∃ i < j, dist (x i) (x j) ≤ ρ) :
    ∀ n ≤ m, ∃ T : Finset (Fin n → ℤ),
      (T.card : ℝ) ≤ (2 * M / η + 2) * (2 * ⌈ω ρ / η⌉₊ + 1) ^ (n - 1) ∧
      ∀ f ∈ modulusClass X M ω, gridCode x η n f ∈ T := by
  classical
  have hA : (2 : ℝ) ≤ 2 * M / η + 2 := by
    have : 0 ≤ 2 * M / η := by positivity
    linarith
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨{Fin.elim0}, ?_, fun f _ => ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, zero_tsub, pow_zero, mul_one]
      linarith
    · simp only [Finset.mem_singleton]
      funext i; exact i.elim0
  | succ n ih =>
    intro hn
    obtain ⟨T, hTc, hT⟩ := ih (by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · -- the first coordinate
      set lo : ℤ := ⌊-M / η⌋
      set hi : ℤ := ⌊M / η⌋
      refine ⟨(Finset.Icc lo hi).image (Fin.snoc (Fin.elim0 : Fin 0 → ℤ)), ?_, fun f hf => ?_⟩
      · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
        simp only [zero_add, tsub_self, pow_zero, mul_one, Int.card_Icc]
        have h2 : (hi : ℝ) ≤ M / η := Int.floor_le _
        have h3 : -M / η - 1 < (lo : ℝ) := by
          have := Int.lt_floor_add_one (-M / η); linarith
        have h4 : -M / η = -(M / η) := neg_div η M
        have h5 : 2 * M / η = 2 * (M / η) := mul_div_assoc 2 M η
        by_cases hlh : lo ≤ hi + 1
        · have h1 : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
          rw [h1]; push_cast; rw [h4] at h3; rw [h5]; linarith
        · have : (hi + 1 - lo).toNat = 0 := by omega
          rw [this, Nat.cast_zero]; linarith
      · rw [gridCode_succ]
        have hT0 : gridCode x η 0 f = Fin.elim0 := by funext i; exact i.elim0
        rw [hT0]
        refine Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨?_, ?_⟩)
        · exact Int.floor_mono (div_le_div_of_nonneg_right
            (neg_le_of_abs_le (hf.1 (x 0))) hη.le)
        · exact Int.floor_mono (div_le_div_of_nonneg_right (le_of_abs_le (hf.1 (x 0))) hη.le)
    · -- a later coordinate, near the coordinate of its chain predecessor
      obtain ⟨i, hi, hd⟩ := hchain n (by omega) hn0
      set K : ℕ := ⌈ω ρ / η⌉₊
      refine ⟨T.biUnion fun t => (Finset.Icc (t ⟨i, hi⟩ - K) (t ⟨i, hi⟩ + K)).image
        (Fin.snoc t), ?_, fun f hf => ?_⟩
      · refine (Nat.cast_le.2 (Finset.card_biUnion_le_card_mul _ _ (2 * K + 1) fun t _ => ?_)).trans
          ?_
        · refine Finset.card_image_le.trans (le_of_eq ?_)
          rw [Int.card_Icc]; omega
        · push_cast
          calc (T.card : ℝ) * (2 * K + 1)
              ≤ (2 * M / η + 2) * (2 * K + 1) ^ (n - 1) * (2 * K + 1) := by gcongr
            _ = (2 * M / η + 2) * (2 * K + 1) ^ (n + 1 - 1) := by
              rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn0, Nat.add_sub_cancel]
      · rw [gridCode_succ]
        refine Finset.mem_biUnion.2 ⟨_, hT f hf, Finset.mem_image_of_mem _ ?_⟩
        have hfi : |f (x n) - f (x i)| ≤ ω ρ := by
          refine (hf.2 _ _).trans (hω dist_nonneg (dist_nonneg.trans hd) ?_)
          rw [dist_comm]; exact hd
        have := abs_floor_div_sub_le hη hfi
        rw [Finset.mem_Icc]
        simp only [gridCode] at this ⊢
        constructor <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]

/-- **Theorem 2.7.1 for `α ≤ 1`, general form** (p. 223; proof pp. 223–224, case `α̲ = 0`).
Let `x₀, …, x_{m−1}` be a `δ`-net of the pseudometric space `X` in which every `x_j`, `j > 0`,
lies within `ρ` of an earlier point. Then for every `η > 0` the class `modulusClass X M ω`
(`|f| ≤ M`, modulus of continuity `ω`, nondecreasing on `[0, ∞)`) has a uniform
`(2ω(δ) + η)`-net of at most `(2M/η + 2)(2⌈ω(ρ)/η⌉₊ + 1)^{m−1}` members of the class.

With the book's choices `ρ = 2δ`, `ω(t) = t^α`, `η = δ^α`, `M = 1` (so `ω(ρ)/η = 2^α ≤ 2`) this
gives (the constants `3` and `5` are the library's)
`log N(3δ^α, C^α(X)₁, ‖·‖_∞) ≤ log(2δ^{−α} + 2) + (m − 1) log 5`; see
`exists_supNet_holder_box` for the resulting bound on boxes of `ℝ^d`. -/
theorem exists_supNet_modulusClass {M : ℝ} (hM : 0 ≤ M) {ω : ℝ → ℝ}
    (hω : MonotoneOn ω (Ici 0)) {x : ℕ → X} {m : ℕ} {δ ρ η : ℝ} (hη : 0 < η)
    (hnet : ∀ y, ∃ i < m, dist y (x i) ≤ δ)
    (hchain : ∀ j < m, 0 < j → ∃ i < j, dist (x i) (x j) ≤ ρ) :
    ∃ S : Finset (X → ℝ), (↑S : Set (X → ℝ)) ⊆ modulusClass X M ω ∧
      (S.card : ℝ) ≤ (2 * M / η + 2) * (2 * ⌈ω ρ / η⌉₊ + 1) ^ (m - 1) ∧
      ∀ f ∈ modulusClass X M ω, ∃ g ∈ S, ∀ y, |f y - g y| ≤ 2 * ω δ + η := by
  classical
  obtain ⟨T, hTc, hT⟩ := exists_codes_modulusClass hM hω hη hchain m le_rfl
  set C := modulusClass X M ω
  let rep : (Fin m → ℤ) → X → ℝ := fun t =>
    if h : ∃ f ∈ C, gridCode x η m f = t then h.choose else 0
  have hrep : ∀ f ∈ C, rep (gridCode x η m f) ∈ C ∧
      gridCode x η m (rep (gridCode x η m f)) = gridCode x η m f := by
    intro f hf
    have h : ∃ g ∈ C, gridCode x η m g = gridCode x η m f := ⟨f, hf, rfl⟩
    simp only [rep]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  refine ⟨(T.filter fun t => ∃ f ∈ C, gridCode x η m f = t).image rep, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Finset.coe_image, Finset.coe_filter, mem_image] at hg
    obtain ⟨t, ⟨-, f, hf, rfl⟩, rfl⟩ := hg
    exact (hrep f hf).1
  · exact (Nat.cast_le.2 (Finset.card_image_le.trans (Finset.card_filter_le _ _))).trans hTc
  · intro f hf
    refine ⟨rep (gridCode x η m f), Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hT f hf, f, hf, rfl⟩), fun y => ?_⟩
    obtain ⟨hgC, hcode⟩ := hrep f hf
    set g := rep (gridCode x η m f)
    obtain ⟨i, hi, hyi⟩ := hnet y
    have hfl : ⌊g (x i) / η⌋ = ⌊f (x i) / η⌋ := congrFun hcode ⟨i, hi⟩
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    rw [← sub_div, abs_div, abs_of_pos hη, div_lt_one hη] at h1
    have hωd : ω (dist y (x i)) ≤ ω δ := hω dist_nonneg (dist_nonneg.trans hyi) hyi
    have hf1 := (hf.2 y (x i)).trans hωd
    have hg1 := (hgC.2 y (x i)).trans hωd
    calc |f y - g y| = |(f y - f (x i)) - (g y - g (x i)) - (g (x i) - f (x i))| := by ring_nf
      _ ≤ |f y - f (x i)| + |g y - g (x i)| + |g (x i) - f (x i)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
      _ ≤ ω δ + ω δ + η := by gcongr
      _ = 2 * ω δ + η := by ring


/-- **Chained ordering of a net in a connected space** (the ordering assumed "without loss of
generality" in the proof of Theorem 2.7.1, p. 224, there for convex `X`). If `X` is nonempty
and preconnected and the finite set `S` is a `δ`-net of `X`, then `S` can be listed as
`x₀, …, x_{#S−1}` so that every `x_j`, `j > 0`, lies within `2δ` of an earlier point. -/
theorem exists_chained_net [Nonempty X] [PreconnectedSpace X] {S : Finset X} {δ : ℝ}
    (hS : ∀ y, ∃ s ∈ S, dist y s ≤ δ) :
    ∃ x : ℕ → X, (∀ y, ∃ i < S.card, dist y (x i) ≤ δ) ∧
      ∀ j < S.card, 0 < j → ∃ i < j, dist (x i) (x j) ≤ 2 * δ := by
  classical
  have hδ : 0 ≤ δ := by
    obtain ⟨s, -, hs⟩ := hS (Classical.arbitrary X)
    exact dist_nonneg.trans hs
  have key : ∀ k ≤ S.card, ∃ x : ℕ → X, (∀ i < k, x i ∈ S) ∧
      (∀ i < k, ∀ j < k, x i = x j → i = j) ∧
      ∀ j < k, 0 < j → ∃ i < j, dist (x i) (x j) ≤ 2 * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => Classical.arbitrary X, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun i hi => absurd hi (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hxS, hinj, hch⟩ := ih (by omega)
      set T := (Finset.range k).image x with hTdef
      have hTcard : T.card = k := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj hij
        exact hinj i (by simpa using hi) j (by simpa using hj) hij
      have hTS : T ⊆ S := by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
        exact hxS i (Finset.mem_range.1 hi)
      obtain ⟨s, hsS, hsT⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show T.card < S.card by omega)
      -- a new point of `S`, within `2δ` of an old one when `k > 0`
      have hnew : ∃ s' ∈ S, s' ∉ T ∧ (0 < k → ∃ i < k, dist (x i) s' ≤ 2 * δ) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact ⟨s, hsS, hsT, fun h => absurd h (lt_irrefl 0)⟩
        by_contra hcon
        push Not at hcon
        set U := ⋃ t ∈ T, closedBall t δ
        set V := ⋃ s' ∈ S.filter (· ∉ T), closedBall s' δ
        have hU : IsClosed U := isClosed_biUnion_finset fun _ _ => isClosed_closedBall
        have hV : IsClosed V := isClosed_biUnion_finset fun _ _ => isClosed_closedBall
        have hcov : (univ : Set X) ⊆ U ∪ V := by
          intro y _
          obtain ⟨t, htS, hyt⟩ := hS y
          by_cases htT : t ∈ T
          · exact Or.inl (mem_iUnion₂.2 ⟨t, htT, mem_closedBall.2 hyt⟩)
          · exact Or.inr (mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨htS, htT⟩,
              mem_closedBall.2 hyt⟩)
        have hx0 : x 0 ∈ T := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hk0, rfl⟩
        obtain ⟨z, -, hzU, hzV⟩ := isPreconnected_closed_iff.1 isPreconnected_univ U V hU hV
          hcov ⟨x 0, mem_univ _, mem_iUnion₂.2 ⟨x 0, hx0, mem_closedBall_self hδ⟩⟩
          ⟨s, mem_univ _, mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hsS, hsT⟩,
            mem_closedBall_self hδ⟩⟩
        obtain ⟨t, htT, hzt⟩ := mem_iUnion₂.1 hzU
        obtain ⟨s', hs'F, hzs'⟩ := mem_iUnion₂.1 hzV
        obtain ⟨hs'S, hs'T⟩ := Finset.mem_filter.1 hs'F
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 htT
        obtain ⟨-, hfar⟩ := hcon s' hs'S hs'T
        have := hfar i (Finset.mem_range.1 hi)
        have h2 : dist (x i) s' ≤ 2 * δ := by
          calc dist (x i) s' ≤ dist (x i) z + dist z s' := dist_triangle _ _ _
            _ ≤ δ + δ := by
              rw [dist_comm]
              exact add_le_add (mem_closedBall.1 hzt) (mem_closedBall.1 hzs')
            _ = 2 * δ := by ring
        linarith
      obtain ⟨s', hs'S, hs'T, hs'near⟩ := hnew
      have hxT : ∀ i < k, x i ≠ s' := fun i hi h =>
        hs'T (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, h⟩)
      refine ⟨fun i => if i = k then s' else x i, fun i hi => ?_, fun i hi j hj hij => ?_,
        fun j hj hj0 => ?_⟩
      · by_cases hik : i = k
        · simp only [hik, ite_true]; exact hs'S
        · simp only [hik, ite_false]; exact hxS i (by omega)
      · by_cases hik : i = k <;> by_cases hjk : j = k
        · omega
        · simp only [hik, hjk, ite_true, ite_false] at hij
          exact absurd hij.symm (hxT j (by omega))
        · simp only [hik, hjk, ite_true, ite_false] at hij
          exact absurd hij (hxT i (by omega))
        · simp only [hik, hjk, ite_false] at hij
          exact hinj i (by omega) j (by omega) hij
      · by_cases hjk : j = k
        · subst hjk
          obtain ⟨i, hi, hd⟩ := hs'near hj0
          exact ⟨i, hi, by simpa [hi.ne] using hd⟩
        · obtain ⟨i, hi, hd⟩ := hch j (by omega) hj0
          exact ⟨i, hi, by simpa [hjk, (show i ≠ k by omega)] using hd⟩
  obtain ⟨x, hxS, hinj, hch⟩ := key S.card le_rfl
  refine ⟨x, fun y => ?_, hch⟩
  have hsub : (Finset.range S.card).image x ⊆ S := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    exact hxS i (Finset.mem_range.1 hi)
  have heq : (Finset.range S.card).image x = S := by
    refine Finset.eq_of_subset_of_card_le hsub (le_of_eq ?_)
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact hinj i (by simpa using hi) j (by simpa using hj) hij
  obtain ⟨s, hs, hys⟩ := hS y
  rw [← heq] at hs
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
  exact ⟨i, Finset.mem_range.1 hi, hys⟩


/-- The Hölder modulus `t ↦ L t^α` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_holderModulus {L α : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α) :
    MonotoneOn (fun t : ℝ => L * t ^ α) (Ici 0) := fun _ ha _ _ hab =>
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hα) hL

/-- Members of a Hölder class (`ω t = L t^α`, `α > 0`) are continuous. -/
theorem continuous_of_mem_modulusClass_holder {M L α : ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    {f : X → ℝ} (hf : f ∈ modulusClass X M (fun t => L * t ^ α)) : Continuous f := by
  refine Metric.continuous_iff.2 fun b ε hε => ?_
  have hc : 0 < ε / (L + 1) := by positivity
  refine ⟨(ε / (L + 1)) ^ α⁻¹, Real.rpow_pos_of_pos hc _, fun a hab => ?_⟩
  have h1 : dist a b ^ α < ε / (L + 1) := by
    have := Real.rpow_lt_rpow dist_nonneg hab hα
    rwa [Real.rpow_inv_rpow hc.le hα.ne'] at this
  have h0 : 0 ≤ dist a b ^ α := Real.rpow_nonneg dist_nonneg _
  rw [Real.dist_eq]
  calc |f a - f b| ≤ L * dist a b ^ α := hf.2 a b
    _ ≤ (L + 1) * dist a b ^ α := by nlinarith
    _ < (L + 1) * (ε / (L + 1)) := by gcongr
    _ = ε := by field_simp

end Modulus

/-! ### Hölder classes on connected subsets of a box in `ℝ^d` -/

section HolderBox

variable {d : ℕ}

/-- **Theorem 2.7.1 for `0 < α ≤ 1`** (p. 223), on a preconnected subset `A` of the box
`[−R, R]^d` with the sup metric (convex sets, as in the book, are preconnected). For every
`δ > 0` the Hölder class `{f : |f| ≤ M, |f x − f y| ≤ L ‖x − y‖_∞^α}` has a uniform
`3Lδ^α`-net of at most `(2M/(Lδ^α) + 2) · 5^{(2R/δ + 2)^d}` of its members. With
`ε = 3Lδ^α` this is `log N(ε, ·, ‖·‖_∞) ≲ log(1/ε) + (1/ε)^{d/α}`, the book's order.

Deviations (library's own): the number of net points is bounded by the box count
`(2R/δ + 2)^d` of `exists_net_of_subset_box` rather than by `λ(X¹)/δ^d`; the constant `5` and
the explicit form are the library's. A Hölder condition in the Euclidean norm with constant `L`
gives this one with constant `d^{α/2} L`. For every `α > 0` (Taylor expansions of the partial
derivatives) see `exists_supNet_holderBall_box`. -/
theorem exists_supNet_holder_box {A : Set (Fin d → ℝ)} (hAc : IsPreconnected A) {R : ℝ}
    (hR : 0 ≤ R) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R) {α L M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < L) (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (A → ℝ), (↑S : Set (A → ℝ)) ⊆ modulusClass A M (fun t => L * t ^ α) ∧
      (S.card : ℝ) ≤ (2 * M / (L * δ ^ α) + 2) * 5 ^ ((2 * R / δ + 2) ^ d) ∧
      ∀ f ∈ modulusClass A M (fun t => L * t ^ α), ∃ g ∈ S,
        ∀ y, |f y - g y| ≤ 3 * (L * δ ^ α) := by
  classical
  have hη : 0 < L * δ ^ α := mul_pos hL (Real.rpow_pos_of_pos hδ α)
  have hA2 : (2 : ℝ) ≤ 2 * M / (L * δ ^ α) + 2 := by
    have : 0 ≤ 2 * M / (L * δ ^ α) := by positivity
    linarith
  have h5 : (1 : ℝ) ≤ 5 ^ ((2 * R / δ + 2) ^ d) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  rcases isEmpty_or_nonempty A with hAe | hAne
  · refine ⟨{fun a => isEmptyElim a}, ?_, ?_, fun f _ =>
      ⟨_, Finset.mem_singleton_self _, fun y => isEmptyElim y⟩⟩
    · intro g hg
      rw [Finset.coe_singleton, mem_singleton_iff] at hg
      subst hg
      exact ⟨fun y => isEmptyElim y, fun y => isEmptyElim y⟩
    · rw [Finset.card_singleton, Nat.cast_one]
      nlinarith
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 hAc
  obtain ⟨S0, hS0c, hS0⟩ := exists_net_of_subset_box hR hA hδ
  obtain ⟨x, hxnet, hxch⟩ := exists_chained_net hS0
  obtain ⟨S, hSC, hSc, hSnet⟩ :=
    exists_supNet_modulusClass hM (monotoneOn_holderModulus hL.le hα0.le) hη hxnet hxch
  refine ⟨S, hSC, hSc.trans ?_, fun f hf => ?_⟩
  · have hratio : L * (2 * δ) ^ α / (L * δ ^ α) = 2 ^ α := by
      rw [Real.mul_rpow (by norm_num) hδ.le]
      field_simp
    have hK : (⌈L * (2 * δ) ^ α / (L * δ ^ α)⌉₊ : ℝ) ≤ 2 := by
      rw [hratio]
      have : (2 : ℝ) ^ α ≤ 2 := by
        calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
          _ = 2 := Real.rpow_one 2
      exact_mod_cast Nat.ceil_le.2 (by exact_mod_cast this)
    have hB : 2 * (⌈L * (2 * δ) ^ α / (L * δ ^ α)⌉₊ : ℝ) + 1 ≤ 5 := by linarith
    have hpow : (2 * (⌈L * (2 * δ) ^ α / (L * δ ^ α)⌉₊ : ℝ) + 1) ^ (S0.card - 1) ≤
        5 ^ ((2 * R / δ + 2) ^ d) := by
      calc _ ≤ (5 : ℝ) ^ (S0.card - 1) := pow_le_pow_left₀ (by positivity) hB _
        _ ≤ (5 : ℝ) ^ S0.card := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        _ = (5 : ℝ) ^ (S0.card : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hS0c
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  · obtain ⟨g, hg, hfg⟩ := hSnet f hf
    exact ⟨g, hg, fun y => (hfg y).trans (le_of_eq (by ring))⟩

/-- **Corollary 2.7.2 for `0 < α ≤ 1`** (p. 225) on a preconnected subset `A` of `[−R, R]^d`:
for every probability measure `Q` on `A`, every `p` and every `η > 6Lδ^α`,
`N_[](η, 𝓕, L_p(Q)) ≤ (2M/(Lδ^α) + 2) · 5^{(2R/δ + 2)^d}`, uniformly in `Q` and `p`. -/
theorem lpBracketingNumber_holder_box_le {A : Set (Fin d → ℝ)} (hAc : IsPreconnected A)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R) {α L M : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hL : 0 < L) (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) (Q : Measure A)
    [IsProbabilityMeasure Q] (p : ℝ≥0∞) {η : ℝ≥0∞}
    (hη : 2 * ENNReal.ofReal (3 * (L * δ ^ α)) < η) :
    ∃ N : ℕ, (N : ℝ) ≤ (2 * M / (L * δ ^ α) + 2) * 5 ^ ((2 * R / δ + 2) ^ d) ∧
      lpBracketingNumber Q p η (modulusClass A M (fun t => L * t ^ α)) ≤ N := by
  obtain ⟨S, hSC, hSc, hSnet⟩ := exists_supNet_holder_box hAc hR hA hα0 hα1 hL hM hδ
  refine ⟨S.card, hSc, lpBracketingNumber_le_of_supNet_prob S (fun g hg => ?_) (B := M)
    (fun g hg => (hSC hg).1) (by positivity) hSnet hη⟩
  exact (continuous_of_mem_modulusClass_holder hL.le hα0 (hSC hg)).measurable

/-- **Corollary 2.7.2 for `0 < α ≤ 1`, entropy form**: for every `ε > 0`,
`log N_[](ε, 𝓕, L_p(Q)) ≤ log(14M/ε + 2) + log 5 · (2R(7L/ε)^{1/α} + 2)^d`, uniformly in the
probability measure `Q` and in `p` (`δ = (ε/(7L))^{1/α}` above). The leading term is of the
book's order `(1/ε)^{d/α}`; the constants are the library's. -/
theorem log_lpBracketingNumber_holder_box_le {A : Set (Fin d → ℝ)} (hAc : IsPreconnected A)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R) {α L M : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hL : 0 < L) (hM : 0 ≤ M) (Q : Measure A) [IsProbabilityMeasure Q]
    (p : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    lpBracketingNumber Q p (ENNReal.ofReal ε) (modulusClass A M (fun t => L * t ^ α)) ≠ ⊤ ∧
      Real.log (lpBracketingNumber Q p (ENNReal.ofReal ε)
        (modulusClass A M (fun t => L * t ^ α))).toNat ≤
        Real.log (14 * M / ε + 2) + Real.log 5 * (2 * R * (7 * L / ε) ^ α⁻¹ + 2) ^ d := by
  set δ := (ε / (7 * L)) ^ α⁻¹ with hδdef
  have hc : 0 < ε / (7 * L) := by positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hc _
  have hδα : δ ^ α = ε / (7 * L) := Real.rpow_inv_rpow hc.le hα0.ne'
  have hLδ : L * δ ^ α = ε / 7 := by rw [hδα]; field_simp
  have hinv : 2 * R / δ = 2 * R * (7 * L / ε) ^ α⁻¹ := by
    rw [hδdef, div_eq_mul_inv, ← Real.inv_rpow hc.le, inv_div]
  have hη : 2 * ENNReal.ofReal (3 * (L * δ ^ α)) < ENNReal.ofReal ε := by
    rw [hLδ, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
  obtain ⟨N, hNb, hN⟩ := lpBracketingNumber_holder_box_le hAc hR hA hα0 hα1 hL hM hδ Q p hη
  have hne : lpBracketingNumber Q p (ENNReal.ofReal ε)
      (modulusClass A M (fun t => L * t ^ α)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top N) hN
  refine ⟨hne, ?_⟩
  have hle : (lpBracketingNumber Q p (ENNReal.ofReal ε)
      (modulusClass A M (fun t => L * t ^ α))).toNat ≤ N := by
    have := ENat.toNat_le_toNat hN (ENat.natCast_ne_top N)
    simpa using this
  have hB1 : 0 < 2 * M / (L * δ ^ α) + 2 := by positivity
  have h5 : 0 < (5 : ℝ) ^ ((2 * R / δ + 2) ^ d) := by positivity
  rcases Nat.eq_zero_or_pos (lpBracketingNumber Q p (ENNReal.ofReal ε)
      (modulusClass A M (fun t => L * t ^ α))).toNat with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have h1 : 0 ≤ Real.log (14 * M / ε + 2) :=
      Real.log_nonneg (by have : 0 ≤ 14 * M / ε := (by positivity); linarith)
    have h2 : 0 ≤ Real.log 5 * (2 * R * (7 * L / ε) ^ α⁻¹ + 2) ^ d :=
      mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
    linarith
  calc Real.log _ ≤ Real.log ((2 * M / (L * δ ^ α) + 2) * 5 ^ ((2 * R / δ + 2) ^ d)) :=
        Real.log_le_log (by exact_mod_cast hpos) ((Nat.cast_le.2 hle).trans hNb)
    _ = Real.log (2 * M / (L * δ ^ α) + 2) + Real.log (5 ^ ((2 * R / δ + 2) ^ d)) :=
        Real.log_mul hB1.ne' h5.ne'
    _ = Real.log (14 * M / ε + 2) + Real.log 5 * (2 * R * (7 * L / ε) ^ α⁻¹ + 2) ^ d := by
        rw [Real.log_rpow (by norm_num), hLδ, hinv, mul_comm _ (Real.log 5),
          show 2 * M / (ε / 7) = 14 * M / ε by rw [div_div_eq_mul_div]; ring]

end HolderBox

/-! ### Brackets from a finite family of bracket pairs -/

section Family

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A finite family of admissible `L_p(Q)` brackets `[l i, u i]`, each of size `< η`, covering
`F`, bounds `N_[](η, F, L_p(Q))` by its cardinality (Definition 2.1.6, p. 132). -/
theorem lpBracketingNumber_le_of_family {Q : Measure 𝒳} {p : ℝ≥0∞} {F : Set (𝒳 → ℝ)}
    {ι : Type*} (S : Finset ι) {l u : ι → 𝒳 → ℝ}
    (hadm : ∀ i ∈ S, LpAdmissible Q p (l i) (u i)) (hle : ∀ i ∈ S, l i ≤ u i) {η : ℝ≥0∞}
    (hsize : ∀ i ∈ S, eLpNorm (u i - l i) p Q < η)
    (hcov : ∀ f ∈ F, ∃ i ∈ S, l i ≤ f ∧ f ≤ u i) :
    lpBracketingNumber Q p η F ≤ S.card := by
  classical
  let e := S.equivFin
  refine iInf₂_le_of_le S.card ⟨fun k => (l (e.symm k), u (e.symm k)),
    fun k => ⟨hadm _ (e.symm k).2, hle _ (e.symm k).2, hsize _ (e.symm k).2⟩,
    fun f hf => ?_⟩ le_rfl
  obtain ⟨i, hi, h1, h2⟩ := hcov f hf
  exact ⟨e ⟨i, hi⟩, by simpa using h1, by simpa using h2⟩

end Family

/-! ### Subgraphs (Corollary 2.7.22) -/

section Subgraph

variable {Y : Type*} [MeasurableSpace Y]

/-- The indicator of the strict subgraph `{(y, t) : t < g y}` of `g : Y → ℝ`. -/
noncomputable def subgraphInd (g : Y → ℝ) : Y × ℝ → ℝ :=
  {z : Y × ℝ | z.2 < g z.1}.indicator 1

theorem measurable_subgraphInd {g : Y → ℝ} (hg : Measurable g) : Measurable (subgraphInd g) :=
  measurable_const.indicator (measurableSet_lt measurable_snd (hg.comp measurable_fst))

/-- The band between the subgraphs of `g − ε` and `g + ε` has `(ν ⊗ λ)`-measure `2ε ν(Y)`. -/
theorem prod_volume_band {ν : Measure Y} [SFinite ν] {g : Y → ℝ} (hg : Measurable g)
    (ε : ℝ) :
    (ν.prod volume) {z : Y × ℝ | g z.1 - ε ≤ z.2 ∧ z.2 < g z.1 + ε} =
      ENNReal.ofReal (2 * ε) * ν univ := by
  have hm : MeasurableSet {z : Y × ℝ | g z.1 - ε ≤ z.2 ∧ z.2 < g z.1 + ε} :=
    (measurableSet_le ((hg.comp measurable_fst).sub_const ε) measurable_snd).inter
      (measurableSet_lt measurable_snd ((hg.comp measurable_fst).add_const ε))
  rw [Measure.prod_apply hm]
  have : ∀ y, volume (Prod.mk y ⁻¹' {z : Y × ℝ | g z.1 - ε ≤ z.2 ∧ z.2 < g z.1 + ε}) =
      ENNReal.ofReal (2 * ε) := by
    intro y
    have : Prod.mk y ⁻¹' {z : Y × ℝ | g z.1 - ε ≤ z.2 ∧ z.2 < g z.1 + ε} =
        Ico (g y - ε) (g y + ε) := by ext t; simp
    rw [this, Real.volume_Ico]
    congr 1; ring
  simp_rw [this, lintegral_const]

/-- **Corollary 2.7.22, general form** (p. 251). Let `Q` be a finite measure on `Y × ℝ` with
`Q ≤ c · (ν ⊗ λ)` (a density bounded by `c` relative to `ν ⊗ λ`, `ν` s-finite). If `S` is a
uniform `ε`-net of measurable functions for a class `G` of functions `Y → ℝ`, then the
subgraphs `{t < g(y)}`, `g ∈ G`, satisfy `N_[](η, ·, L_p(Q)) ≤ #S` for `0 < p < ∞` and every
`η > (2εc ν(Y))^{1/p}`. The book has `Y = [0, 1]^{d−1}`, `ν` Lebesgue measure, `c = ‖q‖_∞`.
The subgraph `{t < g(y)}` is unbounded below; intersecting all subgraphs with a fixed set (as
in the book, inside `[0, 1]^d`) does not increase the count, since brackets restrict too. -/
theorem lpBracketingNumber_subgraph_le {ν : Measure Y} [SFinite ν] {Q : Measure (Y × ℝ)}
    [IsFiniteMeasure Q] {c : ℝ≥0∞} (hQ : Q ≤ c • ν.prod volume) {G : Set (Y → ℝ)}
    (S : Finset (Y → ℝ)) (hSm : ∀ g ∈ S, Measurable g) {ε : ℝ} (hε : 0 ≤ ε)
    (hnet : ∀ f ∈ G, ∃ g ∈ S, ∀ y, |f y - g y| ≤ ε) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {η : ℝ≥0∞} (hη : (c * (ENNReal.ofReal (2 * ε) * ν univ)) ^ (1 / p.toReal) < η) :
    lpBracketingNumber Q p η (subgraphInd '' G) ≤ S.card := by
  classical
  have hmem : ∀ {g : Y → ℝ}, Measurable g → MemLp (subgraphInd g) p Q := fun hg =>
    MemLp.of_bound (measurable_subgraphInd hg).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        simp only [subgraphInd, Set.indicator, Pi.one_apply]
        split_ifs <;> simp)
  refine lpBracketingNumber_le_of_family S (l := fun g => subgraphInd (g - fun _ => ε))
    (u := fun g => subgraphInd (g + fun _ => ε)) (fun g hg => ?_) (fun g hg => ?_)
    (fun g hg => ?_) ?_
  · have h1 : Measurable (g - fun _ => ε) := (hSm g hg).sub measurable_const
    have h2 : Measurable (g + fun _ => ε) := (hSm g hg).add measurable_const
    exact ⟨measurable_subgraphInd h1, measurable_subgraphInd h2, (hmem h1).eLpNorm_lt_top,
      (hmem h2).eLpNorm_lt_top⟩
  · intro z
    simp only [subgraphInd, Set.indicator, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply,
      Pi.one_apply]
    split_ifs with h1 h2 <;> (try simp only [not_lt] at *) <;> linarith
  · -- the size: the band has `Q`-measure at most `c 2ε ν(Y)`
    have hband : (subgraphInd (g + fun _ => ε) - subgraphInd (g - fun _ => ε)) =
        {z : Y × ℝ | g z.1 - ε ≤ z.2 ∧ z.2 < g z.1 + ε}.indicator (fun _ => (1 : ℝ)) := by
      funext z
      simp only [subgraphInd, Set.indicator, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply,
        Pi.one_apply]
      split_ifs <;> (try simp only [not_lt, not_and_or] at *) <;>
        first | (norm_num; done) | linarith | (obtain h | h := ‹_ ∨ _› <;> linarith)
    have hm : MeasurableSet {z : Y × ℝ | g z.1 - ε ≤ z.2 ∧ z.2 < g z.1 + ε} :=
      (measurableSet_le (((hSm g hg).comp measurable_fst).sub_const ε) measurable_snd).inter
        (measurableSet_lt measurable_snd (((hSm g hg).comp measurable_fst).add_const ε))
    rw [hband, eLpNorm_indicator_const hm.nullMeasurableSet hp0 hptop, eNorm_one, one_mul]
    refine lt_of_le_of_lt ?_ hη
    gcongr
    calc Q _ ≤ (c • ν.prod volume) {z : Y × ℝ | g z.1 - ε ≤ z.2 ∧ z.2 < g z.1 + ε} := hQ _
      _ = c * (ENNReal.ofReal (2 * ε) * ν univ) := by
        rw [_root_.smul_apply, smul_eq_mul, prod_volume_band (hSm g hg) ε]
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hnet f hf
    refine ⟨g, hg, fun z => ?_, fun z => ?_⟩ <;>
      simp only [subgraphInd, Set.indicator, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply,
        Pi.one_apply] <;>
      have := abs_le.1 (hfg z.1) <;>
      split_ifs <;> (try simp only [not_lt] at *) <;>
        linarith [this.1, this.2]

end Subgraph

/-! ### Uniform distance and Hausdorff distance of epigraphs (Corollary 2.7.15) -/

section Epigraph

variable {X : Type*} [PseudoMetricSpace X]

/-- **The key inequality in the proof of Corollary 2.7.15** (p. 245). Let `f, g : X → ℝ` be
`L`-Lipschitz, and let `A, B ⊆ X × ℝ` (max metric) contain the graphs of `f`, `g` and lie in
their epigraphs (for instance the epigraphs, or the truncated epigraphs
`{(x, t) : f x ≤ t ≤ 1}` when `f ≤ 1`). Then `|f x − g x| ≤ (1 + L) h(A, B)` for every `x`, `h`
the Hausdorff distance (assumed finite). The book uses the Euclidean metric on `ℝ^{d+1}`, which
dominates the max metric, so the inequality holds there as well. -/
theorem abs_sub_le_mul_hausdorffDist {f g : X → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * dist x y) (hg : ∀ x y, |g x - g y| ≤ L * dist x y)
    {A B : Set (X × ℝ)} (hA1 : ∀ x, (x, f x) ∈ A) (hA2 : ∀ z ∈ A, f z.1 ≤ z.2)
    (hB1 : ∀ x, (x, g x) ∈ B) (hB2 : ∀ z ∈ B, g z.1 ≤ z.2)
    (hfin : hausdorffEDist A B ≠ ⊤) (x : X) :
    |f x - g x| ≤ (1 + L) * hausdorffDist A B := by
  -- one direction, for a pair `(f, A)`, `(g, B)` with `f x ≤ g x`
  have key : ∀ (f g : X → ℝ) (A B : Set (X × ℝ)), (∀ x y, |g x - g y| ≤ L * dist x y) →
      (∀ x, (x, f x) ∈ A) → (∀ x, (x, g x) ∈ B) → (∀ z ∈ B, g z.1 ≤ z.2) →
      hausdorffEDist A B ≠ ⊤ → g x - f x ≤ (1 + L) * hausdorffDist A B := by
    intro f g A B hg hA1 hB1 hB2 hfin
    have hBne : B.Nonempty := ⟨_, hB1 x⟩
    have h1 : (g x - f x) / (1 + L) ≤ infDist (x, f x) B := by
      refine (le_infDist hBne).2 fun z hz => ?_
      rw [div_le_iff₀ (by linarith), Prod.dist_eq]
      have h2 := hB2 z hz
      have h3 := hg x z.1
      have h4 : |g x - g z.1| ≤ L * max (dist x z.1) (dist (f x) z.2) :=
        h3.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hL)
      have h5 : z.2 - f x ≤ max (dist x z.1) (dist (f x) z.2) := by
        refine le_trans ?_ (le_max_right _ _)
        rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _
      nlinarith [(abs_le.1 h4).2]
    have h6 := infDist_le_hausdorffDist_of_mem (hA1 x) hfin
    have h7 := h1.trans h6
    rwa [div_le_iff₀ (by linarith), mul_comm] at h7
  rcases le_total (f x) (g x) with hfg | hfg
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key f g A B hg hA1 hB1 hB2 hfin
  · rw [abs_of_nonneg (by linarith), hausdorffDist_comm]
    exact key g f B A hf hB1 hA1 hA2 (by rwa [hausdorffEDist_comm])

/-- The truncated epigraph `{(x, t) : f x ≤ t ≤ 1}` of §2.7.4 (p. 245, supergraph intersected
with `C × [0, 1]`). -/
def truncEpigraph (f : X → ℝ) : Set (X × ℝ) := {z | f z.1 ≤ z.2 ∧ z.2 ≤ 1}

/-- **Corollary 2.7.15, reduction to convex sets** (p. 244–245). For a class `F` of
`L`-Lipschitz functions `X → ℝ` bounded above by `1`, a Hausdorff `ε`-net (finite Hausdorff
distance) of truncated epigraphs drawn from a finite `S ⊆ F` is a uniform `(1 + L)ε`-net.
Combined with Lemma 2.7.12 (Bronštein's entropy bound for convex sets, proved up to a factor
`log(1/ε)` as `exists_hausdorffNet_convex`; it enters here only through the net `S`) applied
in `ℝ^{d+1}` (exponent `((d + 1) − 1)/2 = d/2`) this gives the corollary. `hnet` needs centers
in `F`, whereas Bronštein's centers are arbitrary convex sets; passing to centers in `F` costs
a factor `2` in `ε`. This matches the book for
`X ⊆ EuclideanSpace ℝ (Fin d)`; under the sup metric on `Fin d → ℝ` the Lipschitz constant
changes by a factor `√d`. Convexity of the functions is not used. -/
theorem supNet_of_hausdorffNet_truncEpigraph {F : Set (X → ℝ)} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ f ∈ F, (∀ x, f x ≤ 1) ∧ ∀ x y, |f x - f y| ≤ L * dist x y)
    (S : Finset (X → ℝ)) (hS : (↑S : Set (X → ℝ)) ⊆ F) {ε : ℝ}
    (hnet : ∀ f ∈ F, ∃ g ∈ S, hausdorffEDist (truncEpigraph f) (truncEpigraph g) ≠ ⊤ ∧
      hausdorffDist (truncEpigraph f) (truncEpigraph g) ≤ ε) :
    ∀ f ∈ F, ∃ g ∈ S, ∀ x, |f x - g x| ≤ (1 + L) * ε := by
  intro f hf
  obtain ⟨g, hgS, hfin, hd⟩ := hnet f hf
  have hg := hF g (hS hgS)
  refine ⟨g, hgS, fun x => (abs_sub_le_mul_hausdorffDist hL (hF f hf).2 hg.2
    (fun x => show (x, f x) ∈ truncEpigraph f from ⟨le_rfl, (hF f hf).1 x⟩) (fun z hz => hz.1)
    (fun x => show (x, g x) ∈ truncEpigraph g from ⟨le_rfl, hg.1 x⟩)
    (fun z hz => hz.1) hfin x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left hd (by linarith)

end Epigraph

/-! ### Hölder subgraphs (Corollary 2.7.22, `α ≤ 1`) -/

section HolderSubgraph

variable {d : ℕ}

/-- **Corollary 2.7.22 for `0 < α ≤ 1`** (p. 251): subgraphs of the Hölder class on a
preconnected subset `A` of `[−R, R]^d` (sup metric). For a finite measure `Q` on `A × ℝ` with
`Q ≤ c · (ν ⊗ λ)`, `0 < p < ∞` and `η > (6cLδ^α ν(A))^{1/p}`,
`N_[](η, subgraphs, L_p(Q)) ≤ (2M/(Lδ^α) + 2) · 5^{(2R/δ + 2)^d}`. With
`η^p ≍ δ^α` the log count is `≍ δ^{−d} ≍ (1/η)^{dp/α}`; this is the book's
`(1/ε)^{(d−1)r/α}`, whose domain `[0, 1]^{d−1}` has dimension `d − 1`. Constants are the
library's. -/
theorem lpBracketingNumber_holderSubgraph_le {A : Set (Fin d → ℝ)} (hAc : IsPreconnected A)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R) {α L M : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hL : 0 < L) (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) {ν : Measure A} [SFinite ν]
    {Q : Measure (A × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞} (hQ : Q ≤ c • ν.prod volume)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {η : ℝ≥0∞}
    (hη : (c * (ENNReal.ofReal (2 * (3 * (L * δ ^ α))) * ν univ)) ^ (1 / p.toReal) < η) :
    ∃ N : ℕ, (N : ℝ) ≤ (2 * M / (L * δ ^ α) + 2) * 5 ^ ((2 * R / δ + 2) ^ d) ∧
      lpBracketingNumber Q p η (subgraphInd '' modulusClass A M (fun t => L * t ^ α)) ≤ N := by
  obtain ⟨S, hSC, hSc, hSnet⟩ := exists_supNet_holder_box hAc hR hA hα0 hα1 hL hM hδ
  refine ⟨S.card, hSc, lpBracketingNumber_subgraph_le hQ S (fun g hg => ?_) (by positivity)
    hSnet hp0 hptop hη⟩
  exact (continuous_of_mem_modulusClass_holder hL.le hα0 (hSC hg)).measurable

end HolderSubgraph

/-! ### Convex sets (Corollary 2.7.13) -/

section ConvexSets

/-- The inner parallel set `εC = {x : d(x, Cᶜ) > ε}` of the proof of Corollary 2.7.13
(p. 243). -/
def innerParallel {E : Type*} [PseudoMetricSpace E] (ε : ℝ) (C : Set E) : Set E :=
  {x | ENNReal.ofReal ε < infEDist x Cᶜ}

theorem innerParallel_subset {E : Type*} [PseudoMetricSpace E] (ε : ℝ) (C : Set E) :
    innerParallel ε C ⊆ C := by
  intro x hx
  by_contra hxC
  have : infEDist x Cᶜ = 0 := infEDist_zero_of_mem hxC
  simp [innerParallel, this] at hx

theorem innerParallel_subset_thickening {E : Type*} [PseudoMetricSpace E] {ε : ℝ}
    (hε : 0 < ε) (C : Set E) : innerParallel ε C ⊆ thickening ε C := fun x hx =>
  mem_thickening_iff_infEDist_lt.2
    (by rw [infEDist_zero_of_mem (innerParallel_subset ε C hx)]; exact ENNReal.ofReal_pos.2 hε)

/-- **Sandwich of convex sets** (proof of Corollary 2.7.13, p. 243): in a real inner product
space, if `D` is convex and complete and `h(C, D) < ε`, then `εC ⊆ D`, by projection onto `D`.
The other inclusion `D ⊆ C^ε` holds for all sets: `subset_thickening_of_hausdorffEDist_lt`.
The book states both inclusions without proof. -/
theorem innerParallel_subset_of_hausdorffEDist_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C D : Set E} (hDc : Convex ℝ D) (hDcomp : IsComplete D) {ε : ℝ}
    (h : hausdorffEDist C D < ENNReal.ofReal ε) : innerParallel ε C ⊆ D := by
  intro x hx
  by_contra hxD
  rcases D.eq_empty_or_nonempty with hD | hDne
  · have hC : C = ∅ := by
      by_contra hC
      have := nonempty_of_hausdorffEDist_ne_top (Set.ne_empty_iff_nonempty.1 hC) h.ne_top
      rw [hD] at this
      exact not_nonempty_empty this
    simp [innerParallel, hC, infEDist_zero_of_mem (mem_univ x)] at hx
  obtain ⟨v, hvD, hv⟩ := exists_norm_eq_iInf_of_complete_convex hDne hDcomp hDc x
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hDc hvD).1 hv
  set a := x - v with hadef
  have ha : 0 < ‖a‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hxD (h ▸ hvD))
  set h' := (hausdorffEDist C D).toReal
  have hh' : hausdorffEDist C D = ENNReal.ofReal h' := (ENNReal.ofReal_toReal h.ne_top).symm
  have hh'0 : 0 ≤ h' := ENNReal.toReal_nonneg
  have hh'ε : h' < ε := ENNReal.toReal_lt_of_lt_ofReal h
  set s := (h' + ε) / 2
  have hs0 : 0 < s := by
    have : 0 < ε := lt_of_le_of_lt hh'0 hh'ε
    positivity
  have hsε : s < ε := by rw [show s = (h' + ε) / 2 from rfl]; linarith
  have hsh : h' < s := by rw [show s = (h' + ε) / 2 from rfl]; linarith
  set y := x + (s / ‖a‖) • a
  have hxy : dist x y = s := by
    rw [dist_eq_norm, show x - y = -((s / ‖a‖) • a) by simp [y], norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos hs0 ha), div_mul_cancel₀ _ ha.ne']
  have hyC : y ∈ C := by
    by_contra hyC
    have h1 := infEDist_le_edist_of_mem (x := x) (show y ∈ Cᶜ from hyC)
    rw [edist_dist, hxy] at h1
    have h2 := lt_of_lt_of_le hx h1
    rw [ENNReal.ofReal_lt_ofReal_iff hs0] at h2
    linarith
  have hfar : ENNReal.ofReal s ≤ infEDist y D := by
    refine le_infEDist.2 fun w hw => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hiw := hinner w hw
    have hyw : y - w = a - (w - v) + (s / ‖a‖) • a := by
      simp only [y, hadef]; abel
    have hip : inner ℝ (y - w) (a) = ‖a‖ ^ 2 - inner ℝ (w - v) (a) + s * ‖a‖ := by
      rw [hyw, inner_add_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      field_simp
    have hcomm : inner ℝ (w - v) (a) = inner ℝ (a) (w - v) := real_inner_comm _ _
    have hcs := real_inner_le_norm (y - w) a
    rw [dist_eq_norm]
    have : s * ‖a‖ ≤ ‖y - w‖ * ‖a‖ := by nlinarith [sq_nonneg ‖a‖]
    exact le_of_mul_le_mul_right this ha
  have h3 := (hfar.trans (infEDist_le_hausdorffEDist_of_mem hyC)).trans_eq hh'
  rw [ENNReal.ofReal_le_ofReal_iff hh'0] at h3
  linarith

/-- If `h(C, D) < ε` then `D ⊆ C^ε`, for arbitrary sets in a pseudometric space (the second
inclusion in the proof of Corollary 2.7.13, p. 243). -/
theorem subset_thickening_of_hausdorffEDist_lt {E : Type*} [PseudoMetricSpace E]
    {C D : Set E} {ε : ℝ} (h : hausdorffEDist C D < ENNReal.ofReal ε) :
    D ⊆ thickening ε C := fun x hx =>
  mem_thickening_iff_infEDist_lt.2
    ((infEDist_le_hausdorffEDist_of_mem hx).trans_lt (by rwa [hausdorffEDist_comm]))

/-- **Corollary 2.7.13, general form** (p. 243). Let `𝒞` be a class of convex, complete
subsets of a real inner product space and `S` a finite family of sets such that every `D ∈ 𝒞`
is within Hausdorff distance `< ε` of some `C ∈ S`. Then the indicators of `𝒞` satisfy
`N_[](η, 𝒞, L_p(Q)) ≤ #S` for every finite measure `Q`, `0 < p < ∞`, and every `η` exceeding
all `Q(C^ε ∖ εC)^{1/p}`, `C ∈ S`; the brackets are `[1_{εC}, 1_{C^ε}]`.

The entropy bound of Lemma 2.7.12 (Bronštein; the number of sets in `S`) and the bound
`λ(C^ε ∖ εC) ≤ K₀ε` that the book uses with `Q ≤ ‖q‖_∞ λ` to bound the bracket sizes by
`(‖q‖_∞ K₀ ε)^{1/r}` (stated without proof there) enter here through the hypotheses. Both are
discharged for convex bodies in a Euclidean ball, the entropy bound up to a factor `log(1/ε)`,
in `lpBracketingNumber_convexBodies_le` (`Bracketing/BronsteinEntropy.lean`), whose centers are
convex polytopes. -/
theorem lpBracketingNumber_convexSets_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {Q : Measure E}
    [IsFiniteMeasure Q] {𝒞 : Set (Set E)} (h𝒞 : ∀ D ∈ 𝒞, Convex ℝ D ∧ IsComplete D)
    (S : Finset (Set E)) {ε : ℝ} (hε : 0 < ε)
    (hnet : ∀ D ∈ 𝒞, ∃ C ∈ S, hausdorffEDist C D < ENNReal.ofReal ε) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) {η : ℝ≥0∞}
    (hη : ∀ C ∈ S, Q (thickening ε C \ innerParallel ε C) ^ (1 / p.toReal) < η) :
    lpBracketingNumber Q p η ((fun D => D.indicator (1 : E → ℝ)) '' 𝒞) ≤ S.card := by
  classical
  have hmi : ∀ C : Set E, MeasurableSet (innerParallel ε C) := fun C =>
    measurableSet_lt measurable_const continuous_infEDist.measurable
  have hmt : ∀ C : Set E, MeasurableSet (thickening ε C) := fun C =>
    isOpen_thickening.measurableSet
  have hmem : ∀ {s : Set E}, MeasurableSet s → MemLp (s.indicator (1 : E → ℝ)) p Q :=
    fun hs => MemLp.of_bound ((measurable_const.indicator hs).aestronglyMeasurable) 1
      (Eventually.of_forall fun z => by
        simp only [Set.indicator, Pi.one_apply]
        split_ifs <;> simp)
  have hind : ∀ {s t : Set E}, s ⊆ t → s.indicator (1 : E → ℝ) ≤ t.indicator 1 :=
    fun hst z => Set.indicator_le_indicator_of_subset hst (fun _ => zero_le_one) z
  refine lpBracketingNumber_le_of_family S (l := fun C => (innerParallel ε C).indicator 1)
    (u := fun C => (thickening ε C).indicator 1)
    (fun C _ => ⟨measurable_const.indicator (hmi C), measurable_const.indicator (hmt C),
      (hmem (hmi C)).eLpNorm_lt_top, (hmem (hmt C)).eLpNorm_lt_top⟩)
    (fun C _ => hind (innerParallel_subset_thickening hε C)) (fun C hC => ?_) ?_
  · have : (thickening ε C).indicator (1 : E → ℝ) - (innerParallel ε C).indicator 1 =
        (thickening ε C \ innerParallel ε C).indicator (fun _ => (1 : ℝ)) :=
      (Set.indicator_sdiff (innerParallel_subset_thickening hε C) _).symm
    show eLpNorm ((thickening ε C).indicator (1 : E → ℝ) - (innerParallel ε C).indicator 1) p Q
      < η
    rw [this, eLpNorm_indicator_const ((hmt C).diff (hmi C)).nullMeasurableSet hp0 hptop,
      eNorm_one, one_mul]
    exact hη C hC
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨C, hC, hCD⟩ := hnet D hD
    exact ⟨C, hC, hind (innerParallel_subset_of_hausdorffEDist_lt (h𝒞 D hD).1 (h𝒞 D hD).2 hCD),
      hind (subset_thickening_of_hausdorffEDist_lt hCD)⟩

end ConvexSets

/-! ### Gluing nets over a partition (Corollary 2.7.3) -/

section Partition

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {J : Type*} [MeasurableSpace J]
  [MeasurableSingletonClass J] [Countable J]

/-- The function equal to `c j` on the cell `κ⁻¹{j}` for `j ∈ J₀`, and to `0` elsewhere. -/
noncomputable def gluedCenter (κ : 𝒳 → J) (J₀ : Finset J) (c : ∀ j ∈ J₀, 𝒳 → ℝ) : 𝒳 → ℝ :=
  fun x => ∑ j ∈ J₀.attach, (κ ⁻¹' {j.1}).indicator (c j.1 j.2) x

omit [MeasurableSpace 𝒳] [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] in
theorem gluedCenter_of_mem {κ : 𝒳 → J} {J₀ : Finset J} (c : ∀ j ∈ J₀, 𝒳 → ℝ) {x : 𝒳}
    (hx : κ x ∈ J₀) : gluedCenter κ J₀ c x = c (κ x) hx x := by
  classical
  unfold gluedCenter
  rw [Finset.sum_eq_single ⟨κ x, hx⟩]
  · exact Set.indicator_of_mem (by simp) _
  · intro j _ hj
    refine Set.indicator_of_notMem (fun h => hj (Subtype.ext ?_)) _
    simpa using h.symm
  · intro h; exact absurd (Finset.mem_attach _ _) h

omit [MeasurableSpace 𝒳] [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] in
theorem gluedCenter_of_notMem {κ : 𝒳 → J} {J₀ : Finset J} (c : ∀ j ∈ J₀, 𝒳 → ℝ) {x : 𝒳}
    (hx : κ x ∉ J₀) : gluedCenter κ J₀ c x = 0 := by
  unfold gluedCenter
  refine Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun h => hx ?_) _
  have : κ x = j.1 := h
  rw [this]; exact j.2

/-- **Corollary 2.7.3, the bracket construction** (pp. 225–226). Let `κ : 𝒳 → J` index a
measurable partition of `𝒳` into countably many cells `𝒳_j = κ⁻¹{j}`. Suppose that, for each
`j` in a finite set `J₀`, the restrictions of `F` to `𝒳_j` have a uniform `a_j`-net `S_j`
(measurable centers in `L_p(Q)`), and that on every other cell `|f| ≤ a_j` for all `f ∈ F`.
Then the glued brackets give `N_[](η, F, L_p(Q)) ≤ ∏_{j ∈ J₀} #S_j` for every
`η > 2‖a_κ‖_{Q,p}`; for `0 < p < ∞`, `‖a_κ‖_{Q,p}^p = Σ_j a_j^p Q(𝒳_j)`
(`eLpNorm_comp_cell`). The book takes radii `εa_j`, `J₀ = {j : εa_j ≤ M_j}` with the Hölder
bound of Theorem 2.7.1 on each cell, and then optimizes the `a_j`; that last step is
`lpBracketingNumber_le_of_partition_weights` (`Bracketing/ClassesOptimizedWeights.lean`). Theorem
2.7.1 for every `α > 0` is `exists_supNet_holderBall_box`. -/
theorem lpBracketingNumber_le_of_partition {Q : Measure 𝒳} {p : ℝ≥0∞} {F : Set (𝒳 → ℝ)}
    {κ : 𝒳 → J} (hκ : Measurable κ) (J₀ : Finset J) (S : J → Finset (𝒳 → ℝ))
    (hSm : ∀ j ∈ J₀, ∀ g ∈ S j, Measurable g) (hSL : ∀ j ∈ J₀, ∀ g ∈ S j, eLpNorm g p Q < ∞)
    (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j) (hwL : eLpNorm (fun x => a (κ x)) p Q < ∞)
    (hnet : ∀ f ∈ F, ∀ j ∈ J₀, ∃ g ∈ S j, ∀ x, κ x = j → |f x - g x| ≤ a j)
    (hout : ∀ f ∈ F, ∀ x, κ x ∉ J₀ → |f x| ≤ a (κ x)) {η : ℝ≥0∞}
    (hη : 2 * eLpNorm (fun x => a (κ x)) p Q < η) :
    lpBracketingNumber Q p η F ≤ ∏ j ∈ J₀, (S j).card := by
  classical
  have hcell : ∀ j : J, MeasurableSet (κ ⁻¹' {j}) := fun j => hκ (measurableSet_singleton j)
  have hcard : (J₀.pi S).card = ∏ j ∈ J₀, (S j).card := Finset.card_pi _ _
  rw [← hcard]
  refine lpBracketingNumber_le_of_net (J₀.pi S) (g := gluedCenter κ J₀)
    (w := fun x => a (κ x)) (fun c hc => ?_) (fun c hc => ?_)
    ((measurable_of_countable a).comp hκ) hwL (fun x => ha0 _) (fun f hf => ?_) hη
  · exact Finset.measurable_sum _ fun j _ =>
      (hSm j.1 j.2 _ (Finset.mem_pi.1 hc j.1 j.2)).indicator (hcell j.1)
  · rcases eq_or_ne p 0 with rfl | hp
    · have hm : Measurable (gluedCenter κ J₀ c) := Finset.measurable_sum _ fun j _ =>
        (hSm j.1 j.2 _ (Finset.mem_pi.1 hc j.1 j.2)).indicator (hcell j.1)
      rw [eLpNorm_exponent_zero hm.aestronglyMeasurable]
      exact ENNReal.zero_lt_top
    · apply (memLp_iff_eLpNorm_of_ne_zero hp).1
      exact memLp_finsetSum _ fun j _ =>
        ((memLp_iff_eLpNorm_of_ne_zero hp).2
          (hSL j.1 j.2 _ (Finset.mem_pi.1 hc j.1 j.2))).indicator (hcell j.1).nullMeasurableSet
  · let c : ∀ j ∈ J₀, 𝒳 → ℝ := fun j hj => (hnet f hf j hj).choose
    refine ⟨c, Finset.mem_pi.2 fun j hj => (hnet f hf j hj).choose_spec.1, fun x => ?_⟩
    by_cases hx : κ x ∈ J₀
    · rw [gluedCenter_of_mem c hx]
      exact (hnet f hf (κ x) hx).choose_spec.2 x rfl
    · rw [gluedCenter_of_notMem c hx, sub_zero]
      exact hout f hf x hx

/-- The `L_p(Q)` norm of a function that is constant, equal to `a_j ≥ 0`, on each cell
`κ⁻¹{j}` of a countable measurable partition: `‖a_κ‖_{Q,p} = (Σ_j a_j^p Q(κ⁻¹{j}))^{1/p}`
for `0 < p < ∞` (the bracket size `2ε(Σ_j a_j^r Q(𝒳_j))^{1/r}` of p. 226). -/
theorem eLpNorm_comp_cell {Q : Measure 𝒳} {κ : 𝒳 → J} (hκ : Measurable κ) (a : J → ℝ)
    (ha0 : ∀ j, 0 ≤ a j) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLpNorm (fun x => a (κ x)) p Q =
      (∑' j, ENNReal.ofReal (a j) ^ p.toReal * Q (κ ⁻¹' {j})) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (f := fun x => a (κ x))
    ((measurable_of_countable a).comp hκ).aestronglyMeasurable]
  congr 1
  have hg : Measurable fun j : J => ‖a j‖ₑ ^ p.toReal := measurable_of_countable _
  rw [← lintegral_map hg hκ, lintegral_countable']
  refine tsum_congr fun j => ?_
  rw [Measure.map_apply hκ (measurableSet_singleton j), Real.eNorm_eq_ofReal (ha0 j)]

end Partition

end EmpiricalProcess
