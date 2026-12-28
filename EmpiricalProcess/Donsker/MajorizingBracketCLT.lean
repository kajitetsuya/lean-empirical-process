/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.WeakBracketChaining
import EmpiricalProcess.Donsker.IndependentProcesses

/-!
# The central limit theorem for arrays under weak-`L₂` brackets on admissible partitions

van der Vaart and Wellner (2023), §2.11.2, Theorem 2.11.11 (p. 303, proof pp. 307–310), in the
form in which its proof is carried out: the index set carries a fixed (independent of `n`)
sequence of nested admissible partitions whose sets have radii `r_j(t)`, and the oscillations of
the processes over these sets are bounded in `L₂` and weak `L₂` by the radii.

## Main declarations

* `runMin`: running minima, which make the oscillation majorants nonincreasing in the level.
* `envTrunc`: the processes truncated at a fixed level of their envelopes.
* `exists_weakBracketChain_envTrunc`: the truncated processes carry the chaining data of
  `WeakBracketChain` (with doubled radii).
* `measure_oscillation_le_of_weakBracket`: the estimate at a fixed `n`.
* `partitionCondition_of_weakBracket`: the partition condition (1.5.5) of Theorem 1.5.6 for the
  centered sums `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})`.
* `asymptoticallyTight_of_weakBracket`, `exists_weakConv_of_weakBracket`: **Theorem 2.11.11 in
  partition form**: asymptotic tightness given tight coordinates, and weak convergence given
  convergent marginals.

## Hypotheses and deviations

* (Lindeberg) measurable envelopes `F_{ni} ≥ |Z_{ni}(·, t)|`, integrable for all large `n`, with
  `∑ᵢ E F_{ni} 1{F_{ni} > η} → 0` for every `η > 0` (the first display of Theorem 2.11.11, for
  the measurable cover of `‖Z_{ni}‖`).
* (Partitions) labelings `c j : T → ℕ` of nested partitions, the `j`th with at most
  `e^{2ʲ} − 1` sets, and radii `r_j(t) > 0` constant on the sets, with
  `sup_t ∑_{j > j₀} (r_{j−1}(t) + r_j(t)) 2^{j/2} → 0` as `j₀ → ∞`. The book derives such
  partitions from a Gaussian-dominated semimetric through Proposition 2.2.21 and Lemma 2.11.21;
  see the module docstring of `EmpiricalProcess.Donsker.WeakBracketChaining` for why the
  nonuniform weights of Lemma 2.11.21 are replaced by admissible partitions here.
* (`L₂`) `∑ᵢ E (Z_{ni}(s) − Z_{ni}(t))² ≤ r_j(t)²` for `s, t` in one set of level `j`, for every
  `n` (the book's second display gives this with `ρ²(s, t)` when the sets have
  `ρ`-diameter at most `r_j`).
* (Weak `L₂`) for every set of level `j` with a point `t`, a measurable `D_{ni} ≥ |Z_{ni}(s) −
  Z_{ni}(t)|` (all `s` in the set) with `sup_{x>0} x² ∑ᵢ P(D_{ni} > x) ≤ r_j(t)²`, for every
  `n` (the third display of Theorem 2.11.11 for the measurable covers of the oscillations, which
  is equivalent to the book's outer-probability form).
* Conclusion: the partition condition of Theorem 1.5.6, hence asymptotic tightness **given
  tightness of the coordinates** and weak convergence given convergence of the marginals. The
  book asserts asymptotic tightness without the coordinate condition; that assertion is false:
  for a one-point index set, `ρ = 0` (the standard deviation semimetric of `G = 0`), `mₙ = n²` and
  `Z_{ni} = εᵢ/√n` with Rademacher signs `εᵢ`, all three displays hold while
  `∑ᵢ Z_{ni}` has variance `n` and is not tight.

## Non-vacuity

A formal example in which all hypotheses hold on a finite index set is
`partitionCondition_bool_example` (in `EmpiricalProcess.Donsker.GaussianDominatedCLT`). The
standard example with a nontrivial (infinite-dimensional) conclusion is
the uniform empirical process `Z_{ni}(t) = n^{−1/2} 1{Uᵢ ≤ t}`, `t ∈ [0, 1]`, with
`d(s, t) = (2|s − t|)^{1/2}` (the standard deviation semimetric of `√2` times Brownian motion)
and `μ` Lebesgue measure: the `L₂` distances are `|s − t| ≤ d(s, t)²`, a `d`-ball of radius `r`
is an interval of length at most `r²`, so `x² ∑ᵢ P(n^{−1/2} 1{Uᵢ ∈ B} > x) ≤ r²`, and
`μ(B(t, ε)) ≥ min(ε²/2, 1)` gives (2.11.22); the partitions are those produced from `μ` by
`exists_admissible_tail_of_majorizing`. It is not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### Running minima -/

section RunMin

variable {α : Type*}

/-- The running minimum `min_{p ≤ j} f_p`. -/
noncomputable def runMin (f : ℕ → α → ℝ) : ℕ → α → ℝ
  | 0 => f 0
  | j + 1 => fun a => min (runMin f j a) (f (j + 1) a)

theorem runMin_le (f : ℕ → α → ℝ) (j : ℕ) (a : α) : runMin f j a ≤ f j a := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact min_le_right _ _

theorem runMin_succ_le (f : ℕ → α → ℝ) (j : ℕ) (a : α) : runMin f (j + 1) a ≤ runMin f j a :=
  min_le_left _ _

theorem le_runMin {f : ℕ → α → ℝ} {j : ℕ} {a : α} {x : ℝ} (h : ∀ p ≤ j, x ≤ f p a) :
    x ≤ runMin f j a := by
  induction j with
  | zero => exact h 0 le_rfl
  | succ j ih => exact le_min (ih fun p hp => h p (by omega)) (h (j + 1) le_rfl)

theorem runMin_congr {f g : ℕ → α → ℝ} {j : ℕ} {a : α} (h : ∀ p ≤ j, f p a = g p a) :
    runMin f j a = runMin g j a := by
  induction j with
  | zero => exact h 0 le_rfl
  | succ j ih =>
    change min _ _ = min _ _
    rw [ih fun p hp => h p (by omega), h (j + 1) le_rfl]

theorem measurable_runMin [MeasurableSpace α] {f : ℕ → α → ℝ} (hf : ∀ j, Measurable (f j))
    (j : ℕ) : Measurable (runMin f j) := by
  induction j with
  | zero => exact hf 0
  | succ j ih => exact ih.min (hf (j + 1))

end RunMin

/-! ### Truncated processes carry the chaining data -/

section Truncation

variable {T 𝒳 : Type*} {m : ℕ}

open scoped Classical in
/-- The processes truncated at level `K` of their envelopes: `Zᵢ 1{Fᵢ ≤ K}`. -/
noncomputable def envTrunc (F : Fin m → 𝒳 → ℝ) (Z : Fin m → 𝒳 → T → ℝ) (K : ℝ) :
    Fin m → 𝒳 → T → ℝ :=
  fun i y t => if F i y ≤ K then Z i y t else 0

theorem abs_envTrunc_sub_le (F : Fin m → 𝒳 → ℝ) (Z : Fin m → 𝒳 → T → ℝ) (K : ℝ) (i : Fin m)
    (y : 𝒳) (s t : T) :
    |envTrunc F Z K i y s - envTrunc F Z K i y t| ≤ |Z i y s - Z i y t| := by
  unfold envTrunc
  split_ifs
  · exact le_rfl
  · simp

theorem abs_envTrunc_le {F : Fin m → 𝒳 → ℝ} {Z : Fin m → 𝒳 → T → ℝ}
    (hZF : ∀ i y t, |Z i y t| ≤ F i y) (K : ℝ) (i : Fin m) (y : 𝒳) (t : T) :
    |envTrunc F Z K i y t| ≤ max K 0 := by
  unfold envTrunc
  split_ifs with h
  · exact (hZF i y t).trans (h.trans (le_max_left _ _))
  · simp

theorem abs_sub_envTrunc_le {F : Fin m → 𝒳 → ℝ} {Z : Fin m → 𝒳 → T → ℝ}
    (hZF : ∀ i y t, |Z i y t| ≤ F i y) (K : ℝ) (i : Fin m) (y : 𝒳) (t : T) :
    |Z i y t - envTrunc F Z K i y t| ≤ {z : ℝ | K < z}.indicator id (F i y) := by
  unfold envTrunc
  split_ifs with h
  · rw [sub_self, abs_zero]
    simp only [Set.indicator_apply]
    split_ifs
    · exact (abs_nonneg _).trans (hZF i y t)
    · exact le_rfl
  · have hK : K < F i y := not_le.1 h
    simp [hK, hZF i y t]

theorem measurable_envTrunc [MeasurableSpace 𝒳] {F : Fin m → 𝒳 → ℝ} {Z : Fin m → 𝒳 → T → ℝ}
    (hFm : ∀ i, Measurable (F i)) (hZm : ∀ i t, Measurable fun y => Z i y t) (K : ℝ) (i : Fin m)
    (t : T) : Measurable fun y => envTrunc F Z K i y t := by
  unfold envTrunc
  exact Measurable.ite (measurableSet_le (hFm i) measurable_const) (hZm i t) measurable_const

end Truncation

/-! ### The chaining data for the truncated processes -/

section Construction

variable {T 𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- **The truncated processes carry the chaining data.** Given nested admissible partitions
with radii `r`, `L₂` bounds and weak-`L₂` oscillation majorants (anchored at a point of each
set), the processes `Zᵢ 1{Fᵢ ≤ K}` form a `WeakBracketChain` with radii `2 r` whose oscillation
majorants are at most `2 K`. The majorants are twice the given ones at the chosen point of each
set (so that they bound all oscillations inside the set), their running minima over the levels,
capped at `2 K` and set to `0` where `Fᵢ > K`. -/
theorem exists_weakBracketChain_envTrunc (Q : Fin m → Measure 𝒳)
    {Z : Fin m → 𝒳 → T → ℝ} (hZm : ∀ i t, Measurable fun y => Z i y t)
    {F : Fin m → 𝒳 → ℝ} (hFm : ∀ i, Measurable (F i)) (hZF : ∀ i y t, |Z i y t| ≤ F i y)
    {c : ℕ → T → ℕ} (hnest : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t)
    (hcard : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    {r : ℕ → T → ℝ} (hr : ∀ j t, 0 < r j t) (hrc : ∀ j s t, c j s = c j t → r j s = r j t)
    (hL2 : ∀ j s t, c j s = c j t →
      ∑ i, ∫⁻ y, ‖Z i y s - Z i y t‖ₑ ^ 2 ∂Q i ≤ ENNReal.ofReal (r j t ^ 2))
    (hweak : ∀ j t, ∃ D : Fin m → 𝒳 → ℝ, (∀ i, Measurable (D i)) ∧
      (∀ i y s, c j s = c j t → |Z i y s - Z i y t| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, Q i {y | x < D i y} ≤
        ENNReal.ofReal (r j t ^ 2))
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : WeakBracketChain Q (envTrunc F Z K), C.c = c ∧ (∀ j t, C.r j t = 2 * r j t) ∧
      ∀ j i y t, C.D j i y t ≤ 2 * K := by
  classical
  choose D hDm hDo hDw using hweak
  set Dc : ℕ → Fin m → 𝒳 → T → ℝ := fun j i y t => 2 * D j (cellRep c j t) i y with hDc
  set Dm : ℕ → Fin m → 𝒳 → T → ℝ := fun j i y t => runMin (fun p y => Dc p i y t) j y
    with hDmdef
  have hDcm : ∀ j i t, Measurable fun y => Dc j i y t := fun j i t =>
    (hDm j _ i).const_mul 2
  have hDmm : ∀ j i t, Measurable fun y => Dm j i y t := fun j i t =>
    measurable_runMin (fun p => hDcm p i t) j
  have hDc_cell : ∀ j i y s t, c j s = c j t → Dc j i y s = Dc j i y t := by
    intro j i y s t h
    simp only [hDc, cellRep_congr h]
  have hDm_cell : ∀ j i y s t, c j s = c j t → Dm j i y s = Dm j i y t := by
    intro j i y s t h
    exact runMin_congr fun p hp => hDc_cell p i y s t (label_eq_of_le hnest hp h)
  have hosc_c : ∀ j i y s t, c j s = c j t → |Z i y s - Z i y t| ≤ Dc j i y t := by
    intro j i y s t h
    have hs : c j s = c j (cellRep c j t) := h.trans (cellRep_spec c j t).symm
    have ht : c j t = c j (cellRep c j t) := (cellRep_spec c j t).symm
    have h1 := hDo j (cellRep c j t) i y s hs
    have h2 := hDo j (cellRep c j t) i y t ht
    calc |Z i y s - Z i y t| ≤ |Z i y s - Z i y (cellRep c j t)| +
          |Z i y t - Z i y (cellRep c j t)| := by
          rw [abs_sub_comm (Z i y t)]; exact abs_sub_le _ _ _
      _ ≤ Dc j i y t := by simp only [hDc]; linarith
  refine ⟨{
    c := c
    nested := hnest
    card_le := hcard
    r := fun j t => 2 * r j t
    r_pos := fun j t => by have := hr j t; positivity
    r_cell := fun j s t h => by simp only [hrc j s t h]
    D := fun j i y t => if F i y ≤ K then min (Dm j i y t) (2 * K) else 0
    D_meas := fun j i t => Measurable.ite (measurableSet_le (hFm i) measurable_const)
      ((hDmm j i t).min measurable_const) measurable_const
    D_cell := fun j i y s t h => by simp only [hDm_cell j i y s t h]
    D_osc := fun j i y s t h => by
      unfold envTrunc
      by_cases hF : F i y ≤ K
      · simp only [hF, ite_true]
        refine le_min (le_runMin fun p hp => hosc_c p i y s t (label_eq_of_le hnest hp h)) ?_
        calc |Z i y s - Z i y t| ≤ |Z i y s| + |Z i y t| := abs_sub _ _
          _ ≤ 2 * K := by linarith [hZF i y s, hZF i y t]
      · simp [hF]
    D_anti := fun j i y t => by
      by_cases hF : F i y ≤ K
      · simp only [hF, ite_true]
        exact min_le_min_right _ (runMin_succ_le _ _ _)
      · simp [hF]
    D_weak := fun j t x hx => by
      have hsub : ∀ i, {y | x < (if F i y ≤ K then min (Dm j i y t) (2 * K) else 0)} ⊆
          {y | x / 2 < D j (cellRep c j t) i y} := by
        intro i y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        split_ifs at hy with hF
        · have h1 : min (Dm j i y t) (2 * K) ≤ Dc j i y t :=
            (min_le_left _ _).trans (runMin_le (fun p y => Dc p i y t) j y)
          have : x < Dc j i y t := lt_of_lt_of_le hy h1
          simp only [hDc] at this
          linarith
        · exact absurd hy (not_lt.2 hx.le)
      have hw := hDw j (cellRep c j t) (x / 2) (by positivity)
      rw [hrc j _ t (cellRep_spec c j t)] at hw
      calc ENNReal.ofReal (x ^ 2) * ∑ i, Q i {y | x <
            (if F i y ≤ K then min (Dm j i y t) (2 * K) else 0)}
          ≤ ENNReal.ofReal 4 * (ENNReal.ofReal ((x / 2) ^ 2) *
              ∑ i, Q i {y | x / 2 < D j (cellRep c j t) i y}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
            refine mul_le_mul' (le_of_eq ?_) (Finset.sum_le_sum fun i _ => measure_mono (hsub i))
            congr 1
            ring
        _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (r j t ^ 2) := by gcongr
        _ = ENNReal.ofReal ((2 * r j t) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]
            ring_nf
    W_meas := measurable_envTrunc hFm hZm K
    L2 := fun j s t h => by
      refine le_trans (Finset.sum_le_sum fun i _ => lintegral_mono fun y => ?_)
        ((hL2 j s t h).trans (ENNReal.ofReal_le_ofReal ?_))
      · gcongr
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (abs_envTrunc_sub_le F Z K i y s t)
      · have := hr j t
        nlinarith }, rfl, fun j t => rfl, fun j i y t => ?_⟩
  show (if F i y ≤ K then min (Dm j i y t) (2 * K) else 0) ≤ 2 * K
  split_ifs
  · exact min_le_right _ _
  · linarith

end Construction

/-! ### The estimate at a fixed `n` -/

section FixedN

variable {T 𝒳 : Type*} {m : ℕ}

/-- A positive function that is constant on the sets of a partition into finitely many sets is
bounded below by a positive constant. -/
theorem exists_pos_le_of_label {c : T → ℕ} (hfin : (range c).Finite) {f : T → ℝ}
    (hf : ∀ t, 0 < f t) (hfc : ∀ s t, c s = c t → f s = f t) : ∃ ρ > 0, ∀ t, ρ ≤ f t := by
  classical
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨1, one_pos, fun t => isEmptyElim t⟩
  have hfinf : (range f).Finite := by
    refine (hfin.image fun l => if h : ∃ t, c t = l then f h.choose else 0).subset ?_
    rintro _ ⟨t, rfl⟩
    have hex : ∃ t', c t' = c t := ⟨t, rfl⟩
    refine ⟨c t, ⟨t, rfl⟩, ?_⟩
    simp only [dite_eq_left hex]
    exact hfc _ _ hex.choose_spec
  have hne : hfinf.toFinset.Nonempty := ⟨f t₀, by simp⟩
  refine ⟨hfinf.toFinset.min' hne, ?_, fun t => Finset.min'_le _ _ (by simp)⟩
  obtain ⟨t, ht⟩ : hfinf.toFinset.min' hne ∈ range f := by
    simpa using Finset.min'_mem _ hne
  rw [← ht]
  exact hf t

variable [MeasurableSpace 𝒳]

/-- **The estimate behind Theorem 2.11.11 at a fixed `n`.** Under the hypotheses of
`exists_weakBracketChain_envTrunc`, with integrable envelopes `Fᵢ` and
`X(t) = ∑ᵢ (Zᵢ(t) − E Zᵢ(t))`, let `ρ ≤ r_{j₀}` be a positive lower bound of the radii at level
`j₀`, `K = ρ/√(2^{j₀+1})`, `u ≥ 1`, and let the chaining sums from `j₀` be at most `B` with
`48 u B ≤ ε/2`. Then the probability that `|X(s) − X(t)| > ε` for some `s, t` in one set of
level `j₀` is at most `∑ⱼ 4 e^{(1−u)2ʲ} + (16/ε) ∑ᵢ E Fᵢ 1{Fᵢ > K}`. -/
theorem measure_oscillation_le_of_weakBracket (Q : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (Q i)]
    {Z : Fin m → 𝒳 → T → ℝ} (hZm : ∀ i t, Measurable fun y => Z i y t)
    {F : Fin m → 𝒳 → ℝ} (hFm : ∀ i, Measurable (F i)) (hFi : ∀ i, Integrable (F i) (Q i))
    (hZF : ∀ i y t, |Z i y t| ≤ F i y)
    {c : ℕ → T → ℕ} (hnest : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t)
    (hcard : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    {r : ℕ → T → ℝ} (hr : ∀ j t, 0 < r j t) (hrc : ∀ j s t, c j s = c j t → r j s = r j t)
    (hL2 : ∀ j s t, c j s = c j t →
      ∑ i, ∫⁻ y, ‖Z i y s - Z i y t‖ₑ ^ 2 ∂Q i ≤ ENNReal.ofReal (r j t ^ 2))
    (hweak : ∀ j t, ∃ D : Fin m → 𝒳 → ℝ, (∀ i, Measurable (D i)) ∧
      (∀ i y s, c j s = c j t → |Z i y s - Z i y t| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, Q i {y | x < D i y} ≤
        ENNReal.ofReal (r j t ^ 2))
    {X : (Fin m → 𝒳) → T → ℝ} (hX : ∀ x t, X x t = ∑ i, (Z i (x i) t - ∫ y, Z i y t ∂Q i))
    {j₀ : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρr : ∀ t, ρ ≤ r j₀ t) {u B ε : ℝ} (hu : 1 ≤ u)
    (hε : 0 < ε) (hB : ∀ t q, ∑ j ∈ Finset.Ioc j₀ q, (r (j - 1) t + r j t) * √(2 ^ j) ≤ B)
    (hBε : 48 * u * B ≤ ε / 2) :
    Measure.pi Q {x | ∃ s t, c j₀ s = c j₀ t ∧ ε < |X x s - X x t|} ≤
      ∑' j : ℕ, ENNReal.ofReal (4 * exp ((1 - u) * 2 ^ j)) +
      ENNReal.ofReal (16 / ε) * ∑ i, ∫⁻ y, ENNReal.ofReal
        ({z : ℝ | ρ / √(2 ^ (j₀ + 1)) < z}.indicator id (F i y)) ∂Q i := by
  set K := ρ / √(2 ^ (j₀ + 1) : ℝ) with hKdef
  have hσ : 0 < √(2 ^ (j₀ + 1) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hK : 0 < K := div_pos hρ hσ
  obtain ⟨C, hCc, hCr, hCD⟩ := exists_weakBracketChain_envTrunc Q hZm hFm hZF hnest hcard hr
    hrc hL2 hweak hK.le
  have htr : ∀ i y t, C.D j₀ i y t ≤ C.lev j₀ t := by
    intro i y t
    refine (hCD j₀ i y t).trans ?_
    unfold WeakBracketChain.lev
    rw [hCr, hKdef, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [hρr t]) hσ.le
  have hBC : ∀ t q, ∑ j ∈ Finset.Ioc j₀ q, (C.r (j - 1) t + C.r j t) * √(2 ^ j) ≤ 2 * B := by
    intro t q
    simp only [hCr]
    calc ∑ j ∈ Finset.Ioc j₀ q, (2 * r (j - 1) t + 2 * r j t) * √(2 ^ j)
        = 2 * ∑ j ∈ Finset.Ioc j₀ q, (r (j - 1) t + r j t) * √(2 ^ j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * B := by linarith [hB t q]
  have hchain := C.measure_exists_lt_abs_le htr hu hBC
  set G : Fin m → 𝒳 → ℝ := fun i y => {z : ℝ | K < z}.indicator id (F i y) with hGdef
  have hGm : ∀ i, Measurable (G i) := fun i =>
    (measurable_id.indicator measurableSet_Ioi).comp (hFm i)
  have hG0 : ∀ i y, 0 ≤ G i y := fun i y =>
    Set.indicator_nonneg (fun z hz => le_of_lt (hK.trans hz)) _
  have hGi : ∀ i, Integrable (G i) (Q i) := by
    intro i
    refine (hFi i).norm.mono' (hGm i).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 i y), Real.norm_eq_abs]
    simp only [hGdef, Set.indicator_apply, Set.mem_ofPred_eq, id]
    split_ifs
    · exact le_abs_self _
    · exact abs_nonneg _
  set R : (Fin m → 𝒳) → ℝ := fun x => ∑ i, G i (x i) + ∑ i, ∫ y, G i y ∂Q i with hRdef
  have hZti : ∀ i t, Integrable (fun y => envTrunc F Z K i y t) (Q i) := fun i t =>
    WeakBracketChain.integrable_of_abs_le_const (measurable_envTrunc hFm hZm K i t)
      (abs_envTrunc_le hZF K i · t)
  have hZi : ∀ i t, Integrable (fun y => Z i y t) (Q i) := fun i t =>
    (hFi i).mono' (hZm i t).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hZF i y t)
  set Xt : (Fin m → 𝒳) → T → ℝ := fun x t =>
    ∑ i, (envTrunc F Z K i (x i) t - ∫ y, envTrunc F Z K i y t ∂Q i) with hXtdef
  have hXXt : ∀ x t, |X x t - Xt x t| ≤ R x := by
    intro x t
    rw [hX]
    have heq : ∑ i, (Z i (x i) t - ∫ y, Z i y t ∂Q i) - Xt x t = ∑ i, ((Z i (x i) t -
        envTrunc F Z K i (x i) t) - ∫ y, (Z i y t - envTrunc F Z K i y t) ∂Q i) := by
      rw [hXtdef, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sub (hZi i t) (hZti i t)]
      ring
    rw [heq]
    show _ ≤ ∑ i, G i (x i) + ∑ i, ∫ y, G i y ∂Q i
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_sub _ _).trans (add_le_add (abs_sub_envTrunc_le hZF K i _ t) ?_)
    exact abs_integral_le_integral_abs.trans (integral_mono ((hZi i t).sub (hZti i t)).abs
      (hGi i) fun y => abs_sub_envTrunc_le hZF K i y t)
  have hcent : ∀ x t, C.centeredIncr j₀ x t = Xt x t - Xt x (C.rep j₀ t) := by
    intro x t
    unfold WeakBracketChain.centeredIncr
    rw [hXtdef, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (hZti i t) (hZti i _)]
    ring
  have hrep : ∀ s t, c j₀ s = c j₀ t → C.rep j₀ s = C.rep j₀ t := by
    intro s t h
    unfold WeakBracketChain.rep
    rw [hCc]
    exact cellRep_congr h
  have hsub : {x | ∃ s t, c j₀ s = c j₀ t ∧ ε < |X x s - X x t|} ⊆
      {x | ∃ t, 12 * u * (2 * B) < |C.centeredIncr j₀ x t|} ∪
        {x | ENNReal.ofReal (ε / 8) ≤ ENNReal.ofReal (R x)} := by
    rintro x ⟨s, t, hst, hlt⟩
    by_contra hx
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_le] at hx
    obtain ⟨h1, h2⟩ := hx
    have hR : R x < ε / 8 := by
      by_contra h
      exact absurd (ENNReal.ofReal_le_ofReal (not_lt.1 h)) (not_le.2 h2)
    have hs := h1 s
    have ht := h1 t
    rw [hcent] at hs ht
    rw [hrep s t hst] at hs
    have e1 := abs_le.1 (hXXt x s)
    have e2 := abs_le.1 (hXXt x t)
    have e3 := abs_le.1 (hXXt x (C.rep j₀ t))
    have e4 := abs_le.1 hs
    have e5 := abs_le.1 ht
    have e6 := lt_abs.1 hlt
    rcases e6 with e6 | e6 <;> nlinarith
  have hRm : Measurable fun x : Fin m → 𝒳 => ENNReal.ofReal (R x) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (Finset.measurable_sum _ fun i _ => (hGm i).comp (measurable_pi_apply i)).add
      measurable_const
  have hRint : ∫⁻ x, ENNReal.ofReal (R x) ∂Measure.pi Q ≤
      2 * ∑ i, ∫⁻ y, ENNReal.ofReal (G i y) ∂Q i := by
    calc ∫⁻ x, ENNReal.ofReal (R x) ∂Measure.pi Q
        ≤ ∫⁻ x, (∑ i, ENNReal.ofReal (G i (x i)) +
            ENNReal.ofReal (∑ i, ∫ y, G i y ∂Q i)) ∂Measure.pi Q := by
          refine lintegral_mono fun x => ?_
          rw [hRdef]
          refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ le_rfl)
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hG0 i _]
      _ = ∑ i, ∫⁻ y, ENNReal.ofReal (G i y) ∂Q i + ∑ i, ∫⁻ y, ENNReal.ofReal (G i y) ∂Q i := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_finsetSum (f := fun i (a : Fin m → 𝒳) => ENNReal.ofReal (G i (a i))) _
              fun i _ => ((hGm i).comp (measurable_pi_apply i)).ennreal_ofReal]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => (measurePreserving_eval Q i).lintegral_comp
              (hGm i).ennreal_ofReal
          · rw [lintegral_const, measure_univ, mul_one,
              ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg (hG0 i)]
            exact Finset.sum_congr rfl fun i _ =>
              ofReal_integral_eq_lintegral_ofReal (hGi i) (ae_of_all _ (hG0 i))
      _ = 2 * ∑ i, ∫⁻ y, ENNReal.ofReal (G i y) ∂Q i := by rw [two_mul]
  have hRmeas : Measure.pi Q {x | ENNReal.ofReal (ε / 8) ≤ ENNReal.ofReal (R x)} ≤
      ENNReal.ofReal (16 / ε) * ∑ i, ∫⁻ y, ENNReal.ofReal (G i y) ∂Q i := by
    refine (meas_ge_le_lintegral_div hRm.aemeasurable (by simp; positivity)
      ENNReal.ofReal_ne_top).trans ?_
    calc (∫⁻ x, ENNReal.ofReal (R x) ∂Measure.pi Q) / ENNReal.ofReal (ε / 8)
        ≤ (2 * ∑ i, ∫⁻ y, ENNReal.ofReal (G i y) ∂Q i) / ENNReal.ofReal (ε / 8) := by
          gcongr
      _ = ENNReal.ofReal (16 / ε) * ∑ i, ∫⁻ y, ENNReal.ofReal (G i y) ∂Q i := by
          rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity), ← mul_assoc,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
          ring
  calc Measure.pi Q {x | ∃ s t, c j₀ s = c j₀ t ∧ ε < |X x s - X x t|}
      ≤ Measure.pi Q ({x | ∃ t, 12 * u * (2 * B) < |C.centeredIncr j₀ x t|} ∪
          {x | ENNReal.ofReal (ε / 8) ≤ ENNReal.ofReal (R x)}) := measure_mono hsub
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hchain hRmeas)

end FixedN

/-! ### Theorem 2.11.11 in partition form -/

section Asymptotic

variable {T : Type*} {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **Theorem 2.11.11, the partition condition** (van der Vaart and Wellner (2023), p. 303;
proof pp. 307–310), for a fixed sequence of nested admissible partitions: under the Lindeberg
condition on the envelopes, the `L₂` and weak-`L₂` bounds by the radii (for every `n`) and
vanishing chaining sums `sup_t ∑_{j > j₀} (r_{j−1}(t) + r_j(t)) 2^{j/2} → 0`, the centered sums
`Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` satisfy the partition condition (1.5.5) of Theorem 1.5.6 with the
partitions of the sequence. See the module docstring for the hypotheses and for the comparison
with the book. -/
theorem partitionCondition_of_weakBracket
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (c : ℕ → T → ℕ) (hnest : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t)
    (hcard : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (r : ℕ → T → ℝ) (hr : ∀ j t, 0 < r j t) (hrc : ∀ j s t, c j s = c j t → r j s = r j t)
    (htail : ∀ B : ℝ, 0 < B → ∃ j₀, ∀ t q,
      ∑ j ∈ Finset.Ioc j₀ q, (r (j - 1) t + r j t) * √(2 ^ j) ≤ B)
    (hL2 : ∀ n j s t, c j s = c j t →
      ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤ ENNReal.ofReal (r j t ^ 2))
    (hweak : ∀ n j t, ∃ D : Fin (m n) → 𝒳 n → ℝ, (∀ i, Measurable (D i)) ∧
      (∀ i y s, c j s = c j t → |Z n i y s - Z n i y t| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (r j t ^ 2)) :
    PartitionCondition (fun n => Measure.pi (P n)) X atTop := by
  classical
  intro ε η hε hη
  obtain ⟨u, hu, hsum⟩ := exists_tsum_ofReal_four_mul_exp_lt (η := η / 2) (by positivity)
  set B := ε / (96 * u) with hBdef
  have hu0 : 0 < u := by linarith
  obtain ⟨j₀, hj₀⟩ := htail B (by positivity)
  have hfin : (range (c j₀)).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro htop
    have := hcard j₀
    rw [htop] at this
    simp at this
  obtain ⟨ρ, hρ, hρr⟩ := exists_pos_le_of_label hfin (hr j₀) (hrc j₀)
  set K := ρ / √(2 ^ (j₀ + 1) : ℝ) with hKdef
  have hK : 0 < K := div_pos hρ (Real.sqrt_pos.2 (by positivity))
  set L := hfin.toFinset with hL
  refine ⟨L.card, fun a => {t | c j₀ t = (L.equivFin.symm a : ℕ)}, fun t => ?_, ?_⟩
  · refine ⟨L.equivFin ⟨c j₀ t, by simp [hL]⟩, ?_⟩
    simp
  have hBε : 48 * u * B ≤ ε / 2 := by
    rw [hBdef]
    field_simp
    linarith
  have hev := (hLind K hK).eventually (ge_mem_nhds
    (ENNReal.ofReal_pos.2 (by positivity : 0 < η * ε / 64)))
  refine lt_of_le_of_lt (limsup_le_of_le (h := ?_) (a := ENNReal.ofReal (3 * η / 4)))
    ((ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith))
  filter_upwards [hFi, hev] with n hFin hLn
  have hosc : {ω | OscEvent (fun a => {t | c j₀ t = (L.equivFin.symm a : ℕ)}) ε (X n ω)} ⊆
      {x | ∃ s t, c j₀ s = c j₀ t ∧ ε < |X n x s - X n x t|} := by
    rintro x ⟨a, s, hs, t, ht, hlt⟩
    exact ⟨s, t, (hs : c j₀ s = _).trans (ht : c j₀ t = _).symm, hlt⟩
  calc Measure.pi (P n) {ω | OscEvent (fun a => {t | c j₀ t = (L.equivFin.symm a : ℕ)}) ε
        (X n ω)}
      ≤ Measure.pi (P n) {x | ∃ s t, c j₀ s = c j₀ t ∧ ε < |X n x s - X n x t|} :=
        measure_mono hosc
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (4 * exp ((1 - u) * 2 ^ j)) +
        ENNReal.ofReal (16 / ε) * ∑ i, ∫⁻ y, ENNReal.ofReal
          ({z : ℝ | ρ / √(2 ^ (j₀ + 1)) < z}.indicator id (F n i y)) ∂P n i :=
        measure_oscillation_le_of_weakBracket (P n) (hZm n) (hFm n) hFin (hZF n) hnest hcard hr
          hrc (hL2 n) (hweak n) (X := fun x t => X n x t) (hX n) hρ hρr hu hε (hj₀) hBε
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (16 / ε) * ENNReal.ofReal (η * ε / 64) := by
        gcongr
    _ = ENNReal.ofReal (3 * η / 4) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        field_simp
        ring

/-- **Theorem 2.11.11, asymptotic tightness, in partition form** (van der Vaart and Wellner
(2023), p. 303): under the hypotheses of `partitionCondition_of_weakBracket`, if every coordinate
`Xₙ(t)` is asymptotically tight, then `Xₙ` is asymptotically tight in `ℓ^∞(T)` (Theorem 1.5.6).
The coordinate condition is needed (see the module docstring). -/
theorem asymptoticallyTight_of_weakBracket
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (c : ℕ → T → ℕ) (hnest : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t)
    (hcard : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (r : ℕ → T → ℝ) (hr : ∀ j t, 0 < r j t) (hrc : ∀ j s t, c j s = c j t → r j s = r j t)
    (htail : ∀ B : ℝ, 0 < B → ∃ j₀, ∀ t q,
      ∑ j ∈ Finset.Ioc j₀ q, (r (j - 1) t + r j t) * √(2 ^ j) ≤ B)
    (hL2 : ∀ n j s t, c j s = c j t →
      ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤ ENNReal.ofReal (r j t ^ 2))
    (hweak : ∀ n j t, ∃ D : Fin (m n) → 𝒳 n → ℝ, (∀ i, Measurable (D i)) ∧
      (∀ i y s, c j s = c j t → |Z n i y s - Z n i y t| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (r j t ^ 2))
    (hcoord : ∀ t, AsymptoticallyTight (fun n => Measure.pi (P n)) (fun n x => X n x t) atTop) :
    AsymptoticallyTight (fun n => Measure.pi (P n)) X atTop :=
  asymptoticallyTight_of_partition hcoord (partitionCondition_of_weakBracket hZm hX F hFm hFi
    hZF hLind c hnest hcard r hr hrc htail hL2 hweak)

/-- **Theorem 2.11.11, weak convergence, in partition form** (van der Vaart and Wellner (2023),
p. 303, "It converges in distribution provided it converges marginally"): under the hypotheses
of `partitionCondition_of_weakBracket`, if the finite-dimensional marginals of `Xₙ` converge
weakly to laws `Lm k c`, then `Xₙ` converges weakly in `ℓ^∞(T)` to a tight Borel probability
measure with these marginals (Theorems 1.5.4 and 1.5.6). -/
theorem exists_weakConv_of_weakBracket [Nonempty T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (c : ℕ → T → ℕ) (hnest : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t)
    (hcard : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (r : ℕ → T → ℝ) (hr : ∀ j t, 0 < r j t) (hrc : ∀ j s t, c j s = c j t → r j s = r j t)
    (htail : ∀ B : ℝ, 0 < B → ∃ j₀, ∀ t q,
      ∑ j ∈ Finset.Ioc j₀ q, (r (j - 1) t + r j t) * √(2 ^ j) ≤ B)
    (hL2 : ∀ n j s t, c j s = c j t →
      ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤ ENNReal.ofReal (r j t ^ 2))
    (hweak : ∀ n j t, ∃ D : Fin (m n) → 𝒳 n → ℝ, (∀ i, Measurable (D i)) ∧
      (∀ i y s, c j s = c j t → |Z n i y s - Z n i y t| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (r j t ^ 2))
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T),
      WeakConv (fun n => Measure.pi (P n)) (fun n x => coordVec c (X n x)) atTop (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      ∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c) :=
  exists_weakConv_of_asymptoticallyTight Lm
    (asymptoticallyTight_of_weakBracket hZm hX F hFm hFi hZF hLind c hnest hcard r hr hrc htail
      hL2 hweak fun t => asymptoticallyTight_apply_of_weakConv t (hmarg 1 ![t])) hmarg

end Asymptotic

end EmpiricalProcess
