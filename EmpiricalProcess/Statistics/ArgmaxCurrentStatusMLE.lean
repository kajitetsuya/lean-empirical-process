/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxCurrentStatusSwitching

/-!
# The current status estimator is the maximum likelihood estimator

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.15 (pp. 405–406): with observations
`(Δᵢ, Tᵢ)`, `Δᵢ = 1{Xᵢ ≤ Tᵢ}`, the maximum likelihood estimator of `F` maximizes
`∑ᵢ (Δᵢ log F(Tᵢ) + (1 − Δᵢ) log(1 − F(Tᵢ)))`, and is the slope of the greatest convex minorant
of the cumulative-sum diagram (the book cites Theorems 1.5.1 and 1.2.1 of Robertson, Wright and
Dykstra (1988)). This file proves that identification directly, for every sample, in the general
setting of a sample space `𝒳`, an observed event `A ⊆ 𝒳` and an observation time `T : 𝒳 → ℝ`.

## Main declarations

* An abstract isotonic framework for real data `δ` indexed by a finite type and ordered by
  `τ`: a fit `p` with the switching property (`{p < a}` is a lower half-line in `τ` for every
  `a`) and the minimality property (`{p < a}` minimizes `∑_{τ ≤ s} (δ − a)` over half-lines).
  `Isotonic.mono`, `Isotonic.blockSum_nonneg`, `Isotonic.blockSum_eq_zero`,
  `Isotonic.sum_le_zero` (the first-order inequality `∑ h(p)(δ − p)(q − p) ≤ 0` for every
  `τ`-nondecreasing `q` and `h ≥ 0`), `Isotonic.nonneg`, `Isotonic.le_one`, and
  `Isotonic.prod_le`: the fit maximizes the Bernoulli likelihood among `τ`-nondecreasing
  `[0, 1]`-valued fits.
* `CurrentStatus.gcmEstimator_obs_lt_iff`: the switching relation `F̂ₙ(Tᵢ) < a ⟺ Tᵢ ≤ ŝₙ(a)` at
  the observation times.
* `CurrentStatus.gcmEstimator_isMLE`: **the current status estimator is the maximum likelihood
  estimator**: its values at the observation times are in `[0, 1]`, nondecreasing in `Tᵢ`, and
  maximize `∏ᵢ F(Tᵢ)^{Δᵢ}(1 − F(Tᵢ))^{1−Δᵢ}` among all such values.
* `CurrentStatus.gcmEstimator_isMLE_cdf`: the same with a nondecreasing `[0, 1]`-valued version
  `F̃ₙ` of the estimator (constant between observation times, `0` left of all of them),
  compared with all nondecreasing `[0, 1]`-valued `F`.

## Compared with the book

* The likelihood is written as a product (with the conventions of real arithmetic, so values `0`
  and `1` are allowed) rather than as a sum of logarithms; ties among observation times are
  allowed.
* The book notes that the maximizer is not unique away from the observation times; the
  statements compare values at the observation times only, and `gcmEstimator_isMLE_cdf` fixes one
  version.
* The identification is proved directly; Robertson, Wright and Dykstra (1988) is not used.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology

namespace Isotonic

section Isotonic

variable {ι : Type*} [Fintype ι] {τ δ p : ι → ℝ}

/-- A set of indices closed downwards in `τ` is a half-line `{i : τ i ≤ s}`. -/
private theorem exists_iff_le_of_downClosed (τ : ι → ℝ) {P : ι → Prop}
    (hP : ∀ i j, τ j ≤ τ i → P i → P j) : ∃ s, ∀ i, P i ↔ τ i ≤ s := by
  classical
  by_cases h : ∃ i, P i
  · obtain ⟨i₁, hi₁⟩ := h
    obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (Finset.univ.filter P) τ
      ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁⟩⟩
    refine ⟨τ k, fun i => ⟨fun hi => hkmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
      fun hi => hP k i hi (Finset.mem_filter.1 hk).2⟩⟩
  · push Not at h
    refine ⟨-1 - ∑ j, |τ j|, fun i => ⟨fun hi => absurd hi (h i), fun hi => ?_⟩⟩
    have h1 : |τ i| ≤ ∑ j, |τ j| :=
      Finset.single_le_sum (f := fun j => |τ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (τ i)
    linarith

omit [Fintype ι] in
/-- Monotonicity of the fit: under the switching property, `τ i ≤ τ j → p i ≤ p j`. -/
theorem mono (hsw : ∀ a, ∃ σ, ∀ i, p i < a ↔ τ i ≤ σ) {i j : ι} (hij : τ i ≤ τ j) :
    p i ≤ p j := by
  by_contra h
  push Not at h
  obtain ⟨σ, hσ⟩ := hsw (p i)
  exact lt_irrefl _ ((hσ i).2 (hij.trans ((hσ j).1 h)))

/-- The minimality property extends from half-lines to every set closed downwards in `τ`. -/
private theorem min_downClosed
    (hmin : ∀ a s, ∑ i, (if p i < a then δ i - a else 0) ≤
      ∑ i, (if τ i ≤ s then δ i - a else 0))
    (a : ℝ) {P : ι → Prop} [DecidablePred P] (hP : ∀ i j, τ j ≤ τ i → P i → P j) :
    ∑ i, (if p i < a then δ i - a else 0) ≤ ∑ i, (if P i then δ i - a else 0) := by
  obtain ⟨s, hs⟩ := exists_iff_le_of_downClosed τ hP
  refine (hmin a s).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : P i
  · rw [ite_eq_left h, ite_eq_left ((hs i).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hs i).2 h')]

/-- **Partial block sums are nonnegative**: for every level `c` and every set `P` closed
downwards in `τ`, `∑_{p i = c, P i} (δ i − c) ≥ 0`. -/
theorem blockSum_nonneg (hsw : ∀ a, ∃ σ, ∀ i, p i < a ↔ τ i ≤ σ)
    (hmin : ∀ a s, ∑ i, (if p i < a then δ i - a else 0) ≤
      ∑ i, (if τ i ≤ s then δ i - a else 0))
    (c : ℝ) {P : ι → Prop} [DecidablePred P] (hP : ∀ i j, τ j ≤ τ i → P i → P j) :
    0 ≤ ∑ i, (if p i = c ∧ P i then δ i - c else 0) := by
  classical
  have hW : ∀ i j, τ j ≤ τ i → (P i ∧ p i ≤ c) → (P j ∧ p j ≤ c) := fun i j hji h =>
    ⟨hP i j hji h.1, (Isotonic.mono hsw hji).trans h.2⟩
  obtain ⟨sW, hsW⟩ := exists_iff_le_of_downClosed τ hW
  obtain ⟨σ, hσ⟩ := hsw c
  rcases le_or_gt sW σ with hle | hlt
  · refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [ite_eq_right]
    rintro ⟨hpc, hPi⟩
    have : p i < c := (hσ i).2 (((hsW i).1 ⟨hPi, hpc.le⟩).trans hle)
    exact lt_irrefl _ (hpc ▸ this)
  · have hmono := Isotonic.min_downClosed hmin c hW
    have hsub : ∀ i, p i < c → (P i ∧ p i ≤ c) := fun i h =>
      (hsW i).2 (((hσ i).1 h).trans hlt.le)
    have heq : ∀ i, (if p i = c ∧ P i then δ i - c else 0) =
        (if P i ∧ p i ≤ c then δ i - c else 0) - (if p i < c then δ i - c else 0) := by
      intro i
      by_cases h1 : p i < c
      · have h2 := hsub i h1
        rw [ite_eq_right fun h => (h.1 ▸ h1).false, ite_eq_left h2, ite_eq_left h1, sub_self]
      · by_cases h3 : P i ∧ p i ≤ c
        · have h4 : p i = c ∧ P i := ⟨le_antisymm h3.2 (not_lt.1 h1), h3.1⟩
          rw [ite_eq_left h4, ite_eq_left h3, ite_eq_right h1, sub_zero]
        · rw [ite_eq_right fun h => h3 ⟨h.2, h.1.le⟩, ite_eq_right h3, ite_eq_right h1, sub_zero]
    rw [Finset.sum_congr rfl fun i _ => heq i, Finset.sum_sub_distrib]
    linarith

/-- **Block sums vanish**: for every level `c`, `∑_{p i = c} (δ i − c) = 0`; the fit is the
block average of the responses on each of its level sets. -/
theorem blockSum_eq_zero (hsw : ∀ a, ∃ σ, ∀ i, p i < a ↔ τ i ≤ σ)
    (hmin : ∀ a s, ∑ i, (if p i < a then δ i - a else 0) ≤
      ∑ i, (if τ i ≤ s then δ i - a else 0)) (c : ℝ) :
    ∑ i, (if p i = c then δ i - c else 0) = 0 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := hsw c
    have hev : ∀ᶠ c' in 𝓝[>] c, ∀ i, (p i < c' ↔ p i ≤ c) := by
      rw [eventually_all]
      intro i
      by_cases hi : p i ≤ c
      · filter_upwards [self_mem_nhdsWithin] with c' (hc' : c < c')
        exact ⟨fun _ => hi, fun _ => hi.trans_lt hc'⟩
      · push Not at hi
        filter_upwards [Ioo_mem_nhdsGT hi] with c' hc'
        exact ⟨fun h => absurd h (not_lt.2 hc'.2.le), fun h => absurd h (not_le.2 hi)⟩
    set K := ∑ i, (if p i = c then (1 : ℝ) else 0) with hK
    have hbound : ∀ᶠ c' in 𝓝[>] c, ∑ i, (if p i = c then δ i - c else 0) ≤ (c' - c) * K := by
      filter_upwards [hev] with c' hc'
      have h1 := hmin c' σ
      have e1 : ∑ i, (if p i < c' then δ i - c' else 0) =
          ∑ i, (if p i ≤ c then δ i - c' else 0) :=
        Finset.sum_congr rfl fun i _ => by rw [if_congr (hc' i) rfl rfl]
      have e2 : ∑ i, (if τ i ≤ σ then δ i - c' else 0) =
          ∑ i, (if p i < c then δ i - c' else 0) :=
        Finset.sum_congr rfl fun i _ => by rw [if_congr (hσ i).symm rfl rfl]
      rw [e1, e2] at h1
      have e3 : ∀ i, (if p i = c then δ i - c else 0) =
          (if p i ≤ c then δ i - c' else 0) - (if p i < c then δ i - c' else 0) +
            (c' - c) * (if p i = c then (1 : ℝ) else 0) := by
        intro i
        by_cases ha : p i < c
        · have hb : p i ≠ c := ha.ne
          simp only [ha, ha.le, hb, ↓reduceIte]; ring
        · by_cases hb : p i = c
          · simp only [hb, le_refl, lt_irrefl, ↓reduceIte]; ring
          · have hc : ¬ p i ≤ c := fun h => hb (le_antisymm h (not_lt.1 ha))
            simp only [ha, hb, hc, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl fun i _ => e3 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      linarith
    have hlim : Tendsto (fun c' => (c' - c) * K) (𝓝[>] c) (𝓝 0) := by
      have hc : Continuous fun c' : ℝ => (c' - c) * K := by fun_prop
      have := (hc.tendsto c).mono_left (nhdsWithin_le_nhds (s := Ioi c))
      simpa using this
    exact ge_of_tendsto hlim hbound
  · have h := Isotonic.blockSum_nonneg hsw hmin c (P := fun _ => True) (fun _ _ _ _ => trivial)
    simpa using h

omit [Fintype ι] in
/-- **An Abel-summation inequality**: if every sublevel set of `q` carries a nonnegative partial
sum of `e` on `S`, then `∑_{S} e i (q i − M) ≤ 0` for every upper bound `M` of `q` on `S`. -/
private theorem sum_mul_sub_le_zero_of_sublevel (S : Finset ι) (e q : ι → ℝ)
    (h : ∀ b, 0 ≤ ∑ i ∈ S, (if q i ≤ b then e i else 0)) (M : ℝ) (hM : ∀ i ∈ S, q i ≤ M) :
    ∑ i ∈ S, e i * (q i - M) ≤ 0 := by
  classical
  induction S using Finset.strongInduction generalizing M with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image S q hne
    set m := q k with hm
    set S' := S.filter (fun i => q i < m) with hS'
    have hS'S : S' ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have : k ∈ S' := heq ▸ hk
      exact lt_irrefl _ (Finset.mem_filter.1 this).2
    have hsplit : ∑ i ∈ S, e i * (q i - M) =
        ∑ i ∈ S', e i * (q i - m) + (m - M) * ∑ i ∈ S, e i := by
      have h1 : ∑ i ∈ S, e i * (q i - m) = ∑ i ∈ S', e i * (q i - m) := by
        rw [hS', Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases hlt : q i < m
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt, le_antisymm (hkmax i hi) (not_lt.1 hlt), sub_self, mul_zero]
      rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hS'h : ∀ b, 0 ≤ ∑ i ∈ S', (if q i ≤ b then e i else 0) := by
      intro b
      rcases lt_or_ge b m with hb | hb
      · have : ∑ i ∈ S', (if q i ≤ b then e i else 0) = ∑ i ∈ S, (if q i ≤ b then e i else 0) := by
          rw [hS', Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : q i ≤ b
          · rw [ite_eq_left (h1.trans_lt hb), ite_eq_left h1]
          · rw [ite_eq_right h1]; split_ifs <;> rfl
        rw [this]; exact h b
      · rcases S'.eq_empty_or_nonempty with he' | hne'
        · simp [he']
        obtain ⟨k', hk', hk'max⟩ := Finset.exists_max_image S' q hne'
        have hk'm : q k' < m := (Finset.mem_filter.1 hk').2
        have : ∑ i ∈ S', (if q i ≤ b then e i else 0) =
            ∑ i ∈ S, (if q i ≤ q k' then e i else 0) := by
          rw [hS', Finset.sum_filter]
          refine Finset.sum_congr rfl fun i hi => ?_
          by_cases h1 : q i < m
          · have h2 : q i ≤ q k' := hk'max i (Finset.mem_filter.2 ⟨hi, h1⟩)
            rw [ite_eq_left h1, ite_eq_left (h1.le.trans hb), ite_eq_left h2]
          · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (h2.trans_lt hk'm)]
        rw [this]; exact h _
    have h1 := ih S' hS'S hS'h m fun i hi => (Finset.mem_filter.1 hi).2.le
    have h2 : 0 ≤ ∑ i ∈ S, e i := by
      have := h m
      rwa [Finset.sum_congr rfl fun i hi => ite_eq_left (hkmax i hi)] at this
    have h3 : m - M ≤ 0 := sub_nonpos.2 (hM k hk)
    rw [hsplit]
    nlinarith

/-- **The isotonic inequality**: under the switching and minimality properties, for every `q`
nondecreasing in `τ` and every weight `h ≥ 0`, `∑ᵢ h(p i)(δ i − p i)(q i − p i) ≤ 0`. This is
the first-order optimality condition of the fit `p` among all fits nondecreasing in `τ`. -/
theorem sum_le_zero (hsw : ∀ a, ∃ σ, ∀ i, p i < a ↔ τ i ≤ σ)
    (hmin : ∀ a s, ∑ i, (if p i < a then δ i - a else 0) ≤
      ∑ i, (if τ i ≤ s then δ i - a else 0))
    {q : ι → ℝ} (hq : ∀ i j, τ i ≤ τ j → q i ≤ q j) {h : ℝ → ℝ} (hh : ∀ c, 0 ≤ h c) :
    ∑ i, h (p i) * (δ i - p i) * (q i - p i) ≤ 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ.image p)
    (fun i _ => Finset.mem_image_of_mem p (Finset.mem_univ i))]
  refine Finset.sum_nonpos fun c _ => ?_
  have e1 : ∑ i ∈ Finset.univ.filter (fun i => p i = c), h (p i) * (δ i - p i) * (q i - p i) =
      h c * ∑ i ∈ Finset.univ.filter (fun i => p i = c), (δ i - c) * (q i - c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]; ring
  rw [e1]
  refine mul_nonpos_of_nonneg_of_nonpos (hh c) ?_
  set S := Finset.univ.filter (fun i => p i = c) with hS
  set M := ∑ j, |q j| with hM
  have hqM : ∀ i ∈ S, q i ≤ M := fun i _ =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |q j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hsub : ∀ b, 0 ≤ ∑ i ∈ S, (if q i ≤ b then δ i - c else 0) := by
    intro b
    have h1 := Isotonic.blockSum_nonneg hsw hmin c (P := fun i => q i ≤ b)
      (fun i j hji hi => (hq j i hji).trans hi)
    rw [hS, Finset.sum_filter]
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    by_cases ha : p i = c
    · by_cases hb : q i ≤ b
      · rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb]
      · rw [ite_eq_right fun h => hb h.2, ite_eq_left ha, ite_eq_right hb]
    · rw [ite_eq_right fun h => ha h.1, ite_eq_right ha]
  have h2 := sum_mul_sub_le_zero_of_sublevel S (fun i => δ i - c) q hsub M hqM
  have h3 : ∑ i ∈ S, (δ i - c) = 0 := by
    rw [hS, Finset.sum_filter]; exact Isotonic.blockSum_eq_zero hsw hmin c
  have e2 : ∑ i ∈ S, (δ i - c) * (q i - c) =
      ∑ i ∈ S, (δ i - c) * (q i - M) + (M - c) * ∑ i ∈ S, (δ i - c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, h3, mul_zero, add_zero]
  exact h2


/-- A real number strictly below every `τ i`. -/
private theorem not_le_neg_one_sub_sum (τ : ι → ℝ) (i : ι) : ¬ τ i ≤ -1 - ∑ j, |τ j| := by
  have h1 : |τ i| ≤ ∑ j, |τ j| :=
    Finset.single_le_sum (f := fun j => |τ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := neg_abs_le (τ i)
  intro h
  linarith

/-- A real number at least every `τ i`. -/
private theorem le_sum_abs (τ : ι → ℝ) (i : ι) : τ i ≤ ∑ j, |τ j| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |τ j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i))

/-- The fit is nonnegative when the responses are. -/
theorem nonneg
    (hmin : ∀ a s, ∑ i, (if p i < a then δ i - a else 0) ≤
      ∑ i, (if τ i ≤ s then δ i - a else 0))
    (hδ0 : ∀ i, 0 ≤ δ i) (i : ι) : 0 ≤ p i := by
  by_contra h
  push Not at h
  set a := p i / 2 with ha
  have hpa : p i < a := by linarith
  have ha0 : a < 0 := by linarith
  have h1 := hmin a (-1 - ∑ j, |τ j|)
  rw [Finset.sum_eq_zero fun j _ => ite_eq_right (not_le_neg_one_sub_sum τ j)] at h1
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (if p j < a then δ j - a else 0) := fun j _ => by
    split_ifs
    · linarith [hδ0 j]
    · exact le_rfl
  have h2 := Finset.single_le_sum hnn (Finset.mem_univ i)
  rw [ite_eq_left hpa] at h2
  linarith [hδ0 i]

/-- The fit is at most `1` when the responses are. -/
theorem le_one
    (hmin : ∀ a s, ∑ i, (if p i < a then δ i - a else 0) ≤
      ∑ i, (if τ i ≤ s then δ i - a else 0))
    (hδ1 : ∀ i, δ i ≤ 1) (i : ι) : p i ≤ 1 := by
  classical
  by_contra h
  push Not at h
  set a := (1 + p i) / 2 with ha
  have hpa : ¬ p i < a := by linarith
  have ha1 : 1 < a := by linarith
  have h1 := hmin a (∑ j, |τ j|)
  rw [Finset.sum_congr rfl fun j _ => ite_eq_left (le_sum_abs τ j)] at h1
  have e : ∀ j, δ j - a = (if p j < a then δ j - a else 0) + (if p j < a then 0 else δ j - a) :=
    fun j => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib] at h1
  have h2 : 0 ≤ ∑ j, (if p j < a then 0 else δ j - a) := by linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right hpa] at h2
  have h3 : ∑ j ∈ Finset.univ.erase i, (if p j < a then 0 else δ j - a) ≤ 0 :=
    Finset.sum_nonpos fun j _ => by
      split_ifs
      · exact le_rfl
      · linarith [hδ1 j]
  linarith [hδ1 i]

/-- The Bernoulli likelihood ratio minus one, for a binary response `d` and `x ∈ (0, 1)`. -/
private theorem bernoulli_ratio_sub_one {d x q : ℝ} (hd : d = 0 ∨ d = 1) (hx0 : 0 < x)
    (hx1 : x < 1) :
    (d * q + (1 - d) * (1 - q)) / (d * x + (1 - d) * (1 - x)) - 1 =
      (x * (1 - x))⁻¹ * (d - x) * (q - x) := by
  have h1 : (1 - x) ≠ 0 := by linarith
  have h2 : x ≠ 0 := hx0.ne'
  rcases hd with rfl | rfl
  · simp only [zero_mul, sub_zero, one_mul, zero_add]
    rw [div_sub_one h1, mul_inv, div_eq_mul_inv]
    field_simp
    ring
  · simp only [one_mul, sub_self, zero_mul, add_zero]
    rw [div_sub_one h2, mul_inv, div_eq_mul_inv]
    field_simp

/-- **The isotonic fit maximizes the Bernoulli likelihood**: for binary responses
`δ i ∈ {0, 1}`, under the switching and minimality properties, every `q` nondecreasing in `τ`
with values in `[0, 1]` satisfies
`∏ᵢ (δ i q i + (1 − δ i)(1 − q i)) ≤ ∏ᵢ (δ i p i + (1 − δ i)(1 − p i))`. -/
theorem prod_le (hsw : ∀ a, ∃ σ, ∀ i, p i < a ↔ τ i ≤ σ)
    (hmin : ∀ a s, ∑ i, (if p i < a then δ i - a else 0) ≤
      ∑ i, (if τ i ≤ s then δ i - a else 0))
    (hδ : ∀ i, δ i = 0 ∨ δ i = 1) {q : ι → ℝ} (hq : ∀ i j, τ i ≤ τ j → q i ≤ q j)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    ∏ i, (δ i * q i + (1 - δ i) * (1 - q i)) ≤ ∏ i, (δ i * p i + (1 - δ i) * (1 - p i)) := by
  classical
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => by rcases hδ i with h | h <;> simp [h]
  have hδ1 : ∀ i, δ i ≤ 1 := fun i => by rcases hδ i with h | h <;> simp [h]
  have hp0 := Isotonic.nonneg hmin hδ0
  have hp1 := Isotonic.le_one hmin hδ1
  set L : ι → ℝ → ℝ := fun i x => δ i * x + (1 - δ i) * (1 - x) with hL
  have hLq0 : ∀ i, 0 ≤ L i (q i) := fun i => by
    rcases hδ i with h | h <;> simp only [hL, h] <;> linarith [hq0 i, hq1 i]
  have hLq1 : ∀ i, L i (q i) ≤ 1 := fun i => by
    rcases hδ i with h | h <;> simp only [hL, h] <;> linarith [hq0 i, hq1 i]
  set I0 := Finset.univ.filter (fun i => 0 < p i ∧ p i < 1) with hI0
  -- off `I0` the fit is `0` or `1`, and then it fits the response exactly
  have hLp_out : ∀ i, ¬ (0 < p i ∧ p i < 1) → L i (p i) = 1 := by
    intro i hi
    have hb := Isotonic.blockSum_eq_zero hsw hmin (p i)
    rcases (hp0 i).eq_or_lt with h0 | h0
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
        split_ifs with hj
        · rw [← h0]; simp only [sub_zero]; exact hδ0 j
        · exact le_rfl).1 hb i (Finset.mem_univ i)
      rw [ite_eq_left rfl, ← h0, sub_zero] at hzero
      simp only [hL, hzero, ← h0]; norm_num
    · have h1 : p i = 1 := le_antisymm (hp1 i) (not_lt.1 fun h => hi ⟨h0, h⟩)
      have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => by
        split_ifs with hj
        · rw [h1]; linarith [hδ1 j]
        · exact le_rfl).1 hb i (Finset.mem_univ i)
      rw [ite_eq_left rfl, h1, sub_eq_zero] at hzero
      simp only [hL, hzero, h1]; norm_num
  have hLp_in : ∀ i ∈ I0, 0 < L i (p i) := by
    intro i hi
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.1 hi).2
    rcases hδ i with h | h <;> simp only [hL, h] <;> linarith
  -- the first-order condition
  set w : ℝ → ℝ := fun c => if 0 < c ∧ c < 1 then (c * (1 - c))⁻¹ else 0 with hw
  have hw0 : ∀ c, 0 ≤ w c := fun c => by
    simp only [hw]
    split_ifs with h
    · exact inv_nonneg.2 (mul_nonneg h.1.le (by linarith [h.2]))
    · exact le_rfl
  have hfoc := Isotonic.sum_le_zero hsw hmin hq hw0
  have hratio : ∑ i ∈ I0, (L i (q i) / L i (p i) - 1) =
      ∑ i, w (p i) * (δ i - p i) * (q i - p i) := by
    rw [hI0, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < p i ∧ p i < 1
    · rw [ite_eq_left hi]
      simp only [hw, ite_eq_left hi, hL]
      exact bernoulli_ratio_sub_one (hδ i) hi.1 hi.2
    · rw [ite_eq_right hi]
      simp only [hw, ite_eq_right hi, zero_mul]
  have hprodI0 : ∏ i ∈ I0, L i (q i) ≤ ∏ i ∈ I0, L i (p i) := by
    have hr0 : ∀ i ∈ I0, 0 ≤ L i (q i) / L i (p i) := fun i hi =>
      div_nonneg (hLq0 i) (hLp_in i hi).le
    have h1 : ∏ i ∈ I0, L i (q i) / L i (p i) ≤ 1 := by
      calc ∏ i ∈ I0, L i (q i) / L i (p i)
          ≤ ∏ i ∈ I0, Real.exp (L i (q i) / L i (p i) - 1) :=
            Finset.prod_le_prod₀ hr0 fun i _ => by
              linarith [Real.add_one_le_exp (L i (q i) / L i (p i) - 1)]
        _ = Real.exp (∑ i ∈ I0, (L i (q i) / L i (p i) - 1)) := (Real.exp_sum _ _).symm
        _ ≤ 1 := by rw [Real.exp_le_one_iff, hratio]; exact hfoc
    have he : ∏ i ∈ I0, L i (q i) = (∏ i ∈ I0, L i (q i) / L i (p i)) * ∏ i ∈ I0, L i (p i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi => by rw [div_mul_cancel₀ _ (hLp_in i hi).ne']
    have hP : 0 ≤ ∏ i ∈ I0, L i (p i) := Finset.prod_nonneg fun i hi => (hLp_in i hi).le
    rw [he]
    nlinarith
  have hout_p : ∏ i ∈ Finset.univ.filter (fun i => ¬ (0 < p i ∧ p i < 1)), L i (p i) = 1 :=
    Finset.prod_eq_one fun i hi => hLp_out i (Finset.mem_filter.1 hi).2
  have hout_q : ∏ i ∈ Finset.univ.filter (fun i => ¬ (0 < p i ∧ p i < 1)), L i (q i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => hLq0 i) fun i _ => hLq1 i
  have hI0q : 0 ≤ ∏ i ∈ I0, L i (q i) := Finset.prod_nonneg fun i _ => hLq0 i
  show ∏ i, L i (q i) ≤ ∏ i, L i (p i)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => 0 < p i ∧ p i < 1),
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => 0 < p i ∧ p i < 1)
      (f := fun i => L i (p i)), hout_p, mul_one, ← hI0]
  calc (∏ i ∈ I0, L i (q i)) *
        ∏ i ∈ Finset.univ.filter (fun i => ¬ (0 < p i ∧ p i < 1)), L i (q i)
      ≤ (∏ i ∈ I0, L i (q i)) * 1 := mul_le_mul_of_nonneg_left hout_q hI0q
    _ ≤ ∏ i ∈ I0, L i (p i) := by rw [mul_one]; exact hprodI0

end Isotonic

end Isotonic

namespace CurrentStatus

open MonotoneDensity

section MLE

variable {𝒳 : Type*} {n : ℕ} {A : Set 𝒳} {T : 𝒳 → ℝ} (y : Fin n → 𝒳)

/-- The partial sums of `1_A − a` over the half-line `{T ≤ s}` are `n(Vₙ(s) − aGₙ(s))`. -/
private theorem sum_ite_eq (a s : ℝ) :
    ∑ i, (if T (y i) ≤ s then A.indicator 1 (y i) - a else 0) =
      n * (empEventCdf A T y s - a * empTimeCdf T y s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * (empEventCdf A T y s - a * empTimeCdf T y s) =
      n * empEventCdf A T y s - a * (n * empTimeCdf T y s) by ring]
  simp only [empEventCdf, empTimeCdf]
  rw [mul_inv_cancel_left₀ hn', mul_inv_cancel_left₀ hn', Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : T (y i) ≤ s
  · simp [halfLine, h]
  · simp [halfLine, h]

/-- At an observation time, `Gₙ(Tᵢ) > 0`. -/
private theorem empTimeCdf_obs_pos (i : Fin n) : 0 < empTimeCdf T y (T (y i)) := by
  rw [← empTimeCdf_statusBase (T := T) y]
  exact empTimeCdf_lt y (statusBase_lt y i).le (statusBase_lt y i) le_rfl

/-- **The switching relation at the observation times**: `F̂ₙ(Tᵢ) < a ⟺ Tᵢ ≤ ŝₙ(a)`. -/
theorem gcmEstimator_obs_lt_iff (a : ℝ) (i : Fin n) :
    gcmEstimator A T y (T (y i)) < a ↔ T (y i) ≤ firstStatusArgmin A T y a := by
  rw [gcmEstimator_lt_iff y a (empTimeCdf_obs_pos y i)]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact absurd h (not_le.2 (empTimeCdf_lt y hc.le hc le_rfl))
  · exact fun h => empTimeCdf_mono y h

/-- The minimality property of the fitted values at the observation times. -/
private theorem gcmEstimator_obs_min (a s : ℝ) :
    ∑ i, (if gcmEstimator A T y (T (y i)) < a then A.indicator 1 (y i) - a else 0) ≤
      ∑ i, (if T (y i) ≤ s then A.indicator 1 (y i) - a else 0) := by
  rw [Finset.sum_congr rfl fun i _ => if_congr (gcmEstimator_obs_lt_iff y a i) rfl rfl,
    sum_ite_eq, sum_ite_eq]
  exact mul_le_mul_of_nonneg_left (firstStatusArgmin_le y a s) (Nat.cast_nonneg n)

open Classical in
/-- **The current status estimator is the maximum likelihood estimator** (van der Vaart and
Wellner (2023), Example 3.2.15, pp. 405–406). For every sample `z₁, …, zₙ` with observation times
`Tᵢ = T(zᵢ)` and indicators `Δᵢ = 1_A(zᵢ)`, the values `F̂ₙ(Tᵢ)` of the slope of the greatest
convex minorant of the cumulative-sum diagram lie in `[0, 1]` and are nondecreasing in `Tᵢ`, and
every `F` whose values at the observation times are in `[0, 1]` and nondecreasing in `Tᵢ` has
current status likelihood
`∏ᵢ F(Tᵢ)^{Δᵢ}(1 − F(Tᵢ))^{1−Δᵢ} ≤ ∏ᵢ F̂ₙ(Tᵢ)^{Δᵢ}(1 − F̂ₙ(Tᵢ))^{1−Δᵢ}`. -/
theorem gcmEstimator_isMLE :
    (∀ i, 0 ≤ gcmEstimator A T y (T (y i)) ∧ gcmEstimator A T y (T (y i)) ≤ 1) ∧
    (∀ i j, T (y i) ≤ T (y j) → gcmEstimator A T y (T (y i)) ≤ gcmEstimator A T y (T (y j))) ∧
    ∀ F : ℝ → ℝ, (∀ i j, T (y i) ≤ T (y j) → F (T (y i)) ≤ F (T (y j))) →
      (∀ i, 0 ≤ F (T (y i)) ∧ F (T (y i)) ≤ 1) →
      ∏ i, (if y i ∈ A then F (T (y i)) else 1 - F (T (y i))) ≤
        ∏ i, (if y i ∈ A then gcmEstimator A T y (T (y i))
          else 1 - gcmEstimator A T y (T (y i))) := by
  classical
  have hsw : ∀ a, ∃ σ, ∀ i, gcmEstimator A T y (T (y i)) < a ↔ T (y i) ≤ σ :=
    fun a => ⟨_, gcmEstimator_obs_lt_iff y a⟩
  have hmin := gcmEstimator_obs_min (A := A) (T := T) y
  have hδ : ∀ i, A.indicator (1 : 𝒳 → ℝ) (y i) = 0 ∨ A.indicator (1 : 𝒳 → ℝ) (y i) = 1 := by
    intro i
    by_cases h : y i ∈ A
    · right; simp [h]
    · left; simp [h]
  have hδ0 : ∀ i, 0 ≤ A.indicator (1 : 𝒳 → ℝ) (y i) := fun i => by
    rcases hδ i with h | h <;> simp [h]
  have hδ1 : ∀ i, A.indicator (1 : 𝒳 → ℝ) (y i) ≤ 1 := fun i => by
    rcases hδ i with h | h <;> simp [h]
  have hlik : ∀ x : Fin n → ℝ, ∏ i, (if y i ∈ A then x i else 1 - x i) =
      ∏ i, (A.indicator (1 : 𝒳 → ℝ) (y i) * x i +
        (1 - A.indicator (1 : 𝒳 → ℝ) (y i)) * (1 - x i)) := by
    intro x
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : y i ∈ A
    · simp [h]
    · simp [h]
  refine ⟨fun i => ⟨Isotonic.nonneg hmin hδ0 i, Isotonic.le_one hmin hδ1 i⟩,
    fun i j hij => Isotonic.mono hsw hij, fun F hF hF01 => ?_⟩
  rw [hlik (fun i => F (T (y i))), hlik (fun i => gcmEstimator A T y (T (y i)))]
  exact Isotonic.prod_le hsw hmin hδ hF (fun i => (hF01 i).1) fun i => (hF01 i).2

/-- Some observation time is `≤ t` when `Gₙ(t) > 0`, and then `F̂ₙ(t) = F̂ₙ(Tᵢ)` for the largest
such observation time `Tᵢ`. -/
private theorem exists_obs_gcmEstimator_eq {t : ℝ} (ht : 0 < empTimeCdf T y t) :
    ∃ i, T (y i) ≤ t ∧ gcmEstimator A T y t = gcmEstimator A T y (T (y i)) := by
  classical
  have hex : ∃ i, T (y i) ≤ t := by
    by_contra h
    push Not at h
    have : empTimeCdf T y t = 0 := by
      simp only [empTimeCdf]
      rw [Finset.sum_eq_zero fun i _ => by simp [halfLine, not_le.2 (h i)], mul_zero]
    linarith
  obtain ⟨i₁, hi₁⟩ := hex
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => T (y i) ≤ t)
    (fun i => T (y i)) ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁⟩⟩
  have hi₀t : T (y i₀) ≤ t := (Finset.mem_filter.1 hi₀).2
  refine ⟨i₀, hi₀t, ?_⟩
  have he : ∀ i, halfLine t (T (y i)) = halfLine (T (y i₀)) (T (y i)) := fun i => by
    by_cases h : T (y i) ≤ t
    · have h' := hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp [halfLine, h, h']
    · have h2 : ¬ T (y i) ≤ T (y i₀) := fun h' => h (h'.trans hi₀t)
      simp [halfLine, h, h2]
  have hG : empTimeCdf T y t = empTimeCdf T y (T (y i₀)) := by
    simp only [empTimeCdf, he]
  simp only [gcmEstimator, hG]

open Classical in
/-- **The current status estimator as a nondecreasing `[0, 1]`-valued function**:
`F̃ₙ(t) = F̂ₙ(t)` when `Gₙ(t) > 0` and `F̃ₙ(t) = 0` to the left of all observation times. `F̃ₙ`
is nondecreasing with values in `[0, 1]`, agrees with `F̂ₙ` at the observation times, and
maximizes the current status likelihood over all nondecreasing `F` with values in `[0, 1]`
(distribution functions included).
`F̃ₙ` is constant between observation times; it need not be a distribution function (it may
vanish identically). -/
theorem gcmEstimator_isMLE_cdf :
    Monotone (fun t => if 0 < empTimeCdf T y t then gcmEstimator A T y t else 0) ∧
    (∀ t, 0 ≤ (if 0 < empTimeCdf T y t then gcmEstimator A T y t else 0) ∧
      (if 0 < empTimeCdf T y t then gcmEstimator A T y t else 0) ≤ 1) ∧
    (∀ i, (if 0 < empTimeCdf T y (T (y i)) then gcmEstimator A T y (T (y i)) else 0) =
      gcmEstimator A T y (T (y i))) ∧
    ∀ F : ℝ → ℝ, Monotone F → (∀ t, 0 ≤ F t ∧ F t ≤ 1) →
      ∏ i, (if y i ∈ A then F (T (y i)) else 1 - F (T (y i))) ≤
        ∏ i, (if y i ∈ A then gcmEstimator A T y (T (y i))
          else 1 - gcmEstimator A T y (T (y i))) := by
  obtain ⟨hb, -, hlik⟩ := gcmEstimator_isMLE (A := A) (T := T) y
  have hbt : ∀ t, 0 < empTimeCdf T y t →
      0 ≤ gcmEstimator A T y t ∧ gcmEstimator A T y t ≤ 1 := fun t ht => by
    obtain ⟨i, -, he⟩ := exists_obs_gcmEstimator_eq (A := A) y ht
    rw [he]; exact hb i
  refine ⟨fun t t' htt' => ?_, fun t => ?_, fun i => ?_, fun F hF hF01 =>
    hlik F (fun i j hij => hF hij) fun i => hF01 _⟩
  · by_cases ht : 0 < empTimeCdf T y t
    · have ht' : 0 < empTimeCdf T y t' := ht.trans_le (empTimeCdf_mono y htt')
      simp only [ht, ht', ↓reduceIte]
      by_contra hlt
      push Not at hlt
      obtain ⟨a, ha1, ha2⟩ := exists_between hlt
      have h1 := (gcmEstimator_lt_iff (A := A) y a ht').1 ha1
      have h2 := (gcmEstimator_lt_iff (A := A) y a ht).2 ((empTimeCdf_mono y htt').trans h1)
      linarith
    · simp only [ht, ↓reduceIte]
      split_ifs with ht'
      · exact (hbt t' ht').1
      · exact le_rfl
  · split_ifs with ht
    · exact hbt t ht
    · exact ⟨le_rfl, zero_le_one⟩
  · simp [empTimeCdf_obs_pos y i]

end MLE

end CurrentStatus

end EmpiricalProcess
