/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethod

/-!
# Hadamard differentiability: compact uniformity and comparison with Fréchet (§3.10.1)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10.1,
pp. 518–519: display (3.10.1) and Example 3.10.2. `D`, `E` are real normed spaces; maps on
subsets and derivatives follow the encodings of `DirectionalDelta/Basic.lean` (`HadamardDiff`,
`HadamardDirDiff`).

## Main declarations

* **Display (3.10.1)** (p. 518), "an equivalent definition": `HadamardDiff.uniformOn_isCompact`
  and `HadamardDirDiff.uniformOn_isCompact` (uniform convergence of the difference quotients over
  every compact `K ⊆ D₀`, for the tangential definitions), and the equivalences
  `hadamardDiff_univ_iff_uniformOn_isCompact`, `hadamardDirDiff_univ_iff_uniformOn_isCompact`
  for `D₀ = D`.
* `not_hadamardDiff_of_uniformOn_isCompact_axis`: tangentially to a set `D₀ ≠ D` the compact
  form over `K ⊆ D₀` is strictly weaker than the sequential definition (whose sequences `h_n`
  need not lie in `D₀`), so the equivalence of (3.10.1) is a statement about `D₀ = D`.
* **Example 3.10.2** (p. 519), "Fréchet and Hadamard differentiability are equivalent iff `D` is
  finite-dimensional": `exists_hadamardDiff_not_differentiableAt` (on every infinite-dimensional
  `D` a map `D → ℝ` that is Hadamard differentiable at `0` but not Fréchet differentiable there)
  and `forall_hadamardDiff_hasFDerivAt_iff_finiteDimensional` (the equivalence). The direction
  Fréchet ⇒ Hadamard and the finite-dimensional equivalence are `HasFDerivWithinAt.hadamardDiff`
  and `hadamardDiff_univ_iff_hasFDerivAt` (`Statistics/DeltaMethod.lean`).

## Deviations

* In (3.10.1) the book lets `t → 0` (two-sided); for the directional notion the same statement
  with `t ↓ 0` is proved. The compact form is stated with an explicit `ε`–`δ` because the set of
  admissible `h` depends on `t`.
* The counterexample behind Example 3.10.2 is the library's own (the book gives no proof): bumps
  of height `s_n / 4` centered at `s_n g_n`, `s_n = 1/(n + 1)`, for a bounded sequence `g_n` with
  pairwise distances at least `1` (Riesz's lemma), so that every compact set of directions meets
  only finitely many bumps. The book states the equivalence for maps between normed spaces; here
  the target is `ℝ` (any nontrivial `E` is reached by multiplying with a fixed nonzero vector),
  and the point is `0` (any `θ` by translation).
-/

namespace EmpiricalProcess

open Filter Topology Set Metric

section Compact

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {φ : D → E} {Dφ : Set D} {θ : D} {D₀ : Set D} {φ' : D → E}

/-- **Display (3.10.1)** (van der Vaart and Wellner (2023), p. 518), directional form: if `φ` is
Hadamard directionally differentiable at `θ` tangentially to `D₀`, then for every compact
`K ⊆ D₀`, `sup_{h ∈ K, θ + t h ∈ D_φ} ‖(φ(θ + t h) − φ(θ))/t − φ'(h)‖ → 0` as `t ↓ 0`. -/
theorem HadamardDirDiff.uniformOn_isCompact (hφ : HadamardDirDiff φ Dφ θ D₀ φ') {K : Set D}
    (hK : IsCompact K) (hKD : K ⊆ D₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ∀ h ∈ K, θ + t • h ∈ Dφ →
      ‖t⁻¹ • (φ (θ + t • h) - φ θ) - φ' h‖ < ε := by
  by_contra hne
  push Not at hne
  have hδ : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose t ht0 htδ h hK' hdom hbig using fun n : ℕ => hne _ (hδ n)
  obtain ⟨a, haK, ψ, hψ, hlim⟩ := hK.tendsto_subseq hK'
  have ht : Tendsto (t ∘ ψ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun n => (ht0 _).le) (fun n => (htδ (ψ n)).le) ?_
    exact h1.comp hψ.tendsto_atTop
  have hq := hφ.tendsto (t ∘ ψ) (h ∘ ψ) a (hKD haK) (fun n => ht0 _) ht hlim
    (fun n => hdom _)
  have hc : Tendsto (fun n => φ' (h (ψ n))) atTop (𝓝 (φ' a)) := by
    have hw : Tendsto (h ∘ ψ) atTop (𝓝[D₀] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKD (hK' _)⟩
    exact ((hφ.continuousOn a (hKD haK)).tendsto).comp hw
  have hd := (hq.sub hc).norm
  rw [sub_self, norm_zero] at hd
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hd) ε hε
  have := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  exact (hbig (ψ N)).not_gt this

/-- **Display (3.10.1)** (van der Vaart and Wellner (2023), p. 518), two-sided form: if `φ` is
Hadamard differentiable at `θ` tangentially to `D₀`, then for every compact `K ⊆ D₀`,
`sup_{h ∈ K, θ + t h ∈ D_φ} ‖(φ(θ + t h) − φ(θ))/t − φ'(h)‖ → 0` as `t → 0`, `t ≠ 0`. -/
theorem HadamardDiff.uniformOn_isCompact (hφ : HadamardDiff φ Dφ θ D₀ φ') {K : Set D}
    (hK : IsCompact K) (hKD : K ⊆ D₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ h ∈ K, θ + t • h ∈ Dφ →
      ‖t⁻¹ • (φ (θ + t • h) - φ θ) - φ' h‖ < ε := by
  by_contra hne
  push Not at hne
  have hδ : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose t ht0 htδ h hK' hdom hbig using fun n : ℕ => hne _ (hδ n)
  obtain ⟨a, haK, ψ, hψ, hlim⟩ := hK.tendsto_subseq hK'
  have ht : Tendsto (t ∘ ψ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero_norm (fun n => (htδ (ψ n)).le) ?_
    exact h1.comp hψ.tendsto_atTop
  have hq := hφ.tendsto (t ∘ ψ) (h ∘ ψ) a (hKD haK) (fun n => ht0 _) ht hlim
    (fun n => hdom _)
  have hc : Tendsto (fun n => φ' (h (ψ n))) atTop (𝓝 (φ' a)) := by
    have hw : Tendsto (h ∘ ψ) atTop (𝓝[D₀] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKD (hK' _)⟩
    exact ((hφ.continuousOn a (hKD haK)).tendsto).comp hw
  have hd := (hq.sub hc).norm
  rw [sub_self, norm_zero] at hd
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hd) ε hε
  have := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  exact (hbig (ψ N)).not_gt this

/-- The converse step of display (3.10.1): uniform convergence of the difference quotients over
the compact set `{h_n} ∪ {h}` and continuity of `φ'` at `h` give the sequential limit. -/
theorem tendsto_diffQuot_of_uniformOn_isCompact {t : ℕ → ℝ} {h : ℕ → D} {h₀ : D}
    (hc : ContinuousAt φ' h₀) (ht0 : Tendsto t atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hu : ∀ ε > 0, ∃ δ > 0, ∀ n, |t n| < δ →
      ‖(t n)⁻¹ • (φ (θ + t n • h n) - φ θ) - φ' (h n)‖ < ε) :
    Tendsto (fun n => (t n)⁻¹ • (φ (θ + t n • h n) - φ θ)) atTop (𝓝 (φ' h₀)) := by
  have h1 : Tendsto (fun n => (t n)⁻¹ • (φ (θ + t n • h n) - φ θ) - φ' (h n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hu ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht0) δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero] at this
    rw [dist_zero_right]
    exact hδ' n this
  have h2 : Tendsto (fun n => φ' (h n)) atTop (𝓝 (φ' h₀)) := hc.tendsto.comp hh
  simpa using h1.add h2

/-- **Display (3.10.1)** (van der Vaart and Wellner (2023), p. 518) as an equivalent definition,
two-sided form with `D₀ = D`: `φ` is Hadamard differentiable at `θ` (tangentially to `D`) with
derivative `φ'` iff `φ'` is continuous and linear and, for every compact `K ⊆ D`,
`sup_{h ∈ K, θ + t h ∈ D_φ} ‖(φ(θ + t h) − φ(θ))/t − φ'(h)‖ → 0` as `t → 0`. -/
theorem hadamardDiff_univ_iff_uniformOn_isCompact :
    HadamardDiff φ Dφ θ univ φ' ↔ (Continuous φ' ∧ IsLinearOn φ' univ) ∧
      ∀ K : Set D, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ h ∈ K,
        θ + t • h ∈ Dφ → ‖t⁻¹ • (φ (θ + t • h) - φ θ) - φ' h‖ < ε := by
  constructor
  · intro hφ
    exact ⟨⟨continuousOn_univ.1 hφ.continuousOn, hφ.isLinearOn⟩,
      fun K hK ε hε => hφ.uniformOn_isCompact hK (subset_univ K) hε⟩
  · rintro ⟨⟨hc, hlin⟩, hu⟩
    refine ⟨hc.continuousOn, hlin, fun t h h₀ _ ht ht0 hh hdom => ?_⟩
    refine tendsto_diffQuot_of_uniformOn_isCompact hc.continuousAt ht0 hh ?_
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hu _ hh.isCompact_insert_range ε hε
    exact ⟨δ, hδ, fun n hn => hδ' (t n) (ht n) hn (h n) (Or.inr ⟨n, rfl⟩) (hdom n)⟩

/-- **Display (3.10.1)** (van der Vaart and Wellner (2023), p. 518), directional form with
`D₀ = D`: `φ` is Hadamard directionally differentiable at `θ` (tangentially to `D`) with
derivative `φ'` iff `φ'` is continuous and, for every compact `K ⊆ D`,
`sup_{h ∈ K, θ + t h ∈ D_φ} ‖(φ(θ + t h) − φ(θ))/t − φ'(h)‖ → 0` as `t ↓ 0`. -/
theorem hadamardDirDiff_univ_iff_uniformOn_isCompact :
    HadamardDirDiff φ Dφ θ univ φ' ↔ Continuous φ' ∧
      ∀ K : Set D, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ∀ h ∈ K,
        θ + t • h ∈ Dφ → ‖t⁻¹ • (φ (θ + t • h) - φ θ) - φ' h‖ < ε := by
  constructor
  · intro hφ
    exact ⟨continuousOn_univ.1 hφ.continuousOn,
      fun K hK ε hε => hφ.uniformOn_isCompact hK (subset_univ K) hε⟩
  · rintro ⟨hc, hu⟩
    refine ⟨hc.continuousOn, fun t h h₀ _ ht ht0 hh hdom => ?_⟩
    refine tendsto_diffQuot_of_uniformOn_isCompact hc.continuousAt ht0 hh ?_
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hu _ hh.isCompact_insert_range ε hε
    refine ⟨δ, hδ, fun n hn => ?_⟩
    exact hδ' (t n) (ht n) (lt_of_le_of_lt (le_abs_self _) hn) (h n) (Or.inr ⟨n, rfl⟩)
      (hdom n)

end Compact

section Tangential

/-- The indicator of the complement of the first axis in `ℝ × ℝ`. -/
noncomputable def offAxisIndicator (p : ℝ × ℝ) : ℝ := if p.2 = 0 then 0 else 1

/-- **Display (3.10.1) tangentially to a set is weaker than the sequential definition**
(van der Vaart and Wellner (2023), pp. 518–519). For `φ = 1{p₂ ≠ 0}` on `ℝ²`, `θ = 0` and
`D₀ = ℝ × {0}`, the difference quotients vanish identically on `D₀`, so the compact form holds
over every compact `K ⊆ D₀` with derivative `0`; but `φ` is not Hadamard differentiable (not even
directionally) at `0` tangentially to `D₀` with any derivative, since the sequence
`h_n = (0, 1/(n+1)) → 0 ∈ D₀` gives difference quotients `n + 1`. The book defines the tangential
notion by sequences, as in `HadamardDiff`; (3.10.1) is equivalent to it for `D₀ = D`
(`hadamardDiff_univ_iff_uniformOn_isCompact`). -/
theorem not_hadamardDiff_of_uniformOn_isCompact_axis :
    (∀ K : Set (ℝ × ℝ), K ⊆ {p | p.2 = 0} → ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
      ∀ h ∈ K, ‖t⁻¹ • (offAxisIndicator ((0 : ℝ × ℝ) + t • h) - offAxisIndicator 0) -
        (0 : ℝ)‖ < ε) ∧
      ∀ φ' : ℝ × ℝ → ℝ,
        ¬ HadamardDirDiff offAxisIndicator univ 0 {p | p.2 = 0} φ' := by
  constructor
  · intro K hK ε hε
    refine ⟨1, one_pos, fun t _ _ h hh => ?_⟩
    have h2 : h.2 = 0 := hK hh
    simp [offAxisIndicator, h2, hε]
  · intro φ' hφ
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.2 = 0} := rfl
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hh : Tendsto (fun n : ℕ => ((0 : ℝ), 1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds ht
    have hq := hφ.tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
      (fun n : ℕ => ((0 : ℝ), 1 / ((n : ℝ) + 1))) ((0 : ℝ), (0 : ℝ)) h0 (fun n => by positivity)
      ht hh
      (fun n => mem_univ _)
    have he : (fun n : ℕ => (1 / ((n : ℝ) + 1))⁻¹ • (offAxisIndicator ((0 : ℝ × ℝ) +
        (1 / ((n : ℝ) + 1)) • ((0 : ℝ), 1 / ((n : ℝ) + 1))) - offAxisIndicator 0)) =
        fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [offAxisIndicator, hn]
    rw [he] at hq
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) _ hq

end Tangential

section FrechetHadamard

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The `n`-th bump: `y ↦ max(0, s_n/4 − ‖y − s_n g_n‖)` with `s_n = 1/(n + 1)`. -/
noncomputable def hadamardBump (g : ℕ → D) (n : ℕ) (y : D) : ℝ :=
  max 0 (((n : ℝ) + 1)⁻¹ / 4 - ‖y - ((n : ℝ) + 1)⁻¹ • g n‖)

/-- The supremum of the bumps `hadamardBump g n`. For a bounded `g` with `‖g n‖ ≥ 1/2` and
pairwise distances at least `1`, it is Hadamard but not Fréchet differentiable at `0`
(`hadamardDiff_hadamardBumpSup`, `not_differentiableAt_hadamardBumpSup`). -/
noncomputable def hadamardBumpSup (g : ℕ → D) (y : D) : ℝ := ⨆ n, hadamardBump g n y

theorem hadamardBump_nonneg (g : ℕ → D) (n : ℕ) (y : D) : 0 ≤ hadamardBump g n y :=
  le_max_left _ _

theorem hadamardBump_le (g : ℕ → D) (n : ℕ) (y : D) :
    hadamardBump g n y ≤ ((n : ℝ) + 1)⁻¹ / 4 := by
  unfold hadamardBump
  refine max_le (by positivity) ?_
  linarith [norm_nonneg (y - ((n : ℝ) + 1)⁻¹ • g n)]

/-- A bump around `s_n g_n` with `‖g_n‖ ≥ 1/2` is dominated by the norm. -/
theorem hadamardBump_le_norm {g : ℕ → D} (hg : ∀ n, 1 / 2 ≤ ‖g n‖) (n : ℕ) (y : D) :
    hadamardBump g n y ≤ ‖y‖ := by
  unfold hadamardBump
  refine max_le (norm_nonneg _) ?_
  set s : ℝ := ((n : ℝ) + 1)⁻¹
  have hs : 0 < s := by positivity
  have h1 : ‖s • g n‖ ≤ ‖y‖ + ‖y - s • g n‖ := by
    have := norm_sub_le y (y - s • g n)
    simpa using this
  rw [norm_smul, Real.norm_of_nonneg hs.le] at h1
  nlinarith [hg n]

/-- A bump is positive only at points of norm at least `s_n/4`. -/
theorem le_norm_of_hadamardBump_pos {g : ℕ → D} (hg : ∀ n, 1 / 2 ≤ ‖g n‖) {n : ℕ} {y : D}
    (hpos : 0 < hadamardBump g n y) : ((n : ℝ) + 1)⁻¹ / 4 ≤ ‖y‖ := by
  unfold hadamardBump at hpos
  set s : ℝ := ((n : ℝ) + 1)⁻¹
  have hs : 0 < s := by positivity
  have hlt : ‖y - s • g n‖ < s / 4 := by
    rcases lt_max_iff.1 hpos with h | h
    · exact absurd h (lt_irrefl 0)
    · linarith
  have h1 : ‖s • g n‖ ≤ ‖y‖ + ‖y - s • g n‖ := by
    have := norm_sub_le y (y - s • g n)
    simpa using this
  rw [norm_smul, Real.norm_of_nonneg hs.le] at h1
  nlinarith [hg n]

theorem bddAbove_hadamardBump (g : ℕ → D) (y : D) :
    BddAbove (range fun n => hadamardBump g n y) :=
  ⟨1 / 4, by
    rintro _ ⟨n, rfl⟩
    refine (hadamardBump_le g n y).trans ?_
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith⟩

theorem hadamardBumpSup_nonneg (g : ℕ → D) (y : D) : 0 ≤ hadamardBumpSup g y :=
  (hadamardBump_nonneg g 0 y).trans (le_ciSup (bddAbove_hadamardBump g y) 0)

theorem hadamardBumpSup_le_norm {g : ℕ → D} (hg : ∀ n, 1 / 2 ≤ ‖g n‖) (y : D) :
    hadamardBumpSup g y ≤ ‖y‖ :=
  ciSup_le fun n => hadamardBump_le_norm hg n y

theorem hadamardBumpSup_zero {g : ℕ → D} (hg : ∀ n, 1 / 2 ≤ ‖g n‖) :
    hadamardBumpSup g 0 = 0 :=
  le_antisymm (by simpa using hadamardBumpSup_le_norm hg 0) (hadamardBumpSup_nonneg g 0)

theorem le_hadamardBumpSup (g : ℕ → D) (n : ℕ) :
    ((n : ℝ) + 1)⁻¹ / 4 ≤ hadamardBumpSup g (((n : ℝ) + 1)⁻¹ • g n) := by
  refine le_trans ?_ (le_ciSup (bddAbove_hadamardBump g _) n)
  unfold hadamardBump
  simp

omit [NormedSpace ℝ D] in
/-- Only finitely many points of a `1`-separated sequence lie within `1/4` of a compact set. -/
theorem finite_setOf_exists_dist_lt_of_isCompact {g : ℕ → D}
    (hsep : Pairwise fun m n => 1 ≤ ‖g m - g n‖) {L : Set D} (hL : IsCompact L) :
    {n | ∃ p ∈ L, dist (g n) p < 1 / 4}.Finite := by
  obtain ⟨T, -, hTf, hcov⟩ := hL.finite_cover_balls (e := 1 / 4) (by norm_num)
  refine Set.Finite.subset (s := ⋃ x ∈ T, {n | dist (g n) x < 1 / 2})
    (hTf.biUnion fun x _ => ?_) ?_
  · refine Set.Subsingleton.finite ?_
    intro m hm n hn
    by_contra hmn
    have := hsep hmn
    have h1 : dist (g m) (g n) < 1 := by
      have := dist_triangle_right (g m) (g n) x
      have hm' : dist (g m) x < 1 / 2 := hm
      have hn' : dist (g n) x < 1 / 2 := hn
      linarith
    rw [dist_eq_norm] at h1
    linarith
  · rintro n ⟨p, hp, hd⟩
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (hcov hp)
    refine mem_iUnion₂.2 ⟨x, hx, ?_⟩
    have := dist_triangle (g n) p x
    rw [mem_ball] at hpx
    show dist (g n) x < 1 / 2
    linarith

/-- The bump supremum is Hadamard differentiable at `0` (tangentially to `D`) with derivative
`0`, for a bounded sequence `g` with `‖g n‖ ≥ 1/2` and pairwise distances at least `1`. -/
theorem hadamardDiff_hadamardBumpSup {g : ℕ → D} {R : ℝ} (hgR : ∀ n, ‖g n‖ ≤ R)
    (hg : ∀ n, 1 / 2 ≤ ‖g n‖) (hsep : Pairwise fun m n => 1 ≤ ‖g m - g n‖) :
    HadamardDiff (hadamardBumpSup g) univ 0 univ (fun _ => 0) := by
  rw [hadamardDiff_univ_iff_uniformOn_isCompact]
  refine ⟨⟨continuous_const, fun _ _ _ _ => by simp, fun _ _ _ => by simp⟩, ?_⟩
  intro K hK ε hε
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  set M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by positivity
  have hKM : ∀ h ∈ K, ‖h‖ ≤ M' := fun h hh => (hM h hh).trans (by
    show M ≤ max M 0 + 1
    linarith [le_max_left M 0])
  set C : ℝ := (|R| + 1) / ε
  set L : Set D := (fun p : ℝ × D => p.1 • p.2) '' (Icc (-C) C ×ˢ K)
  have hL : IsCompact L := (isCompact_Icc.prod hK).image (continuous_fst.smul continuous_snd)
  obtain ⟨N, hN⟩ := (finite_setOf_exists_dist_lt_of_isCompact hsep hL).bddAbove
  set δ : ℝ := ((N : ℝ) + 1)⁻¹ / 4 / M'
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun t ht htδ h hh _ => ?_⟩
  rw [zero_add, hadamardBumpSup_zero hg, sub_zero, sub_zero, norm_smul, norm_inv,
    Real.norm_of_nonneg (hadamardBumpSup_nonneg g _)]
  have htpos : 0 < |t| := abs_pos.2 ht
  by_cases hsmall : ‖h‖ < ε
  · calc |t|⁻¹ * hadamardBumpSup g (t • h) ≤ |t|⁻¹ * ‖t • h‖ := by
          gcongr
          exact hadamardBumpSup_le_norm hg _
      _ = ‖h‖ := by rw [norm_smul, Real.norm_eq_abs, ← mul_assoc, inv_mul_cancel₀ htpos.ne',
          one_mul]
      _ < ε := hsmall
  · push Not at hsmall
    have hzero : ∀ n, hadamardBump g n (t • h) = 0 := by
      intro n
      by_contra hne
      have hpos : 0 < hadamardBump g n (t • h) :=
        lt_of_le_of_ne (hadamardBump_nonneg g n _) (Ne.symm hne)
      have hnorm := le_norm_of_hadamardBump_pos hg hpos
      set s : ℝ := ((n : ℝ) + 1)⁻¹
      have hs : 0 < s := by positivity
      have hlt : ‖t • h - s • g n‖ < s / 4 := by
        unfold hadamardBump at hpos
        rcases lt_max_iff.1 hpos with h' | h'
        · exact absurd h' (lt_irrefl 0)
        · linarith
      -- the point `(t / s) • h` lies within `1/4` of `g n`
      have hc : ‖(t / s) • h - g n‖ < 1 / 4 := by
        have e : (t / s) • h - g n = s⁻¹ • (t • h - s • g n) := by
          rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, div_eq_inv_mul]
        rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
        rw [inv_mul_lt_iff₀ hs]
        linarith
      have hcC : |t / s| ≤ C := by
        have h1 : ‖(t / s) • h‖ ≤ ‖g n‖ + 1 / 4 := by
          have := norm_le_insert' ((t / s) • h) (g n)
          linarith
        rw [norm_smul, Real.norm_eq_abs] at h1
        rw [le_div_iff₀ hε]
        have h2 : |t / s| * ε ≤ |t / s| * ‖h‖ := mul_le_mul_of_nonneg_left hsmall (abs_nonneg _)
        linarith [hgR n, le_abs_self R]
      have hmem : n ∈ {n | ∃ p ∈ L, dist (g n) p < 1 / 4} := by
        refine ⟨(t / s) • h, ⟨(t / s, h), ⟨⟨?_, ?_⟩, hh⟩, rfl⟩, ?_⟩
        · linarith [neg_abs_le (t / s)]
        · exact (le_abs_self _).trans hcC
        · rw [dist_eq_norm, norm_sub_rev]; exact hc
      have hnN : n ≤ N := hN hmem
      have hsN : ((N : ℝ) + 1)⁻¹ ≤ s := by
        apply inv_anti₀ (by positivity)
        exact_mod_cast Nat.succ_le_succ hnN
      have hth : ‖t • h‖ < s / 4 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |t| * ‖h‖ ≤ |t| * M' := mul_le_mul_of_nonneg_left (hKM h hh) (abs_nonneg _)
          _ < δ * M' := by gcongr
          _ = ((N : ℝ) + 1)⁻¹ / 4 := div_mul_cancel₀ _ hM'.ne'
          _ ≤ s / 4 := by linarith
      linarith
    have : hadamardBumpSup g (t • h) = 0 := by
      unfold hadamardBumpSup
      simp_rw [hzero]
      exact ciSup_const
    rw [this, mul_zero]
    exact hε

/-- The bump supremum is not Fréchet differentiable at `0`: its values at `s_n g_n → 0` are at
least `‖s_n g_n‖ / (4R)`. -/
theorem not_differentiableAt_hadamardBumpSup {g : ℕ → D} {R : ℝ} (hgR : ∀ n, ‖g n‖ ≤ R)
    (hg : ∀ n, 1 / 2 ≤ ‖g n‖) (hsep : Pairwise fun m n => 1 ≤ ‖g m - g n‖) :
    ¬ DifferentiableAt ℝ (hadamardBumpSup g) 0 := by
  rintro ⟨L, hL⟩
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) ((hg 0).trans (hgR 0))
  -- the Fréchet derivative is `0`, by uniqueness of the Hadamard derivative
  have hd := hadamardDiff_hadamardBumpSup hgR hg hsep
  have hL0 : ∀ h, L h = 0 := by
    intro h
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := hd.tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ => h) h (mem_univ _)
      (fun n => by positivity) ht tendsto_const_nhds (fun _ => mem_univ _)
    have hF : HadamardDiff (hadamardBumpSup g) univ 0 univ L :=
      HasFDerivWithinAt.hadamardDiff hL.hasFDerivWithinAt univ
    have h2 := hF.tendsto
      (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ => h) h (mem_univ _)
      (fun n => by positivity) ht tendsto_const_nhds (fun _ => mem_univ _)
    exact tendsto_nhds_unique h2 h1
  rw [hasFDerivAt_iff_tendsto] at hL
  set y : ℕ → D := fun n => ((n : ℝ) + 1)⁻¹ • g n
  have hy : Tendsto y atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [one_div] using this
    refine squeeze_zero_norm (a := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * R) (fun n => ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hgR n) (by positivity)
    · simpa using h1.mul_const R
  have hlim := hL.comp hy
  have hlow : ∀ n, 1 / (4 * R) ≤
      ((fun x' => ‖x' - 0‖⁻¹ * ‖hadamardBumpSup g x' - hadamardBumpSup g 0 - L (x' - 0)‖) ∘ y)
        n := by
    intro n
    simp only [Function.comp_apply, sub_zero, hL0, hadamardBumpSup_zero hg]
    set s : ℝ := ((n : ℝ) + 1)⁻¹
    have hs : 0 < s := by positivity
    have hyn : ‖y n‖ ≤ s * R := by
      show ‖s • g n‖ ≤ s * R
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left (hgR n) hs.le
    have hypos : 0 < ‖y n‖ := by
      show 0 < ‖s • g n‖
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      have := hg n
      positivity
    have hv : s / 4 ≤ hadamardBumpSup g (y n) := le_hadamardBumpSup g n
    rw [Real.norm_of_nonneg (hadamardBumpSup_nonneg g _), inv_mul_eq_div, le_div_iff₀ hypos]
    calc 1 / (4 * R) * ‖y n‖ ≤ 1 / (4 * R) * (s * R) := by gcongr
      _ = s / 4 := by field_simp
      _ ≤ _ := hv
  have := ge_of_tendsto' hlim hlow
  have : (0 : ℝ) < 1 / (4 * R) := by positivity
  linarith

/-- **Example 3.10.2** (van der Vaart and Wellner (2023), p. 519), the infinite-dimensional
half of "Fréchet and Hadamard differentiability are equivalent iff `D` is finite-dimensional":
on every infinite-dimensional real normed space there is a map `D → ℝ` that is Hadamard
differentiable at `0` (tangentially to `D`, with derivative `0`) but not Fréchet differentiable
at `0`. The construction is the library's own (the book gives none). -/
theorem exists_hadamardDiff_not_differentiableAt (hD : ¬ FiniteDimensional ℝ D) :
    ∃ φ : D → ℝ, HadamardDiff φ univ 0 univ (fun _ => 0) ∧ ¬ DifferentiableAt ℝ φ 0 := by
  obtain ⟨R, f, -, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hD
  -- at most one term has norm below `1/2`; drop it
  have hsmall : ∀ m n, ‖f m‖ < 1 / 2 → ‖f n‖ < 1 / 2 → m = n := by
    intro m n hm hn
    by_contra hmn
    have := hsep hmn
    have := norm_sub_le (f m) (f n)
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ n, k ≤ n → 1 / 2 ≤ ‖f n‖ := by
    by_cases hex : ∃ m, ‖f m‖ < 1 / 2
    · obtain ⟨m, hm⟩ := hex
      refine ⟨m + 1, fun n hn => ?_⟩
      by_contra hlt
      push Not at hlt
      have := hsmall m n hm hlt
      omega
    · push Not at hex
      exact ⟨0, fun n _ => hex n⟩
  set g : ℕ → D := fun n => f (n + k)
  have hg : ∀ n, 1 / 2 ≤ ‖g n‖ := fun n => hk _ (by omega)
  have hgR : ∀ n, ‖g n‖ ≤ R := fun n => hfR _
  have hgsep : Pairwise fun m n => 1 ≤ ‖g m - g n‖ := fun m n hmn =>
    hsep (fun h => hmn (by simpa using h))
  exact ⟨hadamardBumpSup g, hadamardDiff_hadamardBumpSup hgR hg hgsep,
    not_differentiableAt_hadamardBumpSup hgR hg hgsep⟩

/-- **Example 3.10.2** (van der Vaart and Wellner (2023), p. 519): Hadamard differentiability at
`0` tangentially to `D` (with a continuous linear derivative) implies Fréchet differentiability
for every map `D → ℝ` iff `D` is finite-dimensional. -/
theorem forall_hadamardDiff_hasFDerivAt_iff_finiteDimensional :
    (∀ (φ : D → ℝ) (φ' : D →L[ℝ] ℝ), HadamardDiff φ univ 0 univ φ' → HasFDerivAt φ φ' 0) ↔
      FiniteDimensional ℝ D := by
  constructor
  · intro H
    by_contra hD
    obtain ⟨φ, hφ, hnd⟩ := exists_hadamardDiff_not_differentiableAt hD
    have : HadamardDiff φ univ 0 univ (0 : D →L[ℝ] ℝ) := by
      convert hφ using 1
    exact hnd (H φ 0 this).differentiableAt
  · intro _ φ φ' hφ
    exact hadamardDiff_univ_iff_hasFDerivAt.1 hφ

end FrechetHadamard

end EmpiricalProcess
