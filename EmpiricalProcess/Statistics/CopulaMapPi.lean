/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CopulaMap

/-!
# The copula map in dimension `d` (Problem 3.10.17)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10,
Problem 3.10.17 (p. 548): "Lemma 3.10.30 can be extended to dimension `> 2`." The book gives no
statement; this file proves the natural extension of Lemma 3.10.30 (p. 535) to any finite index
set `ι` of coordinates, in the generality of `Statistics/CopulaMap.lean`.

## Encoding

* Coordinate `i` ranges over a complete, densely ordered linear order `X i` with the order
  topology (the book's `ℝ̄`). The input space is `ℓ^∞(∏_i X_i)` and the output space
  `ℓ^∞((0, 1)^ι)`.
* The `i`-th marginal is `F_i(x) = H(⊤, …, ⊤, x, ⊤, …, ⊤)` (`copulaMargPi`), and the copula map is
  `φ(H)(u) = H(F_1⁻¹(u_1), …, F_d⁻¹(u_d))` (`copulaMapPi`) with the left-continuous quantiles
  `ordQuantile`.
* The domain `copulaDomainPi X` is the set of `H` with `H = 0` whenever one coordinate is `⊥` and
  the others are `⊤`, and `H(⊤, …, ⊤) = 1`. The tangent set `copulaTangentPi F` is the subspace of
  `h(x) = k(F_1(x_1), …, F_d(x_d))` with `k` continuous on `[0, 1]^ι` (`piUnitCube ι`).
* The copula enters through `H(x) = C(F_1(x_1), …, F_d(x_d))`, and `Ċ_i` are given functions that
  are the partial derivatives of `C` (`HasDerivAt` of the coordinate sections).

## Main declarations

* **Problem 3.10.17**: `hadamardDirDiff_copulaMapPi` (directional) and `hadamardDiff_copulaMapPi`
  (two-sided, through Fang and Santos (2019), Proposition 2.1): the copula map is Hadamard
  differentiable at `H` on `copulaDomainPi X`, tangentially to `copulaTangentPi F`, with
  derivative `φ'_H(h)(u) = h(F⁻¹(u)) − Σ_i Ċ_i(u) h(⊤, …, F_i⁻¹(u_i), …, ⊤)` (`copulaDerivPi`),
  which is linear and `(1 + dM)`-Lipschitz (`norm_copulaDerivPi_sub_le`).
  `copulaMapPi_apply_eq_copula`: `φ(H) = C` on `(0, 1)^ι`.
* Steps: `copula_partial_bound_pi` (the one-coordinate expansion, with the edges `u_j → 0, 1`
  treated through `a(0) = a(1) = 0`) and `copula_expansion_pi`
  (`(C(p) − C(u))/t → Σ_i Ċ_i(u) a_i(u_i)` uniformly on `(0, 1)^ι`, by changing one coordinate at
  a time).
* Non-vacuity: the uniform distribution on `[0, 1]^ι` on `ℝ̄^ι` with the independence copula
  `C(w) = ∏_i w_i`, `Ċ_i(w) = ∏_{j ≠ i} w_j` (`hadamardDiff_copulaMapPi_erealUnitCdfPi`), with an
  instance in dimension three.

## Deviations and generality

* As in the bivariate file: neither `H` nor `C` need be a distribution function or a copula; only
  the corner values of the domain are used. Assumed in addition to the book's hypotheses (all hold
  for a genuine copula with `M = 1` and continuous marginal distribution functions): `C` is
  continuous on `[0, 1]^ι`, `|Ċ_i| ≤ M`, and `F_i` takes values in `[0, 1]`.
* The tangent set `copulaTangentPi F` is the `d`-variate analogue of `copulaTangent`. Its
  identification with the book's tangent set (continuous `h` constant on the flats of the
  marginals) is proved for `d = 2` (`mem_copulaTangent_of_continuous`,
  `continuous_of_mem_copulaTangent`) and for general `d` in
  `Statistics/CopulaMapPiEmpirical.lean` (`mem_copulaTangentPi_of_continuous`,
  `continuous_of_mem_copulaTangentPi`). The book's
  condition `h(F⁻¹(1), …) = 0`, i.e. `h(⊤) = 0`, is not part of `copulaTangentPi F`: for limits of
  admissible directions it holds automatically, as do the conditions `h = 0` when one coordinate
  is `⊥` and the others are `⊤`, and the proof of `hadamardDirDiff_copulaMapPi` derives and uses
  them.
* The partial derivative `Ċ_i` is required to be continuous on the part of the cube where the
  `i`-th coordinate lies in `(0, 1)` (the book's `(0, 1) × [0, 1]` and `[0, 1] × (0, 1)` for
  `d = 2`).
* The proof is direct, as in `Statistics/CopulaMap.lean` (no reduction through Lemma 3.10.24 (ii)).
  The delta method for the empirical copula in dimension `d` (the analogue of Example 3.10.31) is
  in `Statistics/CopulaMapPiEmpirical.lean` (`weakConv_copulaMapPi` for a general estimator,
  `weakConv_empiricalCopulaPi` end to end).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric Function

section CopulaExpansionPi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unit cube `[0, 1]^ι`. -/
def piUnitCube (ι : Type*) : Set (ι → ℝ) := Set.univ.pi fun _ => Icc (0 : ℝ) 1

omit [Fintype ι] [DecidableEq ι] in
theorem mem_piUnitCube {w : ι → ℝ} : w ∈ piUnitCube ι ↔ ∀ i, w i ∈ Icc (0 : ℝ) 1 := by
  simp only [piUnitCube, Set.mem_univ_pi]

omit [Fintype ι] [DecidableEq ι] in
theorem isCompact_piUnitCube : IsCompact (piUnitCube ι) :=
  isCompact_univ_pi fun _ => isCompact_Icc

omit [Fintype ι] in
theorem update_mem_piUnitCube {w : ι → ℝ} (hw : w ∈ piUnitCube ι) (j : ι) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : update w j s ∈ piUnitCube ι := by
  rw [mem_piUnitCube] at hw ⊢
  intro i
  by_cases h : i = j
  · subst h; simpa using hs
  · simpa [h] using hw i

omit [Fintype ι] in
/-- The mean value step in coordinate `j`. -/
theorem exists_copula_mvt_pi {C Cj : (ι → ℝ) → ℝ} {j : ι} (hC : ContinuousOn C (piUnitCube ι))
    (hd : ∀ w ∈ piUnitCube ι, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => C (update w j s)) (Cj (update w j s)) s)
    {q : ι → ℝ} (hq : q ∈ piUnitCube ι) {u p : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hpu : p ≠ u) :
    ∃ c ∈ Ioo (0 : ℝ) 1, |c - u| ≤ |p - u| ∧
      C (update q j p) - C (update q j u) = Cj (update q j c) * (p - u) := by
  have hcont : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ContinuousOn (fun s => C (update q j s)) (Icc a b) := fun a b ha hb =>
    hC.comp (show Continuous fun s : ℝ => update q j s from
      continuous_const.update j continuous_id).continuousOn fun s hs =>
      update_mem_piUnitCube hq j ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  rcases lt_or_gt_of_ne hpu with h | h
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun s => C (update q j s))
      (fun s => Cj (update q j s)) h (hcont p u hp hu)
      fun s hs => hd q hq s ⟨hp.1.trans_lt hs.1, hs.2.trans_le hu.2⟩
    refine ⟨c, ⟨hp.1.trans_lt hc.1, hc.2.trans_le hu.2⟩, ?_, ?_⟩
    · rw [abs_of_neg (by linarith [hc.2] : c - u < 0), abs_of_neg (by linarith : p - u < 0)]
      linarith [hc.1]
    · rw [hcd]
      field_simp
      ring
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun s => C (update q j s))
      (fun s => Cj (update q j s)) h (hcont u p hu hp)
      fun s hs => hd q hq s ⟨hu.1.trans_lt hs.1, hs.2.trans_le hp.2⟩
    refine ⟨c, ⟨hu.1.trans_lt hc.1, hc.2.trans_le hp.2⟩, ?_, ?_⟩
    · rw [abs_of_pos (by linarith [hc.1] : 0 < c - u), abs_of_pos (by linarith : 0 < p - u)]
      linarith [hc.2]
    · rw [hcd]
      field_simp

/-- **The one-coordinate expansion in dimension `d`** (the step of the proof of Lemma 3.10.30,
p. 537, for coordinate `j`): with `Ċ_j` continuous and bounded by `M` on the part of the cube
where the `j`-th coordinate lies in `(0, 1)`, and `a` continuous on `[0, 1]` with
`a(0) = a(1) = 0`, `(C(q[j ↦ p]) − C(q[j ↦ u_j]))/t → Ċ_j(u) a(u_j)` uniformly in `u` with
`u_j ∈ (0, 1)`, as `t ↓ 0`, `q → u` and `(p − u_j)/t → a(u_j)`. -/
theorem copula_partial_bound_pi {C Cj : (ι → ℝ) → ℝ} {j : ι} {a : ℝ → ℝ} {M : ℝ}
    (hC : ContinuousOn C (piUnitCube ι))
    (hd : ∀ w ∈ piUnitCube ι, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => C (update w j s)) (Cj (update w j s)) s)
    (hc : ContinuousOn Cj {w | w ∈ piUnitCube ι ∧ w j ∈ Ioo (0 : ℝ) 1})
    (hM : ∀ w ∈ piUnitCube ι, w j ∈ Ioo (0 : ℝ) 1 → |Cj w| ≤ M)
    (ha : ContinuousOn a (Icc 0 1)) (ha0 : a 0 = 0) (ha1 : a 1 = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → ∀ u ∈ piUnitCube ι, u j ∈ Ioo (0 : ℝ) 1 →
      ∀ q ∈ piUnitCube ι, (∀ i, |q i - u i| ≤ δ) → ∀ p ∈ Icc (0 : ℝ) 1,
      |(p - u j) / t - a (u j)| ≤ δ →
      |(C (update q j p) - C (update q j (u j))) / t - Cj u * a (u j)| ≤ ε := by
  intro ε hε
  have hM0 : 0 ≤ M := by
    have hw : (fun _ : ι => (1 / 2 : ℝ)) ∈ piUnitCube ι :=
      mem_piUnitCube.2 fun _ => ⟨by norm_num, by norm_num⟩
    exact (abs_nonneg _).trans (hM _ hw ⟨by norm_num, by norm_num⟩)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hK' : ∀ x ∈ Icc (0 : ℝ) 1, |a x| ≤ K := fun x hx => by
    rw [← Real.norm_eq_abs]; exact hK x hx
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK' 0 ⟨le_rfl, zero_le_one⟩)
  set η' := ε / (3 * (2 * M + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨ρ₀, hρ₀, hρ₀a⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous ha) η' hη'0
  set ρ := min ρ₀ (1 / 4) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have hρρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hedge : ∀ u ∈ Icc (0 : ℝ) 1, (u < ρ ∨ 1 - ρ < u) → |a u| < η' := by
    intro u hu h
    rcases h with h | h
    · have := hρ₀a u hu 0 ⟨le_rfl, zero_le_one⟩
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith)
      rwa [Real.dist_eq, ha0, sub_zero] at this
    · have := hρ₀a u hu 1 ⟨zero_le_one, le_rfl⟩
        (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]; linarith)
      rwa [Real.dist_eq, ha1, sub_zero] at this
  set S := {w | w ∈ piUnitCube ι ∧ w j ∈ Icc (ρ / 2) (1 - ρ / 2)} with hS
  have hSc : IsCompact S := by
    change IsCompact (piUnitCube ι ∩ {w | w j ∈ Icc (ρ / 2) (1 - ρ / 2)})
    refine isCompact_piUnitCube.inter_right ?_
    exact isClosed_Icc.preimage (continuous_apply j)
  have hSsub : S ⊆ {w | w ∈ piUnitCube ι ∧ w j ∈ Ioo (0 : ℝ) 1} := fun x hx =>
    ⟨hx.1, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  set η := ε / (3 * (K + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨γ, hγ, hγC⟩ := Metric.uniformContinuousOn_iff.1
    (hSc.uniformContinuousOn_of_continuous (hc.mono hSsub)) η hη0
  set m := min (γ / 2) (ρ / 2) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  set δ := min (min 1 (ε / (3 * (M + 1)))) (m / (K + 2)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδM : M * δ ≤ ε / 3 := by
    have h1 : δ ≤ ε / (3 * (M + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hδK : δ * (K + 1) < m := by
    have h1 : δ ≤ m / (K + 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨δ, hδ0, fun t ht htδ u hu huj q hq hqu p hp hpu => ?_⟩
  have hu' : u j ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self huj
  have hau : |a (u j)| ≤ K := hK' _ hu'
  have hpu' : |p - u j| ≤ δ * (K + 1) := by
    have h1 : |(p - u j) / t| ≤ K + δ := by
      have := abs_sub_abs_le_abs_sub ((p - u j) / t) (a (u j)); linarith
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht] at h1
    calc |p - u j| ≤ (K + δ) * t := h1
      _ ≤ (K + 1) * δ := mul_le_mul (by linarith) htδ ht.le (by linarith)
      _ = δ * (K + 1) := by ring
  by_cases hpu0 : p = u j
  · subst hpu0
    simp only [sub_self, zero_div, zero_sub, abs_neg] at hpu ⊢
    rw [abs_mul]
    calc |Cj u| * |a (u j)| ≤ M * δ := mul_le_mul (hM u hu huj) hpu (abs_nonneg _) hM0
      _ ≤ ε := by linarith
  obtain ⟨c, hc, hcu, hmv⟩ := exists_copula_mvt_pi hC hd hq hu' hp hpu0
  rw [hmv]
  have hcmem : update q j c ∈ piUnitCube ι := update_mem_piUnitCube hq j (Ioo_subset_Icc_self hc)
  have hcj : (update q j c) j ∈ Ioo (0 : ℝ) 1 := by simpa using hc
  have e : Cj (update q j c) * (p - u j) / t - Cj u * a (u j) =
      Cj (update q j c) * ((p - u j) / t - a (u j)) + (Cj (update q j c) - Cj u) * a (u j) := by
    ring
  rw [e]
  have h1 : |Cj (update q j c) * ((p - u j) / t - a (u j))| ≤ ε / 3 := by
    rw [abs_mul]
    calc _ ≤ M * δ := mul_le_mul (hM _ hcmem hcj) hpu (abs_nonneg _) hM0
      _ ≤ ε / 3 := hδM
  have h2 : |(Cj (update q j c) - Cj u) * a (u j)| ≤ ε / 3 := by
    rw [abs_mul]
    by_cases hmid : u j < ρ ∨ 1 - ρ < u j
    · have hae := hedge (u j) hu' hmid
      have hdiff : |Cj (update q j c) - Cj u| ≤ 2 * M := by
        have := abs_sub (Cj (update q j c)) (Cj u)
        linarith [hM _ hcmem hcj, hM u hu huj]
      have hη'e : 6 * M * η' + 3 * η' = ε := by rw [hη']; field_simp; ring
      calc _ ≤ 2 * M * η' := mul_le_mul hdiff hae.le (abs_nonneg _) (by positivity)
        _ ≤ ε / 3 := by nlinarith
    · push Not at hmid
      have hmγ : m ≤ γ / 2 := min_le_left _ _
      have hmρ : m ≤ ρ / 2 := min_le_right _ _
      have hcu' : |c - u j| < m := hcu.trans_lt (hpu'.trans_lt hδK)
      have hδγ : δ < γ := by nlinarith
      have hcS : update q j c ∈ S :=
        ⟨hcmem, by
          simp only [update_self]
          exact ⟨by linarith [(abs_lt.1 hcu').1], by linarith [(abs_lt.1 hcu').2]⟩⟩
      have huS : u ∈ S := ⟨hu, ⟨by linarith, by linarith⟩⟩
      have hdist : dist (update q j c) u < γ := by
        refine (dist_pi_lt_iff hγ).2 fun i => ?_
        rw [Real.dist_eq]
        by_cases hij : i = j
        · subst hij; simp only [update_self]; linarith
        · simp only [update_of_ne hij]; linarith [hqu i]
      have := hγC _ hcS u huS hdist
      rw [Real.dist_eq] at this
      have hηe : 3 * η * K + 3 * η = ε := by rw [hη]; field_simp
      calc _ ≤ η * K := mul_le_mul this.le hau (abs_nonneg _) hη0.le
        _ ≤ ε / 3 := by nlinarith
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2
    _ ≤ ε := by linarith


/-- **The expansion in dimension `d`** (part (iii) of the proof of Lemma 3.10.30, pp. 536–537,
for `d` coordinates): `(C(p) − C(u))/t → Σ_i Ċ_i(u) a_i(u_i)` uniformly in `u ∈ (0, 1)^ι`, as
`t ↓ 0` and `(p_i − u_i)/t → a_i(u_i)`, for `a_i` continuous on `[0, 1]` and vanishing at `0`
and `1`. The proof changes one coordinate at a time. -/
theorem copula_expansion_pi {C : (ι → ℝ) → ℝ} {Cd : ι → (ι → ℝ) → ℝ} {a : ι → ℝ → ℝ} {M : ℝ}
    (hC : ContinuousOn C (piUnitCube ι))
    (hd : ∀ j, ∀ w ∈ piUnitCube ι, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => C (update w j s)) (Cd j (update w j s)) s)
    (hc : ∀ j, ContinuousOn (Cd j) {w | w ∈ piUnitCube ι ∧ w j ∈ Ioo (0 : ℝ) 1})
    (hM : ∀ j, ∀ w ∈ piUnitCube ι, w j ∈ Ioo (0 : ℝ) 1 → |Cd j w| ≤ M)
    (ha : ∀ j, ContinuousOn (a j) (Icc 0 1)) (ha0 : ∀ j, a j 0 = 0) (ha1 : ∀ j, a j 1 = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → ∀ u : ι → ℝ, (∀ i, u i ∈ Ioo (0 : ℝ) 1) →
      ∀ p ∈ piUnitCube ι, (∀ i, |(p i - u i) / t - a i (u i)| ≤ δ) →
      |(C p - C u) / t - ∑ i, Cd i u * a i (u i)| ≤ ε := by
  intro ε hε
  set ε' := ε / (Fintype.card ι + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  choose δf hδf hbd using fun j =>
    copula_partial_bound_pi hC (hd j) (hc j) (hM j) (ha j) (ha0 j) (ha1 j) ε' hε'0
  obtain ⟨δ₁, hδ₁0, hδ₁le⟩ : ∃ δ₁ > 0, ∀ j, δ₁ ≤ δf j := by
    refine ⟨(Finset.univ.image δf ∪ {1}).min' ⟨1, by simp⟩, ?_,
      fun j => Finset.min'_le _ _ (by simp)⟩
    refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hy
    rcases hy with ⟨j, rfl⟩ | rfl
    · exact hδf j
    · exact one_pos
  choose Kf hKf using fun j => isCompact_Icc.exists_bound_of_continuousOn (ha j)
  set K := ∑ j, max (Kf j) 0 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => le_max_right _ _
  have haK : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, |a j x| ≤ K := fun j x hx => by
    rw [← Real.norm_eq_abs]
    exact (hKf j x hx).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun j => max (Kf j) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_univ j)))
  set δ := min (min δ₁ 1) (δ₁ / (K + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁0 one_pos) (by positivity)
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδK : δ * (K + 1) ≤ δ₁ := by
    have h1 : δ ≤ δ₁ / (K + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  refine ⟨δ, hδ0, fun t ht htδ u hu p hp hpu => ?_⟩
  have hu' : u ∈ piUnitCube ι := mem_piUnitCube.2 fun i => Ioo_subset_Icc_self (hu i)
  have hp' := mem_piUnitCube.1 hp
  have hclose : ∀ i, |p i - u i| ≤ δ₁ := by
    intro i
    have h1 : |(p i - u i) / t| ≤ K + δ := by
      have := abs_sub_abs_le_abs_sub ((p i - u i) / t) (a i (u i))
      linarith [hpu i, haK i (u i) (Ioo_subset_Icc_self (hu i))]
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht] at h1
    calc |p i - u i| ≤ (K + δ) * t := h1
      _ ≤ (K + 1) * δ := mul_le_mul (by linarith) htδ ht.le (by linarith)
      _ = δ * (K + 1) := by ring
      _ ≤ δ₁ := hδK
  have key : ∀ s : Finset ι, |(C (fun i => if i ∈ s then p i else u i) - C u) / t -
      ∑ i ∈ s, Cd i u * a i (u i)| ≤ s.card * ε' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      set q : ι → ℝ := fun i => if i ∈ s then p i else u i with hq
      have hqc : q ∈ piUnitCube ι := mem_piUnitCube.2 fun i => by
        simp only [q]; split_ifs
        exacts [hp' i, Ioo_subset_Icc_self (hu i)]
      have hqu : ∀ i, |q i - u i| ≤ δf j := fun i => by
        simp only [q]; split_ifs
        · exact (hclose i).trans (hδ₁le j)
        · simp only [sub_self, abs_zero]; exact (hδf j).le
      have hqj : q j = u j := by simp [q, hj]
      have hins : (fun i => if i ∈ insert j s then p i else u i) = update q j (p j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Finset.mem_insert, hij, q]
      have hbase : update q j (u j) = q := by rw [← hqj, update_eq_self]
      have hstep := hbd j t ht (htδ.trans (hδδ₁.trans (hδ₁le j))) u hu' (hu j) q hqc hqu (p j)
        (hp' j) ((hpu j).trans (hδδ₁.trans (hδ₁le j)))
      rw [hbase] at hstep
      rw [hins, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      have e : (C (update q j (p j)) - C u) / t -
          (Cd j u * a j (u j) + ∑ i ∈ s, Cd i u * a i (u i)) =
          ((C (update q j (p j)) - C q) / t - Cd j u * a j (u j)) +
          ((C q - C u) / t - ∑ i ∈ s, Cd i u * a i (u i)) := by ring
      rw [e]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ ε' + s.card * ε' := add_le_add hstep ih
        _ = ((s.card + 1 : ℕ) : ℝ) * ε' := by push_cast; ring
  have hfin := key Finset.univ
  have hp_eq : (fun i => if i ∈ (Finset.univ : Finset ι) then p i else u i) = p := by
    funext i; simp
  rw [hp_eq, Finset.card_univ] at hfin
  refine hfin.trans ?_
  have hc0 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  rw [hε', mul_div_assoc', div_le_iff₀ hc0]
  nlinarith

end CopulaExpansionPi

section CopulaMapPi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, CompleteLinearOrder (X i)]

/-- The `i`-th marginal `F_i(x) = H(⊤, …, ⊤, x, ⊤, …, ⊤)` of `H` (`x` in coordinate `i`). -/
noncomputable def copulaMargPi (H : LInf (∀ i, X i)) (i : ι) (x : X i) : ℝ :=
  H (update ⊤ i x)

/-- **The `d`-variate (pseudo) copula map**: `φ(H)(u) = H(F_1⁻¹(u_1), …, F_d⁻¹(u_d))` for
`u ∈ (0, 1)^ι`, the extension of (3.10.29) to `d` coordinates. -/
noncomputable def copulaMapPi (H : LInf (∀ i, X i)) : LInf (ι → Ioo (0 : ℝ) 1) :=
  linfOfFun fun z => H fun i => ordQuantile (copulaMargPi H i) (z i)

omit [Fintype ι] in
theorem copulaMapPi_apply (H : LInf (∀ i, X i)) (z : ι → Ioo (0 : ℝ) 1) :
    copulaMapPi H z = H fun i => ordQuantile (copulaMargPi H i) (z i) :=
  linfOfFun_apply (M := ‖H‖) (fun _ => abs_apply_le_norm H _) z

/-- The domain: bounded `H` with `H = 0` when one coordinate is `⊥` and the others are `⊤`, and
`H(⊤) = 1` (it contains all `d`-variate distribution functions on `ℝ̄^d`). -/
def copulaDomainPi (X : ι → Type*) [∀ i, CompleteLinearOrder (X i)] :
    Set (LInf (∀ i, X i)) :=
  {H | (∀ i, H (update ⊤ i ⊥) = 0) ∧ H ⊤ = 1}

/-- The tangent set: `h(x) = k(F_1(x_1), …, F_d(x_d))` with `k` continuous on `[0, 1]^ι`. -/
def copulaTangentPi (F : ∀ i, X i → ℝ) : Submodule ℝ (LInf (∀ i, X i)) where
  carrier := {h | ∃ k : (ι → ℝ) → ℝ, ContinuousOn k (piUnitCube ι) ∧
    ∀ x, h x = k fun i => F i (x i)}
  add_mem' := by
    rintro a b ⟨k, hk, hak⟩ ⟨l, hl, hbl⟩
    exact ⟨k + l, hk.add hl, fun x => by rw [FunLike.coe_add, Pi.add_apply, hak, hbl, Pi.add_apply]⟩
  zero_mem' := ⟨0, continuousOn_const, fun x => by rw [FunLike.coe_zero]; rfl⟩
  smul_mem' := by
    rintro c a ⟨k, hk, hak⟩
    exact ⟨c • k, hk.const_smul c, fun x => by
      rw [FunLike.coe_smul, Pi.smul_apply, hak, Pi.smul_apply]⟩

/-- **The derivative** of the `d`-variate copula map:
`φ'(h)(u) = h(F⁻¹(u)) − Σ_i Ċ_i(u) h(⊤, …, F_i⁻¹(u_i), …, ⊤)`. -/
noncomputable def copulaDerivPi (F : ∀ i, X i → ℝ) (Cd : ι → (ι → ℝ) → ℝ)
    (h : LInf (∀ i, X i)) : LInf (ι → Ioo (0 : ℝ) 1) :=
  linfOfFun fun z => h (fun i => ordQuantile (F i) (z i)) -
    ∑ i, Cd i (fun j => (z j : ℝ)) * h (update ⊤ i (ordQuantile (F i) (z i)))

variable {F : ∀ i, X i → ℝ} {C : (ι → ℝ) → ℝ} {Cd : ι → (ι → ℝ) → ℝ} {M : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem coe_mem_piUnitCube (z : ι → Ioo (0 : ℝ) 1) : (fun j => (z j : ℝ)) ∈ piUnitCube ι :=
  mem_piUnitCube.2 fun j => Ioo_subset_Icc_self (z j).2

theorem abs_copulaDerivPi_le (hM : ∀ i, ∀ w ∈ piUnitCube ι, w i ∈ Ioo (0 : ℝ) 1 → |Cd i w| ≤ M)
    (h : LInf (∀ i, X i)) (z : ι → Ioo (0 : ℝ) 1) :
    |h (fun i => ordQuantile (F i) (z i)) -
      ∑ i, Cd i (fun j => (z j : ℝ)) * h (update ⊤ i (ordQuantile (F i) (z i)))| ≤
      (1 + Fintype.card ι * M) * ‖h‖ := by
  have hM0 : ∀ i, |Cd i (fun j => (z j : ℝ))| ≤ M := fun i =>
    hM i _ (coe_mem_piUnitCube z) (z i).2
  have hs : |∑ i, Cd i (fun j => (z j : ℝ)) * h (update ⊤ i (ordQuantile (F i) (z i)))| ≤
      Fintype.card ι * (M * ‖h‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : ι, M * ‖h‖ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hM0 i) (abs_apply_le_norm _ _) (abs_nonneg _)
            ((abs_nonneg _).trans (hM0 i))
      _ = Fintype.card ι * (M * ‖h‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc _ ≤ |h (fun i => ordQuantile (F i) (z i))| + |∑ i, Cd i (fun j => (z j : ℝ)) *
        h (update ⊤ i (ordQuantile (F i) (z i)))| := abs_sub _ _
    _ ≤ ‖h‖ + Fintype.card ι * (M * ‖h‖) := add_le_add (abs_apply_le_norm _ _) hs
    _ = (1 + Fintype.card ι * M) * ‖h‖ := by ring

theorem copulaDerivPi_apply (hM : ∀ i, ∀ w ∈ piUnitCube ι, w i ∈ Ioo (0 : ℝ) 1 → |Cd i w| ≤ M)
    (h : LInf (∀ i, X i)) (z : ι → Ioo (0 : ℝ) 1) :
    copulaDerivPi F Cd h z = h (fun i => ordQuantile (F i) (z i)) -
      ∑ i, Cd i (fun j => (z j : ℝ)) * h (update ⊤ i (ordQuantile (F i) (z i))) :=
  linfOfFun_apply (abs_copulaDerivPi_le hM h) z

theorem copulaDerivPi_sub (hM : ∀ i, ∀ w ∈ piUnitCube ι, w i ∈ Ioo (0 : ℝ) 1 → |Cd i w| ≤ M)
    (h h' : LInf (∀ i, X i)) :
    copulaDerivPi F Cd h - copulaDerivPi F Cd h' = copulaDerivPi F Cd (h - h') := by
  ext z
  simp only [FunLike.coe_sub, Pi.sub_apply, copulaDerivPi_apply hM, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- The derivative is `(1 + d M)`-Lipschitz on all of `ℓ^∞`. -/
theorem norm_copulaDerivPi_sub_le
    (hM : ∀ i, ∀ w ∈ piUnitCube ι, w i ∈ Ioo (0 : ℝ) 1 → |Cd i w| ≤ M) (h h' : LInf (∀ i, X i)) :
    ‖copulaDerivPi F Cd h - copulaDerivPi F Cd h'‖ ≤
      (1 + Fintype.card ι * M) * ‖h - h'‖ := by
  rw [copulaDerivPi_sub hM]
  have hM0 : 0 ≤ 1 + Fintype.card ι * M := by
    by_cases hι : Nonempty ι
    · obtain ⟨i⟩ := hι
      have hw : (fun _ : ι => (1 / 2 : ℝ)) ∈ piUnitCube ι :=
        mem_piUnitCube.2 fun _ => ⟨by norm_num, by norm_num⟩
      have := (abs_nonneg _).trans (hM i _ hw ⟨by norm_num, by norm_num⟩)
      positivity
    · rw [not_nonempty_iff] at hι
      simp
  refine lp.norm_le_of_forall_le (by positivity) fun z => ?_
  rw [copulaDerivPi_apply hM, Real.norm_eq_abs]
  exact abs_copulaDerivPi_le hM _ z

theorem continuous_copulaDerivPi
    (hM : ∀ i, ∀ w ∈ piUnitCube ι, w i ∈ Ioo (0 : ℝ) 1 → |Cd i w| ≤ M) :
    Continuous (copulaDerivPi F Cd : LInf (∀ i, X i) → _) := by
  set L := 1 + Fintype.card ι * max M 0 with hL
  have hL0 : 0 < L := by positivity
  refine Metric.continuous_iff.2 fun b ε hε => ⟨ε / L, by positivity, fun c hc => ?_⟩
  rw [dist_eq_norm] at hc ⊢
  calc _ ≤ (1 + Fintype.card ι * M) * ‖c - b‖ := norm_copulaDerivPi_sub_le hM c b
    _ ≤ L * ‖c - b‖ := by
        have : M ≤ max M 0 := le_max_left M 0
        rw [hL]; gcongr
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hc hL0
    _ = ε := by field_simp

theorem isLinearOn_copulaDerivPi
    (hM : ∀ i, ∀ w ∈ piUnitCube ι, w i ∈ Ioo (0 : ℝ) 1 → |Cd i w| ≤ M)
    (D₀ : Set (LInf (∀ i, X i))) : IsLinearOn (copulaDerivPi F Cd) D₀ := by
  refine ⟨fun x _ y _ => ?_, fun c x _ => ?_⟩
  · ext w
    simp only [FunLike.coe_add, Pi.add_apply, copulaDerivPi_apply hM, mul_add,
      Finset.sum_add_distrib]
    ring
  · ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, copulaDerivPi_apply hM]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

end CopulaMapPi

section CopulaMapPiDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, CompleteLinearOrder (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, OrderTopology (X i)]
  [∀ i, DenselyOrdered (X i)]
  {F : ∀ i, X i → ℝ} {C : (ι → ℝ) → ℝ} {Cd : ι → (ι → ℝ) → ℝ} {M : ℝ}

/-- **Problem 3.10.17** (p. 548): Lemma 3.10.30 in dimension `d`, directional form. The copula
map `H ↦ H(F_1⁻¹, …, F_d⁻¹)` from `ℓ^∞(∏_i X_i)` to `ℓ^∞((0, 1)^ι)` is Hadamard directionally
differentiable at `H` on `copulaDomainPi X`, tangentially to `copulaTangentPi F`, with
derivative `φ'_H(h)(u) = h(F⁻¹(u)) − Σ_i Ċ_i(u) h(⊤, …, F_i⁻¹(u_i), …, ⊤)`. Hypotheses:
`H(x) = C(F_1(x_1), …, F_d(x_d))` with continuous marginals `F_i` (with values in `[0, 1]`),
`C` continuous on `[0, 1]^ι`, and partial derivatives `Ċ_i` that are continuous and bounded on
the part of the cube where the `i`-th coordinate lies in `(0, 1)`. -/
theorem hadamardDirDiff_copulaMapPi {H : LInf (∀ i, X i)}
    (hF : ∀ i x, H (update ⊤ i x) = F i x) (hFc : ∀ i, Continuous (F i))
    (hF01 : ∀ i x, F i x ∈ Icc (0 : ℝ) 1) (hH : H ∈ copulaDomainPi X)
    (hHC : ∀ x, H x = C fun i => F i (x i)) (hC : ContinuousOn C (piUnitCube ι))
    (hd : ∀ j, ∀ w ∈ piUnitCube ι, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => C (update w j s)) (Cd j (update w j s)) s)
    (hc : ∀ j, ContinuousOn (Cd j) {w | w ∈ piUnitCube ι ∧ w j ∈ Ioo (0 : ℝ) 1})
    (hM : ∀ j, ∀ w ∈ piUnitCube ι, w j ∈ Ioo (0 : ℝ) 1 → |Cd j w| ≤ M) :
    HadamardDirDiff copulaMapPi (copulaDomainPi X) H (copulaTangentPi F)
      (copulaDerivPi F Cd) := by
  obtain ⟨hH0, hH1⟩ := hH
  have htop : ∀ i, update (⊤ : ∀ i, X i) i ⊤ = ⊤ := fun i => update_eq_self_iff.2 rfl
  have hF0 : ∀ i, F i ⊥ = 0 := fun i => by rw [← hF]; exact hH0 i
  have hF1 : ∀ i, F i ⊤ = 1 := fun i => by rw [← hF, htop]; exact hH1
  have hvec : ∀ i (y : X i),
      (fun j => F j (update (⊤ : ∀ i, X i) i y j)) = update (1 : ι → ℝ) i (F i y) := by
    intro i y; funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hF1]
  have hvtop : (fun j => F j ((⊤ : ∀ i, X i) j)) = 1 := funext fun j => hF1 j
  have h1c : (1 : ι → ℝ) ∈ piUnitCube ι := mem_piUnitCube.2 fun _ => right_mem_Icc.2 zero_le_one
  refine ⟨(continuous_copulaDerivPi hM).continuousOn, fun t h h₀ hh₀ ht ht0 hh hdom => ?_⟩
  obtain ⟨k, hk, hkh⟩ := hh₀
  have hcorner : ∀ n, (∀ i, h n (update ⊤ i ⊥) = 0) ∧ h n ⊤ = 0 := by
    intro n
    obtain ⟨d1, d2⟩ := hdom n
    refine ⟨fun i => ?_, ?_⟩
    · have := d1 i
      rw [linf_add_smul_apply, hH0 i, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left (ht n).ne'
    · rw [linf_add_smul_apply, hH1, add_eq_left] at d2
      exact (mul_eq_zero.1 d2).resolve_left (ht n).ne'
  have hlim : ∀ z, (∀ n, h n z = 0) → h₀ z = 0 := fun z hz =>
    tendsto_nhds_unique (tendsto_apply_of_tendsto_linf hh z)
      (by simp only [hz]; exact tendsto_const_nhds)
  have hk0 : ∀ i, k (update 1 i 0) = 0 := fun i => by
    have := hlim (update ⊤ i ⊥) fun n => (hcorner n).1 i
    rwa [hkh, hvec, hF0] at this
  have hk1 : k 1 = 0 := by
    have := hlim ⊤ fun n => (hcorner n).2
    rwa [hkh, hvtop] at this
  obtain ⟨Kk, hKk⟩ := isCompact_piUnitCube.exists_bound_of_continuousOn hk
  set K := max Kk 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hkK : ∀ z ∈ piUnitCube ι, |k z| ≤ K := fun z hz => by
    rw [← Real.norm_eq_abs]; exact (hKk z hz).trans (le_max_left _ _)
  have hkuc := Metric.uniformContinuousOn_iff.1
    (isCompact_piUnitCube.uniformContinuousOn_of_continuous hk)
  have hupd : ∀ i, Continuous fun p : ℝ => update (1 : ι → ℝ) i p := fun i =>
    continuous_const.update i continuous_id
  have hupd1 : ∀ i, update (1 : ι → ℝ) i 1 = 1 := fun i => update_eq_self_iff.2 rfl
  set a : ι → ℝ → ℝ := fun i p => -k (update 1 i p) with ha_def
  have ha : ∀ i, ContinuousOn (a i) (Icc 0 1) := fun i =>
    (hk.comp (hupd i).continuousOn fun p hp => update_mem_piUnitCube h1c i hp).neg
  have hexp := copula_expansion_pi hC hd hc hM ha (fun i => by simp [a, hk0])
    (fun i => by simp [a, hupd1, hk1])
  have hFξ : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, F i (ordQuantile (F i) u) = u := fun i u hu =>
    apply_ordQuantile_eq (hFc i) (by rw [hF0]; exact hu.1) (by rw [hF1]; exact hu.2)
  have hkF : ∀ i, Continuous fun x => k (update 1 i (F i x)) := fun i =>
    hk.comp_continuous ((hupd i).comp (hFc i)) fun x => update_mem_piUnitCube h1c i (hF01 i x)
  have hnorm : Tendsto (fun n => ‖h n - h₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hh
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδe⟩ := hexp (ε / 4) (by positivity)
  obtain ⟨γ, hγ, hγk⟩ := hkuc (min (δ / 2) (ε / 4)) (lt_min (by positivity) (by positivity))
  have hev := (ht0.eventually (gt_mem_nhds (show (0 : ℝ) < min δ (γ / (K + 1)) from
    lt_min hδ (by positivity)))).and (hnorm.eventually (gt_mem_nhds
      (show (0 : ℝ) < min 1 (min (δ / 2) (ε / 4)) from
        lt_min one_pos (lt_min (by positivity) (by positivity)))))
  refine hev.mono fun n ⟨htn, hhn⟩ => ?_
  have hs0 : 0 < t n := ht n
  set s := t n with hs
  set e := ‖h n - h₀‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hsδ : s ≤ δ := (htn.trans_le (min_le_left _ _)).le
  have hsγ : s * (K + 1) < γ := by
    have := htn.trans_le (min_le_right _ _); rwa [lt_div_iff₀ (by positivity)] at this
  have he1 : e < 1 := hhn.trans_le (min_le_left _ _)
  have heδ : e < δ / 2 := hhn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heε : e < ε / 4 := hhn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdiff : ∀ z, |h n z - h₀ z| ≤ e := fun z => abs_apply_sub_le _ _ z
  have hmarg : ∀ c : ℝ → ℝ, (∀ p ∈ Icc (0 : ℝ) 1, |c p| ≤ K) →
      (∀ p ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |p - u| < γ →
        |c p - c u| < min (δ / 2) (ε / 4)) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, |p + s * c p - u| ≤ s * e →
        |p - u| < γ ∧ |(p - u) / s - -c u| ≤ δ := by
    intro c hcK hcuc u hu p hp hpu
    have hpu' : |p - u| < γ := by
      have h1 : |p - u| ≤ s * e + s * |c p| := by
        have := abs_sub (p + s * c p - u) (s * c p)
        rw [show p + s * c p - u - s * c p = p - u by ring, abs_mul, abs_of_pos hs0] at this
        linarith
      have h2 : s * e + s * |c p| ≤ s * (K + 1) := by
        nlinarith [hcK p hp]
      linarith
    refine ⟨hpu', ?_⟩
    have e1 : (p - u) / s - -c u = (p + s * c p - u) / s + (c u - c p) := by
      field_simp; ring
    rw [e1]
    have f1 : |(p + s * c p - u) / s| ≤ e := by
      rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]; linarith
    have f2 : |c u - c p| < δ / 2 := by
      rw [abs_sub_comm]; exact (hcuc p hp u hu hpu').trans_le (min_le_left _ _)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ δ := by linarith
  have hkuci : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |p - u| < γ →
      |k (update 1 i p) - k (update 1 i u)| < min (δ / 2) (ε / 4) := fun i p hp u hu hpu => by
    have := hγk (update 1 i p) (update_mem_piUnitCube h1c i hp) (update 1 i u)
      (update_mem_piUnitCube h1c i hu) (by
        refine (dist_pi_lt_iff hγ).2 fun j => ?_
        by_cases hj : j = i
        · subst hj; simpa [Real.dist_eq] using hpu
        · simpa [hj] using hγ)
    rwa [Real.dist_eq] at this
  have hq : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      |F i (ordQuantile (fun x => F i x + s * h n (update ⊤ i x)) u) +
        s * k (update 1 i (F i (ordQuantile (fun x => F i x + s * h n (update ⊤ i x)) u))) -
        u| ≤ s * e := by
    intro i u hu
    refine abs_sub_le_of_ordQuantile (ψ := fun x => F i x + s * k (update 1 i (F i x)))
      ((hFc i).add (continuous_const.mul (hkF i))) (fun x => ?_)
      (by
        show F i ⊥ + s * k (update 1 i (F i ⊥)) ≤ _
        rw [hF0, hk0, mul_zero, add_zero]; nlinarith [hu.1])
      (by
        show _ ≤ F i ⊤ + s * k (update 1 i (F i ⊤))
        rw [hF1, hupd1, hk1, mul_zero, add_zero]; nlinarith [hu.2])
    have := hdiff (update ⊤ i x)
    rw [hkh, hvec] at this
    rw [show F i x + s * h n (update ⊤ i x) - (F i x + s * k (update 1 i (F i x))) =
      s * (h n (update ⊤ i x) - k (update 1 i (F i x))) by ring, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left this hs0.le
  have hmarg_eq : ∀ i, copulaMargPi (H + s • h n) i =
      fun x => F i x + s * h n (update ⊤ i x) := fun i => by
    funext x; simp only [copulaMargPi, linf_add_smul_apply, hF]
  have hmargH : ∀ i, copulaMargPi H i = F i := fun i => funext fun x => hF i x
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity : (0 : ℝ) ≤ 3 * ε / 4) ?_)
    (by linarith)
  intro z
  rw [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
    copulaMapPi_apply, copulaMapPi_apply, copulaDerivPi_apply hM, smul_eq_mul,
    Real.norm_eq_abs]
  simp only [hmarg_eq, hmargH, linf_add_smul_apply]
  have hu : ∀ i, (z i : ℝ) ∈ Ioo (0 : ℝ) 1 := fun i => (z i).2
  have hu' : ∀ i, (z i : ℝ) ∈ Icc (0 : ℝ) 1 := fun i => Ioo_subset_Icc_self (hu i)
  have hFz : ∀ i, F i (ordQuantile (F i) (z i)) = z i := fun i => hFξ i _ (hu' i)
  set ξ : ∀ i, X i := fun i => ordQuantile (fun x => F i x + s * h n (update ⊤ i x)) (z i)
    with hξ
  rw [hHC ξ, hHC, hkh]
  simp only [hkh, hvec, hFz]
  set u : ι → ℝ := fun i => (z i : ℝ) with hu_def
  set p : ι → ℝ := fun i => F i (ξ i) with hp_def
  have hp : p ∈ piUnitCube ι := mem_piUnitCube.2 fun i => hF01 i _
  have hm : ∀ i, |p i - u i| < γ ∧ |(p i - u i) / s - -k (update 1 i (u i))| ≤ δ := fun i =>
    hmarg (fun q => k (update 1 i q)) (fun q hq => hkK _ (update_mem_piUnitCube h1c i hq))
      (hkuci i) (u i) (hu' i) (p i) (hF01 i _) (hq i (u i) (hu' i))
  have T1 := hδe s hs0 hsδ u hu p hp fun i => (hm i).2
  have T2 : |h n ξ - k p| ≤ e := by
    have := hdiff ξ; rwa [hkh] at this
  have T3 : |k p - k u| < ε / 4 := by
    have := hγk p hp u (mem_piUnitCube.2 hu')
      ((dist_pi_lt_iff hγ).2 fun i => by rw [Real.dist_eq]; exact (hm i).1)
    rw [Real.dist_eq] at this
    exact this.trans_le (min_le_right _ _)
  have e : s⁻¹ * (C p + s * h n ξ - C u) - (k u - ∑ i, Cd i u * k (update 1 i (u i))) =
      ((C p - C u) / s - ∑ i, Cd i u * a i (u i)) + (h n ξ - k p) + (k p - k u) := by
    simp only [a, mul_neg, Finset.sum_neg_distrib]
    field_simp
    ring
  rw [e]
  have := abs_add_le ((C p - C u) / s - ∑ i, Cd i u * a i (u i)) (h n ξ - k p)
  have := abs_add_le (((C p - C u) / s - ∑ i, Cd i u * a i (u i)) + (h n ξ - k p))
    (k p - k u)
  linarith

end CopulaMapPiDiff

section CopulaMapPiTwoSided

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, CompleteLinearOrder (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, OrderTopology (X i)]
  [∀ i, DenselyOrdered (X i)]
  {F : ∀ i, X i → ℝ} {C : (ι → ℝ) → ℝ} {Cd : ι → (ι → ℝ) → ℝ} {M : ℝ}

/-- **Problem 3.10.17** (p. 548): Lemma 3.10.30 in dimension `d`, two-sided form (Hadamard
differentiability tangentially to the subspace `copulaTangentPi F`), through Fang and Santos
(2019), Proposition 2.1 (`hadamardDirDiff_and_isLinearOn_iff`). -/
theorem hadamardDiff_copulaMapPi {H : LInf (∀ i, X i)}
    (hF : ∀ i x, H (update ⊤ i x) = F i x) (hFc : ∀ i, Continuous (F i))
    (hF01 : ∀ i x, F i x ∈ Icc (0 : ℝ) 1) (hH : H ∈ copulaDomainPi X)
    (hHC : ∀ x, H x = C fun i => F i (x i)) (hC : ContinuousOn C (piUnitCube ι))
    (hd : ∀ j, ∀ w ∈ piUnitCube ι, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => C (update w j s)) (Cd j (update w j s)) s)
    (hc : ∀ j, ContinuousOn (Cd j) {w | w ∈ piUnitCube ι ∧ w j ∈ Ioo (0 : ℝ) 1})
    (hM : ∀ j, ∀ w ∈ piUnitCube ι, w j ∈ Ioo (0 : ℝ) 1 → |Cd j w| ≤ M) :
    HadamardDiff copulaMapPi (copulaDomainPi X) H (copulaTangentPi F) (copulaDerivPi F Cd) :=
  (hadamardDirDiff_and_isLinearOn_iff (copulaTangentPi F)).1
    ⟨hadamardDirDiff_copulaMapPi hF hFc hF01 hH hHC hC hd hc hM,
      isLinearOn_copulaDerivPi hM _⟩

omit [Fintype ι] in
/-- At `H` itself the copula map returns the copula: `φ(H)(u) = C(u)` on `(0, 1)^ι`. -/
theorem copulaMapPi_apply_eq_copula {H : LInf (∀ i, X i)}
    (hF : ∀ i x, H (update ⊤ i x) = F i x) (hFc : ∀ i, Continuous (F i))
    (hH : H ∈ copulaDomainPi X) (hHC : ∀ x, H x = C fun i => F i (x i))
    (z : ι → Ioo (0 : ℝ) 1) : copulaMapPi H z = C fun i => (z i : ℝ) := by
  obtain ⟨hH0, hH1⟩ := hH
  have htop : ∀ i, update (⊤ : ∀ i, X i) i ⊤ = ⊤ := fun i => update_eq_self_iff.2 rfl
  have hmargH : ∀ i, copulaMargPi H i = F i := fun i => funext fun x => hF i x
  rw [copulaMapPi_apply, hHC]
  simp only [hmargH]
  congr 1
  funext i
  refine apply_ordQuantile_eq (hFc i) ?_ ?_
  · rw [← hF, hH0 i]; exact (z i).2.1.le
  · rw [← hF, htop, hH1]; exact (z i).2.2.le

end CopulaMapPiTwoSided

/-! ### Non-vacuity: the independence copula in dimension three -/

section CopulaPiExamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The distribution function of the uniform law on `[0, 1]^ι`, on `ℝ̄^ι`:
`x ↦ ∏_i U(x_i)` with `U` the uniform distribution function on `ℝ̄`. -/
noncomputable def erealUnitCdfPi (ι : Type*) [Fintype ι] : LInf (ι → EReal) :=
  linfOfFun fun x => ∏ i, erealUnitCdf (x i)

omit [DecidableEq ι] in
theorem erealUnitCdfPi_apply (x : ι → EReal) : erealUnitCdfPi ι x = ∏ i, erealUnitCdf (x i) := by
  refine linfOfFun_apply (M := 1) (fun w => ?_) x
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (erealUnitCdf_mem_Icc _).1)]
  exact Finset.prod_le_one₀ (fun i _ => (erealUnitCdf_mem_Icc _).1)
    fun i _ => (erealUnitCdf_mem_Icc _).2

/-- The independence copula `C(w) = ∏_i w_i` and its partial derivatives
`Ċ_i(w) = ∏_{j ≠ i} w_j`. -/
theorem hadamardDiff_copulaMapPi_erealUnitCdfPi :
    HadamardDiff copulaMapPi (copulaDomainPi fun _ : ι => EReal) (erealUnitCdfPi ι)
      (copulaTangentPi (ι := ι) (X := fun _ => EReal) fun _ => erealUnitCdf)
      (copulaDerivPi (fun _ => erealUnitCdf) fun i w => ∏ j ∈ Finset.univ \ {i}, w j) := by
  have hupd : ∀ (i : ι) (x : EReal),
      (∏ j, erealUnitCdf (update (⊤ : ι → EReal) i x j)) = erealUnitCdf x := fun i x => by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hmono : ∀ w ∈ piUnitCube ι, ∀ i, |∏ j ∈ Finset.univ \ {i}, w j| ≤ 1 := by
    intro w hw i
    have hw' := mem_piUnitCube.1 hw
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (hw' j).1)]
    exact Finset.prod_le_one₀ (fun j _ => (hw' j).1) fun j _ => (hw' j).2
  refine hadamardDiff_copulaMapPi (C := fun w => ∏ j, w j) (M := 1)
    (fun i x => by rw [erealUnitCdfPi_apply, hupd]) (fun _ => continuous_erealUnitCdf)
    (fun _ => erealUnitCdf_mem_Icc)
    ⟨fun i => by rw [erealUnitCdfPi_apply, hupd]; simp,
      by rw [erealUnitCdfPi_apply]; simp⟩
    (fun x => erealUnitCdfPi_apply x)
    (continuous_finsetProd _ fun j _ => continuous_apply j).continuousOn
    (fun i w _ s _ => ?_)
    (fun i => (continuous_finsetProd _ fun j _ => continuous_apply j).continuousOn)
    (fun i w hw _ => hmono w hw i)
  have e1 : (fun s => ∏ j, update w i s j) = fun s => s * ∏ j ∈ Finset.univ \ {i}, w j := by
    funext s; exact Finset.prod_update_of_mem (Finset.mem_univ i) w s
  have e2 : ∏ j ∈ Finset.univ \ {i}, update w i s j = ∏ j ∈ Finset.univ \ {i}, w j :=
    Finset.prod_update_of_notMem (by simp) w s
  rw [e1, e2]
  simpa using (hasDerivAt_id s).mul_const (∏ j ∈ Finset.univ \ {i}, w j)

/-- Non-vacuity of Problem 3.10.17 in dimension three: the uniform distribution on `[0, 1]³`, on
`ℝ̄³`, with the independence copula. -/
example : HadamardDiff copulaMapPi (copulaDomainPi fun _ : Fin 3 => EReal) (erealUnitCdfPi (Fin 3))
    (copulaTangentPi (ι := Fin 3) (X := fun _ => EReal) fun _ => erealUnitCdf)
    (copulaDerivPi (fun _ => erealUnitCdf) fun i w => ∏ j ∈ Finset.univ \ {i}, w j) :=
  hadamardDiff_copulaMapPi_erealUnitCdfPi

end CopulaPiExamples

end EmpiricalProcess
