/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DistortionDependentFCLT

/-!
# Consistency of the circular block bootstrap for stationary `m`-dependent data

The data are the coordinates `X₀, X₁, …` of `ℝ^ℕ` under the law `μ` of a strictly stationary
`m`-dependent sequence with marginal `P`. For a weight `φ`, `f_t = weightedIndicator φ t` and
`V*ₙ = circBlockBootProc φ n ℓₙ kₙ ω I` is the class-indexed circular block bootstrap process with
`kₙ = ⌊n/ℓₙ⌋` blocks whose start points `I : Fin kₙ → Fin n` are drawn uniformly. BZ16 =
E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard
differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222.

## Main results

* `tendsto_measure_dBL_circBlockBootProc_of_mDep`: for stationary `m`-dependent data, a
  continuous weight `φ ≥ 0` that is nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)`
  with `∫ φ² dP < ∞`, block lengths `ℓₙ → ∞` with `ℓₙ²/n → 0`, and any tight `L` with
  `φ √n (𝔽ₙ − F) ⇝ L`, the circular block bootstrap process is consistent for `L`:
  `μ(d_BL(law_I V*ₙ, L) > ε) → 0`.
* `mDependentCircBlockBootstrap : MDependentCircBlockBootstrap` and
  `mDependentCircBlockBootOsc : MDependentCircBlockBootOsc`: the statements
  `MDependentCircBlockBootstrap` and `MDependentCircBlockBootOsc` hold.
* `exists_gaussian_weakConv_and_blockBootstrap_of_mDep`,
  `QuasiHadamardDiff.empiricalCDF_blockBootstrap_of_mDep`,
  `avar_empiricalCDF_blockBootstrap_maxPair_of_mDep`: the corrected BZ16 Theorem 5.4 (with
  the Gaussian limit identified), the block-bootstrap delta method, and the `AVaR_{1/2}` example
  for the `1`-dependent moving maxima, without cited hypotheses.

## Method

Given the data, write `Dᵢ = Σ_j #{r < ℓ : (I_j + r) mod n = i}` for the number of times the
index `i < n` is resampled. Then `Σ_q h(X*_q) = Σ_{i<n} Dᵢ h(Xᵢ)` and `Σᵢ Dᵢ = kℓ`, so for
`h = f_s − f_t`,
`V*ₙ(s) − V*ₙ(t) = n^{-1/2} [Σ_{a<k} Σ_{i : a < Dᵢ} (h(Xᵢ) − Ph) − Σ_{i<n} (h(Xᵢ) − Ph)
+ (kℓ − n) Ph]`
(layer-cake decomposition). Each layer is a deterministic (given `I`) set of indices, and a
partial sum of `m`-dependent data over any index set splits into `m + 1` residue classes, each a
partial sum of i.i.d. `P` variables. The i.i.d. asymptotic equicontinuity in mean of the
`P`-Donsker weighted class (`IsDonsker.variance_mean_equicontinuous`; van der Vaart and Wellner,
Corollary 2.3.12, in mean form) bounds the outer expectation of the modulus over a set of size
`c` by `ε √c` once `c ≥ n₀`, and by `4 n₀ PG` (envelope `G`) for smaller sets. Averaging over
`I`, the cubic moment bound `avg_I Dᵢ³ ≤ 5` (for `kℓ ≤ n`) and Cauchy–Schwarz give
`avg_I Σ_a √|layer a| ≤ √10 · √n`,
and the number of nonempty layers is `o(√n)` on average. Markov's inequality then yields the
conditional oscillation condition for the semimetric `ρ(s, t) = Var_P(f_s − f_t) + ρ_L(s, t)`,
and the assembly criterion together with the conditional finite-dimensional CLT gives
consistency.

## Deviations

The block-length condition used is `ℓₙ → ∞`, `ℓₙ²/n → 0`; monotonicity of `ℓ`, the rate
`ℓₙ = O(n^γ)` with `γ < (p − 2)/(2(p − 1))`, and moments beyond `∫ φ² dP < ∞` are not needed for
the class-indexed consistency theorem (they remain in the statement of
`MDependentCircBlockBootstrap`, which is implied).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

section WindowCount

/-- The number of offsets `r < ℓ` with `(x + r) mod n = i`: the multiplicity of the index `i` in
the circular block of length `ℓ` starting at `x`. -/
private def winHit (n ℓ i x : ℕ) : ℕ :=
  ((Finset.range ℓ).filter fun r => (x + r) % n = i).card

private theorem eq_of_add_mod_eq' {n a b c : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  have := Nat.ModEq.add_right_cancel' c h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

private theorem winHit_le_one {n ℓ : ℕ} (hℓ : ℓ ≤ n) (i x : ℕ) : winHit n ℓ i x ≤ 1 := by
  refine Finset.card_le_one.2 fun r1 h1 r2 h2 => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
  refine eq_of_add_mod_eq' (n := n) (a := r1) (b := r2) (c := x) (by omega) (by omega) ?_
  rw [add_comm r1, add_comm r2, h1.2, h2.2]

private theorem sum_winHit_le (n ℓ i : ℕ) : ∑ x : Fin n, winHit n ℓ i x ≤ ℓ := by
  simp only [winHit, Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ r ∈ Finset.range ℓ, ∑ x : Fin n, (if ((x : ℕ) + r) % n = i then 1 else 0)
      ≤ ∑ _r ∈ Finset.range ℓ, 1 := Finset.sum_le_sum fun r _ => by
        rw [← Finset.card_filter]
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (eq_of_add_mod_eq' a.2 b.2 (ha.trans hb.symm))
    _ = ℓ := by simp

/-- Every block of length `ℓ` covers `ℓ` indices with multiplicity: `Σ_{i<n} winHit = ℓ`. -/
private theorem sum_range_winHit {n : ℕ} (hn : 0 < n) (ℓ x : ℕ) :
    ∑ i ∈ Finset.range n, winHit n ℓ i x = ℓ := by
  simp only [winHit]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun r => (x + r) % n)
    (fun r _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hn))), Finset.card_range]

/-- `Σ_I Π_{j ∈ S} a(I j) = (Σ_x a x)^{|S|} n^{k − |S|}` over all maps `I : Fin k → Fin n`. -/
private theorem sum_prod_comp_eq {n k : ℕ} (S : Finset (Fin k)) (a : Fin n → ℝ) :
    ∑ I : Fin k → Fin n, ∏ j ∈ S, a (I j) =
      (∑ x, a x) ^ S.card * (n : ℝ) ^ (k - S.card) := by
  classical
  have h1 : ∀ I : Fin k → Fin n, ∏ j ∈ S, a (I j) =
      ∏ j, (if j ∈ S then a (I j) else 1) := fun I => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j x => if j ∈ S then a x else 1)]
  simp only [Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  congr 2
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (by simp), Finset.card_univ,
    Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem triple_le_prod {k : ℕ} (b : Fin k → ℝ) (hb0 : ∀ j, 0 ≤ b j)
    (hb1 : ∀ j, b j ≤ 1) (j1 j2 j3 : Fin k) :
    b j1 * b j2 * b j3 ≤ ∏ j ∈ ({j1, j2, j3} : Finset (Fin k)), b j := by
  have hx1 := hb0 j1; have hx2 := hb0 j2; have hx3 := hb0 j3
  have hy1 := sub_nonneg.2 (hb1 j1); have hy2 := sub_nonneg.2 (hb1 j2)
  have hy3 := sub_nonneg.2 (hb1 j3)
  obtain h12 := eq_or_ne j1 j2
  obtain h13 := eq_or_ne j1 j3
  obtain h23 := eq_or_ne j2 j3
  rcases h12 with rfl | h12 <;> rcases h13 with rfl | h13 <;> rcases h23 with h23 | h23
  all_goals try subst h23
  all_goals simp [Finset.prod_insert, *]
  all_goals nlinarith [mul_nonneg (mul_nonneg hx1 hx1) hy1, mul_nonneg (mul_nonneg hx1 hx3) hy1,
    mul_nonneg (mul_nonneg hx1 hx2) hy1, mul_nonneg (mul_nonneg hx2 hx3) hy2,
    mul_nonneg (mul_nonneg hx1 hx3) hy3, mul_nonneg (mul_nonneg hx1 hx2) hy2,
    mul_nonneg hx1 hy1, mul_nonneg (mul_nonneg hx1 hx2) hx3, mul_nonneg (mul_nonneg hx2 hx3) hy3,
    mul_nonneg (mul_nonneg hx1 hx3) hy3, mul_nonneg (mul_nonneg hx2 hx2) hy2,
    mul_nonneg (mul_nonneg hx3 hx3) hy3, mul_nonneg (mul_nonneg hx1 hx2) hy3]

private theorem pow_card_triple_le {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (j1 j2 j3 : Fin k) :
    q ^ ({j1, j2, j3} : Finset (Fin k)).card ≤
      (if j1 = j2 then (if j2 = j3 then q else 0) else 0) +
      q ^ 2 * ((if j1 = j2 then 1 else 0) + (if j1 = j3 then 1 else 0) +
        (if j2 = j3 then 1 else 0)) + q ^ 3 := by
  have h2 : 0 ≤ q ^ 2 := by positivity
  have h3 : 0 ≤ q ^ 3 := by positivity
  obtain h12 := eq_or_ne j1 j2
  obtain h13 := eq_or_ne j1 j3
  obtain h23 := eq_or_ne j2 j3
  rcases h12 with rfl | h12 <;> rcases h13 with rfl | h13 <;> rcases h23 with h23 | h23
  all_goals try subst h23
  all_goals simp [Finset.card_insert_of_notMem, *]
  all_goals nlinarith

private theorem sum_triple_le {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hkq : (k : ℝ) * q ≤ 1) :
    ∑ j1 : Fin k, ∑ j2 : Fin k, ∑ j3 : Fin k, q ^ ({j1, j2, j3} : Finset (Fin k)).card ≤ 5 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : q ≤ 1 := by nlinarith
  refine (Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ => Finset.sum_le_sum
    fun j3 _ => pow_card_triple_le hq0 hq1 j1 j2 j3).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp
  have hx0 : 0 ≤ (k : ℝ) * q := by positivity
  have e : (k : ℝ) * q + q ^ 2 * (k * k + k * k + k * k) + k * (k * (k * q ^ 3)) =
      (k * q) + 3 * (k * q) ^ 2 + (k * q) ^ 3 := by ring
  rw [e]
  have h2 : ((k : ℝ) * q) ^ 2 ≤ 1 := pow_le_one₀ hx0 hkq
  have h3 : ((k : ℝ) * q) ^ 3 ≤ 1 := pow_le_one₀ hx0 hkq
  linarith

/-- **The cubic moment of a resampled count**: for `0 ≤ a ≤ 1` on `Fin n` with
`k Σ_x a(x) ≤ n`, the average over the `n^k` maps `I : Fin k → Fin n` of `(Σ_j a(I j))³` is at
most `5`. -/
private theorem sum_sum_pow_three_le {n k : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha0 : ∀ x, 0 ≤ a x)
    (ha1 : ∀ x, a x ≤ 1) (hk : (k : ℝ) * ∑ x, a x ≤ n) :
    ∑ I : Fin k → Fin n, (∑ j, a (I j)) ^ 3 ≤ 5 * (n : ℝ) ^ k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := (∑ x, a x) / n with hq
  have hq0 : 0 ≤ q := div_nonneg (Finset.sum_nonneg fun x _ => ha0 x) hn'.le
  have hkq : (k : ℝ) * q ≤ 1 := by
    rw [hq, ← mul_div_assoc, div_le_one hn']
    exact hk
  have hexp : ∀ I : Fin k → Fin n, (∑ j, a (I j)) ^ 3 =
      ∑ j1, ∑ j2, ∑ j3, a (I j1) * (a (I j2) * a (I j3)) := fun I => by
    rw [pow_three]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hpow : ∀ S : Finset (Fin k), (∑ x, a x) ^ S.card * (n : ℝ) ^ (k - S.card) =
      (n : ℝ) ^ k * q ^ S.card := fun S => by
    have hS : S.card ≤ k := by simpa using S.card_le_univ
    have e : (n : ℝ) ^ k = (n : ℝ) ^ S.card * (n : ℝ) ^ (k - S.card) := by
      rw [← pow_add, Nat.add_sub_cancel' hS]
    rw [e, hq, div_pow]
    field_simp
  calc ∑ I : Fin k → Fin n, (∑ j, a (I j)) ^ 3
      ≤ ∑ I : Fin k → Fin n, ∑ j1, ∑ j2, ∑ j3,
          ∏ j ∈ ({j1, j2, j3} : Finset (Fin k)), a (I j) := by
        refine Finset.sum_le_sum fun I _ => ?_
        rw [hexp]
        exact Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ => Finset.sum_le_sum
          fun j3 _ => (mul_assoc _ _ _).symm.le.trans <|
            triple_le_prod (fun j => a (I j)) (fun j => ha0 _) (fun j => ha1 _) j1 j2 j3
    _ = ∑ j1 : Fin k, ∑ j2 : Fin k, ∑ j3 : Fin k,
          (n : ℝ) ^ k * q ^ ({j1, j2, j3} : Finset (Fin k)).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j3 _ => ?_
        rw [sum_prod_comp_eq, hpow]
    _ ≤ 5 * (n : ℝ) ^ k := by
        simp only [← Finset.mul_sum]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (sum_triple_le hq0 hkq) (by positivity)

end WindowCount

section Residue

variable {μ : Measure (ℕ → ℝ)} {m : ℕ}

/-- The residue-class subsequence `k ↦ ω_{(m+1)k + r}`. -/
private def bootResSub (m r : ℕ) (ω : ℕ → ℝ) : ℕ → ℝ := fun k => ω ((m + 1) * k + r)

private theorem measurable_bootResSub (m r : ℕ) : Measurable (bootResSub m r) :=
  measurable_pi_iff.2 fun k => measurable_pi_apply ((m + 1) * k + r)

private theorem measurable_comap_coord_of_mem' {S : Set ℕ} {i : ℕ} (hi : i ∈ S) :
    Measurable[⨆ j ∈ S, MeasurableSpace.comap (fun ω : ℕ → ℝ => ω j) inferInstance]
      fun ω : ℕ → ℝ => ω i :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ S) =>
    MeasurableSpace.comap (fun ω : ℕ → ℝ => ω j) inferInstance) i hi)

/-- Along a residue class the coordinates of a stationary `m`-dependent sequence are
independent with the common marginal: the product formula for cylinder sets. -/
private theorem measure_biInter_bootResSub [IsProbabilityMeasure μ] (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (r : ℕ) (t : ℕ → Set ℝ) (s : Finset ℕ)
    (ht : ∀ k ∈ s, MeasurableSet (t k)) :
    μ (⋂ k ∈ s, {ω : ℕ → ℝ | ω ((m + 1) * k + r) ∈ t k}) =
      ∏ k ∈ s, (μ.map fun ω : ℕ → ℝ => ω 0) (t k) := by
  have hcoord : ∀ j (T : Set ℝ), MeasurableSet T →
      μ {ω : ℕ → ℝ | ω j ∈ T} = (μ.map fun ω : ℕ → ℝ => ω 0) T := fun j T hT => by
    rw [← hs.map_eval j, Measure.map_apply (measurable_pi_apply j) hT]
    rfl
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have hta := ht a (Finset.mem_insert_self _ _)
    have hts : ∀ k ∈ s, MeasurableSet (t k) := fun k hk => ht k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert fun ha => lt_irrefl a (hlt a ha), Finset.set_biInter_insert]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, inter_univ,
        Finset.prod_empty, mul_one]
      exact hcoord _ _ hta
    obtain ⟨b, hb⟩ := hne
    have ha1 : 1 ≤ a := lt_of_le_of_lt (Nat.zero_le b) (hlt b hb)
    set N := (m + 1) * a + r - (m + 1) with hN
    have hNa : N + m + 1 = (m + 1) * a + r := by
      have : m + 1 ≤ (m + 1) * a := Nat.le_mul_of_pos_right _ ha1
      omega
    have hA : MeasurableSet[⨆ j ∈ Iic N, MeasurableSpace.comap (fun ω : ℕ → ℝ => ω j)
        inferInstance] (⋂ k ∈ s, {ω : ℕ → ℝ | ω ((m + 1) * k + r) ∈ t k}) := by
      refine Finset.measurableSet_biInter s fun k hk => ?_
      have hk' : (m + 1) * k + r ∈ Iic N := by
        have hka : k + 1 ≤ a := hlt k hk
        have : (m + 1) * (k + 1) ≤ (m + 1) * a := Nat.mul_le_mul_left _ hka
        simp only [mem_Iic]
        rw [mul_add, mul_one] at this
        omega
      exact measurable_comap_coord_of_mem' hk' (hts k hk)
    have hB : MeasurableSet[⨆ j ∈ Ici (N + m + 1), MeasurableSpace.comap
        (fun ω : ℕ → ℝ => ω j) inferInstance] {ω : ℕ → ℝ | ω ((m + 1) * a + r) ∈ t a} :=
      measurable_comap_coord_of_mem' (show (m + 1) * a + r ∈ Ici (N + m + 1) by
        rw [hNa]; exact mem_Ici.2 le_rfl) hta
    have hind := (Indep_iff _ _ μ).1 (hm N) _ _ hA hB
    rw [inter_comm, hind, ih hts, hcoord _ _ hta, mul_comm]

/-- The residue-class subsequences of a stationary `m`-dependent sequence are i.i.d. -/
private theorem map_bootResSub [IsProbabilityMeasure μ] (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (r : ℕ) :
    μ.map (bootResSub m r) = Measure.infinitePi fun _ : ℕ => μ.map fun ω : ℕ → ℝ => ω 0 := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_bootResSub m r) (MeasurableSet.pi s.countable_toSet
    fun k hk => ht k hk), ← measure_biInter_bootResSub hs hm r t s ht]
  congr 1
  ext ω
  simp [bootResSub]

/-- An infinite product of copies of one law is invariant under injective reindexing of the
coordinates. -/
private theorem map_reindex_infinitePi (P : Measure ℝ) [IsProbabilityMeasure P] {τ : ℕ → ℕ}
    (hτ : Function.Injective τ) :
    (Measure.infinitePi fun _ : ℕ => P).map (fun y : ℕ → ℝ => fun u => y (τ u)) =
      Measure.infinitePi fun _ : ℕ => P := by
  classical
  have hmeas : Measurable fun y : ℕ → ℝ => fun u => y (τ u) :=
    measurable_pi_iff.2 fun u => measurable_pi_apply (τ u)
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hext : ∀ i ∈ s.image τ, MeasurableSet (Function.extend τ t (fun _ => (univ : Set ℝ)) i) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [hτ.extend_apply]
    exact ht j hj
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun k hk => ht k hk)]
  have hset : (fun y : ℕ → ℝ => fun u => y (τ u)) ⁻¹' Set.pi (↑s) t =
      Set.pi ↑(s.image τ) (Function.extend τ t fun _ => univ) := by
    ext y
    simp [hτ.extend_apply]
  rw [hset, Measure.infinitePi_pi (fun _ => P) hext,
    Finset.prod_image fun a _ b _ h => hτ h]
  simp only [hτ.extend_apply]

end Residue

section SubsetModulus

variable (P : Measure ℝ) (𝓕 : Set (ℝ → ℝ)) (δ : ℝ)

/-- The modulus `sup {|Σ_{i ∈ S} (h(yᵢ) − Ph)| : h = f − g, f, g ∈ 𝓕, Var_P(f − g) < δ}` of the
partial sum over a finite index set `S`, in `[0, ∞]`. -/
private noncomputable def subMod (S : Finset ℕ) (y : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ f ∈ 𝓕, ⨆ g ∈ 𝓕, ⨆ (_ : Var[f - g; P] < δ),
    ENNReal.ofReal |∑ i ∈ S, ((f - g) (y i) - ∫ x, (f - g) x ∂P)|

private theorem ofReal_le_subMod {S : Finset ℕ} {y : ℕ → ℝ} {f g : ℝ → ℝ} (hf : f ∈ 𝓕)
    (hg : g ∈ 𝓕) (hv : Var[f - g; P] < δ) :
    ENNReal.ofReal |∑ i ∈ S, ((f - g) (y i) - ∫ x, (f - g) x ∂P)| ≤ subMod P 𝓕 δ S y :=
  le_iSup₂_of_le f hf <| le_iSup₂_of_le g hg <| le_iSup_of_le hv le_rfl

/-- An injective reindexing of `ℕ` carrying `{0, …, |S| − 1}` onto a finite set `S`. -/
private theorem exists_reindex (S : Finset ℕ) :
    ∃ τ : ℕ → ℕ, Function.Injective τ ∧ (Finset.range S.card).image τ = S := by
  classical
  set c := S.card
  let τ : ℕ → ℕ := fun u =>
    if h : u < c then (S.equivFin.symm ⟨u, h⟩ : ℕ) else S.sup id + 1 + u
  have hmem : ∀ u (h : u < c), τ u ∈ S := fun u h => by
    simp only [τ, h, ↓reduceDIte]
    exact (S.equivFin.symm ⟨u, h⟩).2
  have hle : ∀ i ∈ S, i ≤ S.sup id := fun i hi => Finset.le_sup (f := id) hi
  refine ⟨τ, fun u v huv => ?_, ?_⟩
  · by_cases hu : u < c <;> by_cases hv : v < c
    · have := huv
      simp only [τ, hu, hv, ↓reduceDIte] at this
      have h2 := S.equivFin.symm.injective (Subtype.ext this)
      simpa using h2
    · have h1 := hle _ (hmem u hu)
      have e : τ u = S.sup id + 1 + v := by
        rw [huv]; simp only [τ, hv, ↓reduceDIte]
      omega
    · have h1 := hle _ (hmem v hv)
      have e : τ v = S.sup id + 1 + u := by
        rw [← huv]; simp only [τ, hu, ↓reduceDIte]
      omega
    · simp only [τ, hu, hv, ↓reduceDIte] at huv
      omega
  · ext i
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hmem u hu
    · intro hi
      have hlt : ((S.equivFin ⟨i, hi⟩ : Fin S.card) : ℕ) < c := (S.equivFin ⟨i, hi⟩).2
      refine ⟨S.equivFin ⟨i, hi⟩, hlt, ?_⟩
      simp only [τ, hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

variable [IsProbabilityMeasure P]

/-- By exchangeability of an i.i.d. sequence, the outer mean of the modulus over any finite
index set `S` is at most that over the first `|S|` coordinates. -/
private theorem outerLIntegral_subMod_le_range (S : Finset ℕ) :
    outerLIntegral (canonLaw P) (subMod P 𝓕 δ S) ≤
      outerLIntegral (canonLaw P) (subMod P 𝓕 δ (Finset.range S.card)) := by
  obtain ⟨τ, hτ, himg⟩ := exists_reindex S
  have hmeas : Measurable fun y : ℕ → ℝ => fun u => y (τ u) :=
    measurable_pi_iff.2 fun u => measurable_pi_apply (τ u)
  have heq : subMod P 𝓕 δ S =
      subMod P 𝓕 δ (Finset.range S.card) ∘ fun y : ℕ → ℝ => fun u => y (τ u) := by
    funext y
    simp only [subMod, Function.comp_apply]
    conv_lhs => rw [← himg]
    simp only [Finset.sum_image fun a _ b _ h => hτ h]
  rw [heq]
  refine (outerLIntegral_comp_le hmeas _).trans ?_
  rw [canonLaw, map_reindex_infinitePi P hτ]

omit [IsProbabilityMeasure P] in
/-- The modulus over the first `c` coordinates is `√c` times the modulus of the normalized
empirical process. -/
private theorem subMod_range_le (c : ℕ) (y : ℕ → ℝ) :
    subMod P 𝓕 δ (Finset.range c) y ≤
      ENNReal.ofReal (Real.sqrt c) *
        varianceModulus P 𝓕 δ (fun i : Fin c => canonSample i y) := by
  refine iSup₂_le fun f hf => iSup₂_le fun g hg => iSup_le fun hv => ?_
  have hv' : ENNReal.ofReal |empProc P (f - g) (fun i : Fin c => canonSample i y)| ≤
      varianceModulus P 𝓕 δ (fun i : Fin c => canonSample i y) :=
    le_iSup₂_of_le f hf <| le_iSup₂_of_le g hg <| le_iSup_of_le hv le_rfl
  refine le_trans ?_ (mul_le_mul' le_rfl hv')
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), empProc, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 (by exact_mod_cast hc)).ne', one_mul]
  show _ ≤ ENNReal.ofReal |∑ i : Fin c, ((f - g) (y i) - ∫ x, (f - g) x ∂P)|
  rw [Fin.sum_univ_eq_sum_range (fun i => (f - g) (y i) - ∫ x, (f - g) x ∂P)]

omit [IsProbabilityMeasure P] in
/-- The crude bound of the modulus by the envelope. -/
private theorem subMod_le_envelope {G : ℝ → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (S : Finset ℕ) (y : ℕ → ℝ) :
    subMod P 𝓕 δ S y ≤ ∑ i ∈ S, ENNReal.ofReal (2 * G (y i) + 2 * ∫ x, G x ∂P) := by
  refine iSup₂_le fun f hf => iSup₂_le fun g hg => iSup_le fun _ => ?_
  have hpt : ∀ z, |(f - g) z| ≤ 2 * G z := fun z => by
    simp only [Pi.sub_apply]
    have h1 := hG f hf z
    have h2 := hG g hg z
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hint : |∫ x, (f - g) x ∂P| ≤ 2 * ∫ x, G x ∂P := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
      (hGi.const_mul 2) (Eventually.of_forall hpt)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by
    have := (abs_nonneg _).trans (hpt (y i)); linarith [(abs_nonneg _).trans hint]]
  refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_))
  exact (abs_sub _ _).trans (add_le_add (hpt _) hint)

end SubsetModulus

section Thinning

/-- The outer integral is subadditive over finite sums. -/
private theorem outerLIntegral_finsetSum_le' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) (T : ι → Ω → ℝ≥0∞) :
    outerLIntegral μ (fun ω => ∑ i ∈ s, T i ω) ≤ ∑ i ∈ s, outerLIntegral μ (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (outerLIntegral_le_lintegral measurable_const fun _ => le_rfl).trans (by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (outerLIntegral_add_le _ _).trans (add_le_add le_rfl ih)

/-- The residue-class pieces `{j : (m+1) j + r ∈ S}` of a finite index set. -/
private def resPart (m r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S.filter fun i => i % (m + 1) = r).image fun i => i / (m + 1)

private theorem card_resPart_le (m r : ℕ) (S : Finset ℕ) : (resPart m r S).card ≤ S.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

private theorem sum_resPart (m r : ℕ) (S : Finset ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ resPart m r S, F ((m + 1) * j + r) =
      ∑ i ∈ S.filter (fun i => i % (m + 1) = r), F i := by
  unfold resPart
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_filter] at hi
    congr 1
    conv_rhs => rw [← Nat.div_add_mod i (m + 1), hi.2]
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    rw [← Nat.div_add_mod a (m + 1), ← Nat.div_add_mod b (m + 1), ha.2, hb.2]
    simp only at hab
    rw [hab]

variable (P : Measure ℝ) (𝓕 : Set (ℝ → ℝ)) (δ : ℝ)

/-- The partial-sum modulus splits over the residue classes mod `m + 1`. -/
private theorem subMod_le_sum_resPart (m : ℕ) (S : Finset ℕ) (ω : ℕ → ℝ) :
    subMod P 𝓕 δ S ω ≤ ∑ r ∈ Finset.range (m + 1),
      subMod P 𝓕 δ (resPart m r S) (bootResSub m r ω) := by
  refine iSup₂_le fun f hf => iSup₂_le fun g hg => iSup_le fun hv => ?_
  set F : ℕ → ℝ := fun i => (f - g) (ω i) - ∫ x, (f - g) x ∂P with hF
  have hsplit : ∑ i ∈ S, F i = ∑ r ∈ Finset.range (m + 1),
      ∑ j ∈ resPart m r S, F ((m + 1) * j + r) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => i % (m + 1))
      (t := Finset.range (m + 1)) (fun i _ => Finset.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos m)))]
    exact Finset.sum_congr rfl fun r _ => (sum_resPart m r S F).symm
  calc ENNReal.ofReal |∑ i ∈ S, F i|
      ≤ ENNReal.ofReal (∑ r ∈ Finset.range (m + 1),
          |∑ j ∈ resPart m r S, F ((m + 1) * j + r)|) := by
        rw [hsplit]
        exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ r ∈ Finset.range (m + 1),
          ENNReal.ofReal |∑ j ∈ resPart m r S, F ((m + 1) * j + r)| :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ _ := Finset.sum_le_sum fun r _ => ofReal_le_subMod P 𝓕 δ hf hg hv

variable [IsProbabilityMeasure P]

/-- The i.i.d. bound on the outer mean of the modulus over the first `c` coordinates: `0` for
`c = 0`, `√c ε` beyond the equicontinuity threshold `n₀`, and `4 n₀ PG` below it. -/
private theorem outerLIntegral_subMod_range_le {G : ℝ → ℝ} (hGm : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ε : ℝ}
    (hε : 0 ≤ ε) {n₀ : ℕ}
    (hiid : ∀ c, n₀ ≤ c → outerLIntegral (canonLaw P)
      (fun y => varianceModulus P 𝓕 δ (fun i : Fin c => canonSample i y)) ≤ ENNReal.ofReal ε)
    (c : ℕ) :
    outerLIntegral (canonLaw P) (subMod P 𝓕 δ (Finset.range c)) ≤
      ENNReal.ofReal (ε * Real.sqrt c + if c = 0 then 0 else 4 * n₀ * ∫ x, G x ∂P) := by
  have hPG : 0 ≤ ∫ x, G x ∂P := integral_nonneg hG0
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have h0 : subMod P 𝓕 δ (Finset.range 0) = fun _ => 0 := by
      funext y; simp [subMod]
    rw [h0]
    exact (outerLIntegral_le_lintegral measurable_const fun _ => le_rfl).trans (by simp)
  have hc0 : c ≠ 0 := hc.ne'
  simp only [hc0, ↓reduceIte]
  by_cases hcn : n₀ ≤ c
  · calc outerLIntegral (canonLaw P) (subMod P 𝓕 δ (Finset.range c))
        ≤ outerLIntegral (canonLaw P) (fun y => ENNReal.ofReal (Real.sqrt c) *
            varianceModulus P 𝓕 δ (fun i : Fin c => canonSample i y)) :=
          outerLIntegral_mono fun y => subMod_range_le P 𝓕 δ c y
      _ ≤ ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal ε :=
          (outerLIntegral_const_mul_le _ _).trans (mul_le_mul' le_rfl (hiid c hcn))
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [Real.sqrt_nonneg (c : ℝ)]
  · have hmeas : Measurable fun y : ℕ → ℝ => ∑ i ∈ Finset.range c,
        ENNReal.ofReal (2 * G (y i) + 2 * ∫ x, G x ∂P) :=
      Finset.measurable_sum _ fun i _ => ENNReal.measurable_ofReal.comp
        (((hGm.comp (measurable_pi_apply i)).const_mul 2).add measurable_const)
    have hint : ∀ i, ∫⁻ y, ENNReal.ofReal (2 * G (y i) + 2 * ∫ x, G x ∂P) ∂(canonLaw P) =
        ENNReal.ofReal (4 * ∫ x, G x ∂P) := fun i => by
      have hm : Measurable fun x : ℝ => ENNReal.ofReal (2 * G x + 2 * ∫ x, G x ∂P) :=
        ENNReal.measurable_ofReal.comp ((hGm.const_mul 2).add measurable_const)
      have := lintegral_map hm (measurable_canonSample (𝒳 := ℝ) i) (μ := canonLaw P)
      rw [map_canonSample] at this
      have key : ∫⁻ x, ENNReal.ofReal (2 * G x + 2 * ∫ x, G x ∂P) ∂P =
          ENNReal.ofReal (∫ x, (2 * G x + 2 * ∫ x, G x ∂P) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (f := fun x => 2 * G x + 2 * ∫ x, G x ∂P)
          ((hGi.const_mul 2).add (integrable_const _))
          (Eventually.of_forall fun x => by have := hG0 x; positivity)).symm
      rw [show (fun y : ℕ → ℝ => ENNReal.ofReal (2 * G (y i) + 2 * ∫ x, G x ∂P)) =
        fun y => (fun x : ℝ => ENNReal.ofReal (2 * G x + 2 * ∫ x, G x ∂P))
          (canonSample i y) from rfl, ← this, key,
        integral_add (hGi.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const]
      congr 1
      simp only [probReal_univ, smul_eq_mul]
      ring
    calc outerLIntegral (canonLaw P) (subMod P 𝓕 δ (Finset.range c))
        ≤ ∫⁻ y, ∑ i ∈ Finset.range c, ENNReal.ofReal (2 * G (y i) + 2 * ∫ x, G x ∂P)
            ∂(canonLaw P) :=
          outerLIntegral_le_lintegral hmeas fun y => subMod_le_envelope P 𝓕 δ hGi hG _ y
      _ = c * ENNReal.ofReal (4 * ∫ x, G x ∂P) := by
          rw [lintegral_finsetSum]
          · simp only [hint, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · intro i _
            exact ENNReal.measurable_ofReal.comp
              (((hGm.comp (measurable_pi_apply i)).const_mul 2).add measurable_const)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : (c : ℝ) ≤ n₀ := by exact_mod_cast (not_le.1 hcn).le
          nlinarith [Real.sqrt_nonneg (c : ℝ), mul_nonneg hε (Real.sqrt_nonneg (c : ℝ))]

/-- **The outer mean of the partial-sum modulus for stationary `m`-dependent data**: thinning
into the `m + 1` residue classes (each i.i.d. with law `P`), exchangeability, and the i.i.d.
bound. -/
private theorem outerLIntegral_subMod_le_of_mDep {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    {m : ℕ} (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hP : (μ.map fun ω : ℕ → ℝ => ω 0) = P) {G : ℝ → ℝ} (hGm : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ε : ℝ}
    (hε : 0 ≤ ε) {n₀ : ℕ}
    (hiid : ∀ c, n₀ ≤ c → outerLIntegral (canonLaw P)
      (fun y => varianceModulus P 𝓕 δ (fun i : Fin c => canonSample i y)) ≤ ENNReal.ofReal ε)
    (S : Finset ℕ) :
    outerLIntegral μ (subMod P 𝓕 δ S) ≤
      (m + 1) * ENNReal.ofReal (ε * Real.sqrt S.card +
        if S.card = 0 then 0 else 4 * n₀ * ∫ x, G x ∂P) := by
  have hPG : 0 ≤ ∫ x, G x ∂P := integral_nonneg hG0
  have hmono : ∀ r, ENNReal.ofReal (ε * Real.sqrt (resPart m r S).card +
      if (resPart m r S).card = 0 then 0 else 4 * n₀ * ∫ x, G x ∂P) ≤
      ENNReal.ofReal (ε * Real.sqrt S.card +
        if S.card = 0 then 0 else 4 * n₀ * ∫ x, G x ∂P) := fun r => by
    have hc := card_resPart_le m r S
    refine ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hc)) hε) ?_)
    by_cases h0 : (resPart m r S).card = 0
    · simp only [h0, ↓reduceIte]
      split_ifs <;> positivity
    · have : S.card ≠ 0 := by omega
      simp [h0, this]
  calc outerLIntegral μ (subMod P 𝓕 δ S)
      ≤ outerLIntegral μ (fun ω => ∑ r ∈ Finset.range (m + 1),
          subMod P 𝓕 δ (resPart m r S) (bootResSub m r ω)) :=
        outerLIntegral_mono fun ω => subMod_le_sum_resPart P 𝓕 δ m S ω
    _ ≤ ∑ r ∈ Finset.range (m + 1),
          outerLIntegral μ (subMod P 𝓕 δ (resPart m r S) ∘ bootResSub m r) :=
        outerLIntegral_finsetSum_le' _ _
    _ ≤ ∑ r ∈ Finset.range (m + 1),
          outerLIntegral (canonLaw P) (subMod P 𝓕 δ (resPart m r S)) := by
        refine Finset.sum_le_sum fun r _ => (outerLIntegral_comp_le
          (measurable_bootResSub m r) _).trans_eq ?_
        rw [map_bootResSub hs hm r, hP]
    _ ≤ ∑ _r ∈ Finset.range (m + 1), ENNReal.ofReal (ε * Real.sqrt S.card +
          if S.card = 0 then 0 else 4 * n₀ * ∫ x, G x ∂P) := by
        refine Finset.sum_le_sum fun r _ => ((outerLIntegral_subMod_le_range P 𝓕 δ _).trans
          (outerLIntegral_subMod_range_le P 𝓕 δ hGm hG0 hGi hG hε hiid _)).trans (hmono r)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl

end Thinning

section BlockAlgebra

/-- The number of times the index `i` is drawn by the circular block bootstrap with start points
`I` and block length `ℓ`: `Dᵢ = Σ_j #{r < ℓ : (I_j + r) mod n = i}`. -/
private def winCount {n k : ℕ} (ℓ : ℕ) (I : Fin k → Fin n) (i : ℕ) : ℕ :=
  ∑ j, winHit n ℓ i (I j)

private theorem winCount_le {n k ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Fin k → Fin n) (i : ℕ) :
    winCount ℓ I i ≤ k := by
  unfold winCount
  calc ∑ j, winHit n ℓ i (I j) ≤ ∑ _j : Fin k, 1 :=
        Finset.sum_le_sum fun j _ => winHit_le_one hℓ _ _
    _ = k := by simp

private theorem sum_winCount {n k : ℕ} (hn : 0 < n) (ℓ : ℕ) (I : Fin k → Fin n) :
    ∑ i ∈ Finset.range n, winCount ℓ I i = k * ℓ := by
  unfold winCount
  rw [Finset.sum_comm]
  simp [sum_range_winHit hn]

/-- The resampled values of the circular block bootstrap, summed, are the sums of the drawn
blocks. -/
private theorem sum_circBlockSample_eq' (n ℓ k : ℕ) (g : ℝ → ℝ) (ω : ℕ → ℝ)
    (I : Fin k → Fin n) :
    ∑ q : Fin (k * ℓ), g (circBlockSample n ℓ k ω I q) =
      ∑ j : Fin k, circBlockSum n ℓ g ω (I j) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [circBlockSum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [circBlockSum, Finset.sum_range (fun r => g (ω (((I j : ℕ) + r) % n)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hlt : ((finProdFinEquiv (j, r) : Fin (k * ℓ)) : ℕ) < k * ℓ := (finProdFinEquiv (j, r)).2
  have hv : ((finProdFinEquiv (j, r) : Fin (k * ℓ)) : ℕ) = r + ℓ * j :=
    finProdFinEquiv_apply_val _
  have h1 : ((r : ℕ) + ℓ * j) / ℓ = j := by
    rw [Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt r.2, zero_add]
  have h2 : ((r : ℕ) + ℓ * j) % ℓ = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  have key : ∀ (q : ℕ) (hq' : q / ℓ < k), q = r + ℓ * j →
      ω (((I ⟨q / ℓ, hq'⟩ : ℕ) + q % ℓ) % n) = ω (((I j : ℕ) + r) % n) := by
    rintro q hq' rfl
    have : I ⟨((r : ℕ) + ℓ * j) / ℓ, hq'⟩ = I j := congrArg I (Fin.ext h1)
    rw [this, h2]
  simp only [circBlockSample, hlt, ↓reduceDIte]
  exact congrArg g (key _ _ hv)

private theorem circBlockSum_eq_sum_winHit {n : ℕ} (hn : 0 < n) (ℓ : ℕ) (g : ℝ → ℝ)
    (ω : ℕ → ℝ) (s : ℕ) :
    circBlockSum n ℓ g ω s = ∑ i ∈ Finset.range n, (winHit n ℓ i s : ℝ) * g (ω i) := by
  unfold circBlockSum winHit
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => (s + r) % n) (t := Finset.range n)
    (fun r _ => Finset.mem_range.2 (Nat.mod_lt _ hn))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The sum of the resampled values is `Σ_{i<n} Dᵢ g(ωᵢ)`. -/
private theorem sum_circBlockSample_eq_winCount {n : ℕ} (hn : 0 < n) (ℓ k : ℕ) (g : ℝ → ℝ)
    (ω : ℕ → ℝ) (I : Fin k → Fin n) :
    ∑ q : Fin (k * ℓ), g (circBlockSample n ℓ k ω I q) =
      ∑ i ∈ Finset.range n, (winCount ℓ I i : ℝ) * g (ω i) := by
  rw [sum_circBlockSample_eq']
  simp_rw [circBlockSum_eq_sum_winHit hn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [winCount, Finset.sum_mul]

/-- The layer-cake identity `Σᵢ Dᵢ zᵢ = Σ_{a<k} Σ_{i : a < Dᵢ} zᵢ` for counts `Dᵢ ≤ k`. -/
private theorem sum_mul_eq_sum_filter {n k : ℕ} (D : ℕ → ℕ) (hD : ∀ i, D i ≤ k) (z : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (D i : ℝ) * z i =
      ∑ a ∈ Finset.range k, ∑ i ∈ (Finset.range n).filter (fun i => a < D i), z i := by
  have hD' : ∀ i, (D i : ℝ) = ∑ a ∈ Finset.range k, if a < D i then (1 : ℝ) else 0 := by
    intro i
    rw [Finset.sum_boole]
    congr 1
    have : (Finset.range k).filter (fun a => a < D i) = Finset.range (D i) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      have := hD i
      omega
    rw [this, Finset.card_range]
  simp_rw [hD', Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

variable {P : Measure ℝ} {φ G : ℝ → ℝ}

/-- **The increments of the class-indexed block bootstrap process.** For `0 < ℓ ≤ n`,
`kₙ = ⌊n/ℓ⌋` and `h = f_s − f_t` with `Var_P(h) < δ`, the increment `V*ₙ(s) − V*ₙ(t)` is
`n^{-1/2} Σ_{i<n} (Dᵢ − 1)(h(ωᵢ) − Ph) + n^{-1/2} (kℓ − n) Ph`, which is bounded by the partial-sum
moduli of the layers `{i : a < Dᵢ}` and the offset `n^{-1/2} ℓ · 2PG`. -/
private theorem ofReal_abs_circBlockBootProcFun_sub_le (hGi : Integrable G P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {δ : ℝ} {n ℓ : ℕ} (hn : 0 < n)
    (hℓ1 : 0 < ℓ) (hℓ : ℓ ≤ n) (ω : ℕ → ℝ) (I : Fin (n / ℓ) → Fin n) {s t : ℝ}
    (hst : Var[weightedIndicator φ s - weightedIndicator φ t; P] < δ) :
    ENNReal.ofReal |circBlockBootProcFun φ n ℓ (n / ℓ) ω I s -
        circBlockBootProcFun φ n ℓ (n / ℓ) ω I t| ≤
      ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (subMod P (weightedIndicatorClass φ) δ (Finset.range n) ω +
          ∑ a ∈ Finset.range (n / ℓ), subMod P (weightedIndicatorClass φ) δ
            ((Finset.range n).filter fun i => a < winCount ℓ I i) ω) +
      ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ * (2 * ∫ x, G x ∂P)) := by
  set h : ℝ → ℝ := weightedIndicator φ s - weightedIndicator φ t with hh
  set c : ℝ := ∫ x, h x ∂P with hc
  set z : ℕ → ℝ := fun i => h (ω i) - c with hz
  set D : ℕ → ℕ := winCount ℓ I with hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  -- the increment as a weighted sum
  have hdiff : circBlockBootProcFun φ n ℓ (n / ℓ) ω I s - circBlockBootProcFun φ n ℓ (n / ℓ) ω I t =
      (Real.sqrt n)⁻¹ * ((∑ a ∈ Finset.range (n / ℓ),
        ∑ i ∈ (Finset.range n).filter (fun i => a < D i), z i) -
        ∑ i ∈ Finset.range n, z i + (((n / ℓ) * ℓ : ℕ) - (n : ℝ)) * c) := by
    have h1 : ∑ q : Fin ((n / ℓ) * ℓ), h (circBlockSample n ℓ (n / ℓ) ω I q) =
        ∑ i ∈ Finset.range n, (D i : ℝ) * h (ω i) :=
      sum_circBlockSample_eq_winCount hn ℓ (n / ℓ) h ω I
    have h2 : ∑ i : Fin n, h (ω i) = ∑ i ∈ Finset.range n, h (ω i) :=
      Fin.sum_univ_eq_sum_range (fun i => h (ω i)) n
    have h3 : ∑ i ∈ Finset.range n, (D i : ℝ) * h (ω i) =
        ∑ a ∈ Finset.range (n / ℓ), ∑ i ∈ (Finset.range n).filter (fun i => a < D i), z i +
          (((n / ℓ) * ℓ : ℕ) : ℝ) * c := by
      have hDk : ∀ i, D i ≤ (n / ℓ) := fun i => winCount_le hℓ I i
      have e1 : ∑ i ∈ Finset.range n, (D i : ℝ) * h (ω i) =
          ∑ i ∈ Finset.range n, (D i : ℝ) * z i + (∑ i ∈ Finset.range n, (D i : ℝ)) * c := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hz]
        ring
      rw [e1, sum_mul_eq_sum_filter D hDk z]
      congr 2
      rw [← sum_winCount hn ℓ I]
      push_cast
      rfl
    have h4 : ∑ i ∈ Finset.range n, h (ω i) = ∑ i ∈ Finset.range n, z i + n * c := by
      simp only [hz, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hsum : ∀ (p : ℕ) (a : ℕ → ℝ), ∑ i : Fin p, weightedIndicator φ s (a i) -
        ∑ i : Fin p, weightedIndicator φ t (a i) = ∑ i : Fin p, h (a i) := fun p a => by
      rw [← Finset.sum_sub_distrib]
      rfl
    have hsqn : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
      have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
      rw [show ((n : ℝ))⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ by rw [← mul_inv, hs],
        ← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]
    unfold circBlockBootProcFun
    have hsum2 := hsum n (fun i => ω i)
    have hsum1 := hsum ((n / ℓ) * ℓ) (circBlockSample n ℓ (n / ℓ) ω I)
    calc Real.sqrt n * ((n : ℝ)⁻¹ * ∑ m : Fin ((n / ℓ) * ℓ),
          weightedIndicator φ s (circBlockSample n ℓ (n / ℓ) ω I m) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, weightedIndicator φ s (ω i)) -
        Real.sqrt n * ((n : ℝ)⁻¹ * ∑ m : Fin ((n / ℓ) * ℓ),
          weightedIndicator φ t (circBlockSample n ℓ (n / ℓ) ω I m) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, weightedIndicator φ t (ω i))
        = Real.sqrt n * (n : ℝ)⁻¹ * (∑ m : Fin ((n / ℓ) * ℓ),
            h (circBlockSample n ℓ (n / ℓ) ω I m) -
            ∑ i : Fin n, h (ω i)) := by
          rw [← hsum1, ← hsum2]
          ring
      _ = _ := by
          rw [hsqn, h1, h2, h3, h4]
          ring
  -- the bounds on the offset
  have hcbd : |c| ≤ 2 * ∫ x, G x ∂P := by
    have hpt : ∀ x, |h x| ≤ 2 * G x := fun x => by
      simp only [hh, Pi.sub_apply]
      have h1 := hG s x
      have h2 := hG t x
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
      (hGi.const_mul 2) (Eventually.of_forall hpt)
  have hkl : |(((n / ℓ) * ℓ : ℕ) : ℝ) - n| ≤ ℓ := by
    have e := Nat.div_add_mod n ℓ
    have hm := Nat.mod_lt n hℓ1
    have e' : (((n / ℓ) * ℓ : ℕ) : ℝ) - n = -((n % ℓ : ℕ) : ℝ) := by
      have : (n : ℝ) = ((ℓ * (n / ℓ) + n % ℓ : ℕ) : ℝ) := by rw [e]
      rw [this]
      push_cast
      ring
    rw [e', abs_neg, Nat.abs_cast]
    exact_mod_cast hm.le
  have hoff : |(((n / ℓ) * ℓ : ℕ) : ℝ) - n| * |c| ≤ ℓ * (2 * ∫ x, G x ∂P) :=
    mul_le_mul hkl hcbd (abs_nonneg _) (Nat.cast_nonneg _)
  -- assemble
  have hmem : ∀ u, weightedIndicator φ u ∈ weightedIndicatorClass φ := fun u => ⟨u, rfl⟩
  have hsub : ∀ S : Finset ℕ, ENNReal.ofReal |∑ i ∈ S, z i| ≤
      subMod P (weightedIndicatorClass φ) δ S ω := fun S =>
    ofReal_le_subMod P _ δ (hmem s) (hmem t) hst
  have hreal : |circBlockBootProcFun φ n ℓ (n / ℓ) ω I s -
      circBlockBootProcFun φ n ℓ (n / ℓ) ω I t| ≤
      (Real.sqrt n)⁻¹ * (|∑ i ∈ Finset.range n, z i| + ∑ a ∈ Finset.range (n / ℓ),
        |∑ i ∈ (Finset.range n).filter (fun i => a < D i), z i|) +
      (Real.sqrt n)⁻¹ * ℓ * (2 * ∫ x, G x ∂P) := by
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 hsq), mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hsq).le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have e1 := abs_sub (∑ a ∈ Finset.range (n / ℓ),
      ∑ i ∈ (Finset.range n).filter (fun i => a < D i), z i) (∑ i ∈ Finset.range n, z i)
    have e2 := Finset.abs_sum_le_sum_abs
      (fun a => ∑ i ∈ (Finset.range n).filter (fun i => a < D i), z i) (Finset.range (n / ℓ))
    linarith
  calc ENNReal.ofReal |circBlockBootProcFun φ n ℓ (n / ℓ) ω I s -
        circBlockBootProcFun φ n ℓ (n / ℓ) ω I t|
      ≤ ENNReal.ofReal ((Real.sqrt n)⁻¹ * (|∑ i ∈ Finset.range n, z i| +
          ∑ a ∈ Finset.range (n / ℓ), |∑ i ∈ (Finset.range n).filter (fun i => a < D i), z i|) +
          (Real.sqrt n)⁻¹ * ℓ * (2 * ∫ x, G x ∂P)) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (ENNReal.ofReal |∑ i ∈ Finset.range n, z i| +
          ∑ a ∈ Finset.range (n / ℓ),
            ENNReal.ofReal |∑ i ∈ (Finset.range n).filter (fun i => a < D i), z i|) +
          ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ * (2 * ∫ x, G x ∂P)) := by
        refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ le_rfl)
        rw [ENNReal.ofReal_mul (inv_pos.2 hsq).le, ENNReal.ofReal_add (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    _ ≤ _ := by
        gcongr with a
        all_goals exact hsub _

/-- **The oscillation of the block bootstrap process** for any semimetric `ρ` with
`ρ(s, t) < δ ⇒ Var_P(f_s − f_t) < δ` is bounded by the same quantity. -/
private theorem ofReal_min_oscSup_circBlockBootProc_le (hφ : Measurable φ) (hGi : Integrable G P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {δ : ℝ} {ρ : ℝ → ℝ → ℝ}
    (hρ : ∀ s t, ρ s t < δ → Var[weightedIndicator φ s - weightedIndicator φ t; P] < δ)
    {n ℓ : ℕ} (hn : 0 < n) (hℓ1 : 0 < ℓ) (hℓ : ℓ ≤ n) (ω : ℕ → ℝ)
    (I : Fin (n / ℓ) → Fin n) :
    ENNReal.ofReal (min 2 (oscSup ρ δ (circBlockBootProc φ n ℓ (n / ℓ) ω I : LInf ℝ))) ≤
      ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (subMod P (weightedIndicatorClass φ) δ (Finset.range n) ω +
          ∑ a ∈ Finset.range (n / ℓ), subMod P (weightedIndicatorClass φ) δ
            ((Finset.range n).filter fun i => a < winCount ℓ I i) ω) +
      ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ * (2 * ∫ x, G x ∂P)) := by
  set U := ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (subMod P (weightedIndicatorClass φ) δ (Finset.range n) ω +
          ∑ a ∈ Finset.range (n / ℓ), subMod P (weightedIndicatorClass φ) δ
            ((Finset.range n).filter fun i => a < winCount ℓ I i) ω) +
      ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ * (2 * ∫ x, G x ∂P)) with hU
  by_cases htop : U = ⊤
  · rw [htop]; exact le_top
  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine Real.iSup_le (fun p => ?_) ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_iff_le_toReal htop]
  have e : ∀ u, (circBlockBootProc φ n ℓ (n / ℓ) ω I : LInf ℝ) u =
      circBlockBootProcFun φ n ℓ (n / ℓ) ω I u := fun u => by
    rw [← boundedMeasurableEval_apply, boundedMeasurableEval_circBlockBootProc hφ hG]
  rw [e, e]
  exact ofReal_abs_circBlockBootProcFun_sub_le hGi hG hn hℓ1 hℓ ω I (hρ _ _ p.2)

end BlockAlgebra

section CountBounds

private theorem sum_range_succ_sq_le (D : ℕ) :
    ∑ a ∈ Finset.range D, ((a : ℝ) + 1) ^ 2 ≤ (D : ℝ) ^ 3 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [sq_nonneg (D : ℝ), (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

/-- `Σ_{a<k} (a + 1)² #{i < n : a < Dᵢ} ≤ Σ_{i<n} Dᵢ³`. -/
private theorem sum_sq_mul_card_le (k n : ℕ) (D : ℕ → ℕ) :
    ∑ a ∈ Finset.range k, ((a : ℝ) + 1) ^ 2 *
        (((Finset.range n).filter fun i => a < D i).card : ℝ) ≤
      ∑ i ∈ Finset.range n, (D i : ℝ) ^ 3 := by
  have e : ∀ a, (((Finset.range n).filter fun i => a < D i).card : ℝ) =
      ∑ i ∈ Finset.range n, if a < D i then (1 : ℝ) else 0 := fun a => by
    rw [Finset.sum_boole]
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ a ∈ Finset.range k, ((a : ℝ) + 1) ^ 2 * (if a < D i then (1 : ℝ) else 0)
      = ∑ a ∈ (Finset.range k).filter (fun a => a < D i), ((a : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Finset.range (D i), ((a : ℝ) + 1) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => by positivity
        exact Finset.mem_range.2 (Finset.mem_filter.1 ha).2
    _ ≤ (D i : ℝ) ^ 3 := sum_range_succ_sq_le _

private theorem sum_inv_succ_sq_le (k : ℕ) :
    ∑ a ∈ Finset.range k, (((a : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (k + 1)
  have e : ∑ a ∈ Finset.range k, (((a : ℝ) + 1) ^ 2)⁻¹ =
      ∑ i ∈ Finset.Ioo 0 (k + 1), ((i : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_nbij' (fun a => a + 1) (fun i => i - 1) (fun a ha => ?_) (fun i hi => ?_)
      (fun a _ => Nat.add_sub_cancel a 1) (fun i hi => ?_) (fun a _ => by push_cast; ring)
    · simp only [Finset.mem_range] at ha; simp only [Finset.mem_Ioo]; omega
    · simp only [Finset.mem_Ioo] at hi; simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_Ioo] at hi; omega
  rw [e]
  simpa using h

/-- **Cauchy–Schwarz for the layer sizes**: if `Σ_{a<k} (a + 1)² Cₐ ≤ Q`, then
`Σ_{a<k} √Cₐ ≤ √2 √Q`. -/
private theorem sum_sqrt_le_of_sum_sq_mul_le {k : ℕ} (C : ℕ → ℝ) (hC : ∀ a, 0 ≤ C a) {Q : ℝ}
    (hQ : ∑ a ∈ Finset.range k, ((a : ℝ) + 1) ^ 2 * C a ≤ Q) :
    ∑ a ∈ Finset.range k, Real.sqrt (C a) ≤ Real.sqrt 2 * Real.sqrt Q := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range k)
    (fun a => ((a : ℝ) + 1) * Real.sqrt (C a)) (fun a => (((a : ℝ) + 1))⁻¹)
  have e1 : ∀ a ∈ Finset.range k, ((a : ℝ) + 1) * Real.sqrt (C a) * ((a : ℝ) + 1)⁻¹ =
      Real.sqrt (C a) := fun a _ => by
    have : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have e2 : ∀ a ∈ Finset.range k, (((a : ℝ) + 1) * Real.sqrt (C a)) ^ 2 =
      ((a : ℝ) + 1) ^ 2 * C a := fun a _ => by
    rw [mul_pow, Real.sq_sqrt (hC a)]
  have e3 : ∀ a ∈ Finset.range k, (((a : ℝ) + 1)⁻¹) ^ 2 = (((a : ℝ) + 1) ^ 2)⁻¹ :=
    fun a _ => inv_pow _ _
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  calc _ ≤ _ := h
    _ ≤ Real.sqrt Q * Real.sqrt 2 :=
        mul_le_mul (Real.sqrt_le_sqrt hQ) (Real.sqrt_le_sqrt (sum_inv_succ_sq_le k))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

/-- **The number of nonempty layers**: if `Σ_{a<k} (a + 1)² Cₐ ≤ Q` with integer `Cₐ ≥ 0`, then
for every `A`, `#{a < k : Cₐ ≠ 0} ≤ A + Q/(A + 1)²`. -/
private theorem sum_ite_ne_zero_le {k : ℕ} (C : ℕ → ℕ) {Q : ℝ}
    (hQ : ∑ a ∈ Finset.range k, ((a : ℝ) + 1) ^ 2 * (C a : ℝ) ≤ Q) (A : ℕ) :
    ∑ a ∈ Finset.range k, (if C a = 0 then (0 : ℝ) else 1) ≤
      A + Q / ((A : ℝ) + 1) ^ 2 := by
  have hA : (0 : ℝ) < ((A : ℝ) + 1) ^ 2 := by positivity
  have hpt : ∀ a ∈ Finset.range k, (if C a = 0 then (0 : ℝ) else 1) ≤
      (if a < A then (1 : ℝ) else 0) + ((a : ℝ) + 1) ^ 2 * (C a : ℝ) / ((A : ℝ) + 1) ^ 2 :=
    fun a _ => by
    have h0 : 0 ≤ ((a : ℝ) + 1) ^ 2 * (C a : ℝ) / ((A : ℝ) + 1) ^ 2 := by positivity
    by_cases hc : C a = 0
    · simp only [hc, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, add_zero]
      split_ifs <;> norm_num
    · simp only [hc, ↓reduceIte]
      by_cases haA : a < A
      · simp only [haA, ↓reduceIte]; linarith
      · simp only [haA, ↓reduceIte, zero_add]
        rw [le_div_iff₀ hA, one_mul]
        have h1 : ((A : ℝ) + 1) ^ 2 ≤ ((a : ℝ) + 1) ^ 2 := by
          have : (A : ℝ) ≤ a := by exact_mod_cast not_lt.1 haA
          gcongr
        have h2 : (1 : ℝ) ≤ C a := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
        nlinarith [sq_nonneg ((a : ℝ) + 1)]
  calc _ ≤ ∑ a ∈ Finset.range k, ((if a < A then (1 : ℝ) else 0) +
        ((a : ℝ) + 1) ^ 2 * (C a : ℝ) / ((A : ℝ) + 1) ^ 2) := Finset.sum_le_sum hpt
    _ = ((Finset.range k).filter (· < A)).card +
        (∑ a ∈ Finset.range k, ((a : ℝ) + 1) ^ 2 * (C a : ℝ)) / ((A : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_div]
    _ ≤ A + Q / ((A : ℝ) + 1) ^ 2 := by
        have hcard : ((Finset.range k).filter (· < A)).card ≤ A :=
          (Finset.card_le_card fun a ha => Finset.mem_range.2 (Finset.mem_filter.1 ha).2).trans
            (by simp)
        have hcard' : (((Finset.range k).filter (· < A)).card : ℝ) ≤ A := by exact_mod_cast hcard
        have hdiv : (∑ a ∈ Finset.range k, ((a : ℝ) + 1) ^ 2 * (C a : ℝ)) / ((A : ℝ) + 1) ^ 2 ≤
            Q / ((A : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right hQ hA.le
        linarith

/-- **The cubic moment of the counts**: `Σ_I Σ_{i<n} Dᵢ(I)³ ≤ 5 n · n^k` when `kℓ ≤ n`. -/
private theorem sum_sum_winCount_pow_three_le {n k ℓ : ℕ} (hn : 0 < n) (hℓ : ℓ ≤ n)
    (hkℓ : k * ℓ ≤ n) :
    ∑ I : Fin k → Fin n, ∑ i ∈ Finset.range n, (winCount ℓ I i : ℝ) ^ 3 ≤
      5 * n * (n : ℝ) ^ k := by
  have hi : ∀ i, ∑ I : Fin k → Fin n, (winCount ℓ I i : ℝ) ^ 3 ≤ 5 * (n : ℝ) ^ k := by
    intro i
    have hki : (k : ℝ) * ∑ x : Fin n, (winHit n ℓ i x : ℝ) ≤ n := by
      have h1 : (∑ x : Fin n, (winHit n ℓ i x : ℝ)) ≤ ℓ := by exact_mod_cast sum_winHit_le n ℓ i
      calc (k : ℝ) * ∑ x : Fin n, (winHit n ℓ i x : ℝ) ≤ k * ℓ :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ n := by exact_mod_cast hkℓ
    have key := sum_sum_pow_three_le (k := k) hn (fun x : Fin n => (winHit n ℓ i x : ℝ))
      (fun x => Nat.cast_nonneg _) (fun x => by exact_mod_cast winHit_le_one hℓ _ _) hki
    refine le_of_eq_of_le (Finset.sum_congr rfl fun I _ => ?_) key
    congr 1
    unfold winCount
    push_cast
    rfl
  calc ∑ I : Fin k → Fin n, ∑ i ∈ Finset.range n, (winCount ℓ I i : ℝ) ^ 3
      = ∑ i ∈ Finset.range n, ∑ I : Fin k → Fin n, (winCount ℓ I i : ℝ) ^ 3 :=
        Finset.sum_comm
    _ ≤ ∑ _i ∈ Finset.range n, 5 * (n : ℝ) ^ k := Finset.sum_le_sum fun i _ => hi i
    _ = 5 * n * (n : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end CountBounds

section OscBound

variable {P : Measure ℝ} {φ G : ℝ → ℝ}

/-- The real bound for one draw of the start points. -/
private noncomputable def drawBound (n ℓ m n₀ : ℕ) (ε PG : ℝ) (I : Fin (n / ℓ) → Fin n) : ℝ :=
  (Real.sqrt n)⁻¹ * ((m + 1) * (ε * Real.sqrt n + 4 * n₀ * PG) +
    ∑ a ∈ Finset.range (n / ℓ), (m + 1) *
      (ε * Real.sqrt (((Finset.range n).filter fun i => a < winCount ℓ I i).card) +
        if ((Finset.range n).filter fun i => a < winCount ℓ I i).card = 0 then 0
        else 4 * n₀ * PG)) +
  (Real.sqrt n)⁻¹ * ℓ * (2 * PG)

private theorem ofReal_natCast_add_one_mul (m : ℕ) (x : ℝ) :
    ENNReal.ofReal (((m : ℝ) + 1) * x) = ((m : ℝ≥0∞) + 1) * ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  push_cast; rfl

/-- **The expected oscillation of the block bootstrap process for one draw.** -/
private theorem outerLIntegral_draw_le [IsProbabilityMeasure P] {μ : Measure (ℕ → ℝ)}
    [IsProbabilityMeasure μ] {m : ℕ}
    (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hP : (μ.map fun ω : ℕ → ℝ => ω 0) = P) (hGm : Measurable G) (hG0 : ∀ z, 0 ≤ G z)
    (hGi : Integrable G P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {δ ε : ℝ}
    (hε : 0 ≤ ε) {n₀ : ℕ}
    (hiid : ∀ c, n₀ ≤ c → outerLIntegral (canonLaw P)
      (fun y => varianceModulus P (weightedIndicatorClass φ) δ
        (fun i : Fin c => canonSample i y)) ≤ ENNReal.ofReal ε)
    {n ℓ : ℕ} (hn : 0 < n) (I : Fin (n / ℓ) → Fin n) :
    outerLIntegral μ (fun ω => ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (subMod P (weightedIndicatorClass φ) δ (Finset.range n) ω +
          ∑ a ∈ Finset.range (n / ℓ), subMod P (weightedIndicatorClass φ) δ
            ((Finset.range n).filter fun i => a < winCount ℓ I i) ω) +
      ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ * (2 * ∫ x, G x ∂P))) ≤
      ENNReal.ofReal (drawBound n ℓ m n₀ ε (∫ x, G x ∂P) I) := by
  have hPG : 0 ≤ ∫ x, G x ∂P := integral_nonneg hG0
  have hG' : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨t, rfl⟩ z; exact hG t z
  have hS := fun S => outerLIntegral_subMod_le_of_mDep P (weightedIndicatorClass φ) δ hs hm hP
    hGm hG0 hGi hG' hε hiid S
  set PG := ∫ x, G x ∂P
  have hsq0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hite : ∀ c : ℕ, 0 ≤ (if c = 0 then (0 : ℝ) else 4 * n₀ * PG) := fun c => by
    split_ifs <;> positivity
  have hrange : (Finset.range n).card ≠ 0 := by simp [hn.ne']
  have hS' : ∀ S : Finset ℕ, outerLIntegral μ (subMod P (weightedIndicatorClass φ) δ S) ≤
      ENNReal.ofReal (((m : ℝ) + 1) * (ε * Real.sqrt S.card +
        if S.card = 0 then 0 else 4 * n₀ * PG)) := fun S =>
    (hS S).trans_eq (ofReal_natCast_add_one_mul m _).symm
  have hS0 := hS' (Finset.range n)
  simp only [Finset.card_range, hn.ne', ↓reduceIte] at hS0
  calc _ ≤ outerLIntegral μ (fun ω => ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (subMod P (weightedIndicatorClass φ) δ (Finset.range n) ω +
          ∑ a ∈ Finset.range (n / ℓ), subMod P (weightedIndicatorClass φ) δ
            ((Finset.range n).filter fun i => a < winCount ℓ I i) ω)) +
        outerLIntegral μ (fun _ => ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ * (2 * PG))) :=
        outerLIntegral_add_le _ _
    _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (outerLIntegral μ (subMod P (weightedIndicatorClass φ) δ (Finset.range n)) +
          ∑ a ∈ Finset.range (n / ℓ), outerLIntegral μ (subMod P (weightedIndicatorClass φ) δ
            ((Finset.range n).filter fun i => a < winCount ℓ I i))) +
        ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ * (2 * PG)) := by
        gcongr
        · refine (outerLIntegral_const_mul_le _ _).trans ?_
          gcongr
          refine (outerLIntegral_add_le _ _).trans (add_le_add le_rfl ?_)
          exact outerLIntegral_finsetSum_le' _ _
        · exact (outerLIntegral_le_lintegral measurable_const fun _ => le_rfl).trans
            (by simp)
    _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (ENNReal.ofReal (((m : ℝ) + 1) * (ε * Real.sqrt n + 4 * n₀ * PG)) +
          ∑ a ∈ Finset.range (n / ℓ), ENNReal.ofReal (((m : ℝ) + 1) * (ε * Real.sqrt
            (((Finset.range n).filter fun i => a < winCount ℓ I i).card) +
            if ((Finset.range n).filter fun i => a < winCount ℓ I i).card = 0 then 0
            else 4 * n₀ * PG))) +
        ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ * (2 * PG)) := by
        gcongr with a
        all_goals exact hS' _
    _ = _ := by
        rw [drawBound, ENNReal.ofReal_add (mul_nonneg hsq0 (add_nonneg (by positivity)
          (Finset.sum_nonneg fun a _ => mul_nonneg (by positivity)
            (add_nonneg (by positivity) (hite _))))) (by positivity),
          ENNReal.ofReal_mul hsq0, ENNReal.ofReal_add (by positivity)
          (Finset.sum_nonneg fun a _ => mul_nonneg (by positivity)
            (add_nonneg (by positivity) (hite _))),
          ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (by positivity)
            (add_nonneg (by positivity) (hite _))]

/-- **The average of the draw bounds.** -/
private theorem sum_drawBound_le {n ℓ : ℕ} (hn : 0 < n) (hℓ : ℓ ≤ n) (m n₀ : ℕ)
    {ε PG : ℝ} (hε : 0 ≤ ε) (hPG : 0 ≤ PG) (A : ℕ) :
    (Fintype.card (Fin (n / ℓ) → Fin n) : ℝ)⁻¹ *
        ∑ I : Fin (n / ℓ) → Fin n, drawBound n ℓ m n₀ ε PG I ≤
      (m + 1) * (ε * (1 + Real.sqrt 2 * Real.sqrt 5) +
        4 * n₀ * PG * (1 + A + 5 * n / ((A : ℝ) + 1) ^ 2) * (Real.sqrt n)⁻¹) +
      (Real.sqrt n)⁻¹ * ℓ * (2 * PG) := by
  set k := n / ℓ with hk
  set N : ℝ := (Fintype.card (Fin k → Fin n) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hkℓ : k * ℓ ≤ n := Nat.div_mul_le_self n ℓ
  set C : (Fin k → Fin n) → ℕ → ℕ := fun I a =>
    ((Finset.range n).filter fun i => a < winCount ℓ I i).card with hC
  set Q : (Fin k → Fin n) → ℝ := fun I => ∑ i ∈ Finset.range n, (winCount ℓ I i : ℝ) ^ 3
    with hQ
  have hQ0 : ∀ I, 0 ≤ Q I := fun I => Finset.sum_nonneg fun _ _ => by positivity
  have hCQ : ∀ I, ∑ a ∈ Finset.range k, ((a : ℝ) + 1) ^ 2 * (C I a : ℝ) ≤ Q I := fun I =>
    sum_sq_mul_card_le k n (winCount ℓ I)
  have hsumQ : ∑ I, Q I ≤ 5 * n * N := by
    have := sum_sum_winCount_pow_three_le (k := k) hn hℓ hkℓ
    rw [hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    exact this
  -- the square-root terms
  have h1 : ∑ I, ∑ a ∈ Finset.range k, Real.sqrt (C I a) ≤
      Real.sqrt 2 * Real.sqrt 5 * Real.sqrt n * N := by
    calc ∑ I, ∑ a ∈ Finset.range k, Real.sqrt (C I a)
        ≤ ∑ I, Real.sqrt 2 * Real.sqrt (Q I) := Finset.sum_le_sum fun I _ =>
          sum_sqrt_le_of_sum_sq_mul_le (fun a => (C I a : ℝ)) (fun _ => Nat.cast_nonneg _)
            (hCQ I)
      _ = Real.sqrt 2 * ∑ I, 1 * Real.sqrt (Q I) := by rw [Finset.mul_sum]; simp
      _ ≤ Real.sqrt 2 * (Real.sqrt (∑ _I : Fin k → Fin n, (1 : ℝ) ^ 2) *
          Real.sqrt (∑ I, Real.sqrt (Q I) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (Real.sqrt N * Real.sqrt (∑ I, Q I)) := by
          simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hN]
          congr 3
          exact Finset.sum_congr rfl fun I _ => Real.sq_sqrt (hQ0 I)
      _ ≤ Real.sqrt 2 * (Real.sqrt N * Real.sqrt (5 * n * N)) := by gcongr
      _ = Real.sqrt 2 * Real.sqrt 5 * Real.sqrt n * N := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
          have := Real.mul_self_sqrt hN0.le
          rw [mul_comm (Real.sqrt 5 * Real.sqrt n) (Real.sqrt N), ← mul_assoc (Real.sqrt N),
            this]
          ring
  -- the layer-count terms
  have h2 : ∑ I, ∑ a ∈ Finset.range k, (if C I a = 0 then (0 : ℝ) else 1) ≤
      (A + 5 * n / ((A : ℝ) + 1) ^ 2) * N := by
    calc ∑ I, ∑ a ∈ Finset.range k, (if C I a = 0 then (0 : ℝ) else 1)
        ≤ ∑ I, ((A : ℝ) + Q I / ((A : ℝ) + 1) ^ 2) := Finset.sum_le_sum fun I _ =>
          sum_ite_ne_zero_le (C I) (hCQ I) A
      _ = A * N + (∑ I, Q I) / ((A : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, hN, mul_comm]
      _ ≤ A * N + 5 * n * N / ((A : ℝ) + 1) ^ 2 := by gcongr
      _ = (A + 5 * n / ((A : ℝ) + 1) ^ 2) * N := by ring
  -- assemble
  have hsplit : ∀ I, drawBound n ℓ m n₀ ε PG I =
      (Real.sqrt n)⁻¹ * (m + 1) * (ε * Real.sqrt n + 4 * n₀ * PG) +
      (Real.sqrt n)⁻¹ * (m + 1) * ε * ∑ a ∈ Finset.range k, Real.sqrt (C I a) +
      (Real.sqrt n)⁻¹ * (m + 1) * (4 * n₀ * PG) *
        ∑ a ∈ Finset.range k, (if C I a = 0 then (0 : ℝ) else 1) +
      (Real.sqrt n)⁻¹ * ℓ * (2 * PG) := fun I => by
    have e : ∀ a ∈ Finset.range k, (m + 1 : ℝ) * (ε * Real.sqrt (C I a) +
        if C I a = 0 then 0 else 4 * n₀ * PG) = (m + 1) * ε * Real.sqrt (C I a) +
        (m + 1) * (4 * n₀ * PG) * (if C I a = 0 then (0 : ℝ) else 1) := fun a _ => by
      split_ifs <;> ring
    simp only [drawBound]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hsum : ∑ I, drawBound n ℓ m n₀ ε PG I =
      N * ((Real.sqrt n)⁻¹ * (m + 1) * (ε * Real.sqrt n + 4 * n₀ * PG)) +
      (Real.sqrt n)⁻¹ * (m + 1) * ε * ∑ I, ∑ a ∈ Finset.range k, Real.sqrt (C I a) +
      (Real.sqrt n)⁻¹ * (m + 1) * (4 * n₀ * PG) *
        ∑ I, ∑ a ∈ Finset.range k, (if C I a = 0 then (0 : ℝ) else 1) +
      N * ((Real.sqrt n)⁻¹ * ℓ * (2 * PG)) := by
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rfl
  have hc1 : 0 ≤ (Real.sqrt n)⁻¹ * (m + 1) * ε := by positivity
  have hc2 : 0 ≤ (Real.sqrt n)⁻¹ * (m + 1) * (4 * n₀ * PG) := by positivity
  have b1 := mul_le_mul_of_nonneg_left h1 hc1
  have b2 := mul_le_mul_of_nonneg_left h2 hc2
  have hsn : (Real.sqrt n)⁻¹ * Real.sqrt n = 1 := inv_mul_cancel₀ hsq.ne'
  rw [hsum, inv_mul_le_iff₀ hN0]
  have key : N * ((m + 1) * (ε * (1 + Real.sqrt 2 * Real.sqrt 5) +
        4 * n₀ * PG * (1 + A + 5 * n / ((A : ℝ) + 1) ^ 2) * (Real.sqrt n)⁻¹) +
      (Real.sqrt n)⁻¹ * ℓ * (2 * PG)) =
      N * ((Real.sqrt n)⁻¹ * (m + 1) * (ε * Real.sqrt n + 4 * n₀ * PG)) +
      (Real.sqrt n)⁻¹ * (m + 1) * ε * (Real.sqrt 2 * Real.sqrt 5 * Real.sqrt n * N) +
      (Real.sqrt n)⁻¹ * (m + 1) * (4 * n₀ * PG) * ((A + 5 * n / ((A : ℝ) + 1) ^ 2) * N) +
      N * ((Real.sqrt n)⁻¹ * ℓ * (2 * PG)) := by
    linear_combination (-(N * ((m : ℝ) + 1) * ε * (1 + Real.sqrt 2 * Real.sqrt 5))) * hsn
  linarith

end OscBound

section Equicontinuity

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ}

private theorem tendsto_div_sqrt_of_sq_div {ℓ : ℕ → ℕ}
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (ℓ n : ℝ) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hℓ2
  rw [Real.sqrt_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), div_eq_mul_inv]

private theorem tendsto_inv_sqrt_natCast :
    Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private theorem drawBound_nonneg {n ℓ m n₀ : ℕ} {ε PG : ℝ} (hε : 0 ≤ ε) (hPG : 0 ≤ PG)
    (I : Fin (n / ℓ) → Fin n) : 0 ≤ drawBound n ℓ m n₀ ε PG I := by
  have hite : ∀ c : ℕ, 0 ≤ (if c = 0 then (0 : ℝ) else 4 * n₀ * PG) := fun c => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) hPG
  unfold drawBound
  refine add_nonneg (mul_nonneg (by positivity) (add_nonneg ?_ ?_)) ?_
  · exact mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg (by positivity) hPG))
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (by positivity)
      (add_nonneg (by positivity) (hite _))
  · exact mul_nonneg (by positivity) (mul_nonneg zero_le_two hPG)

/-- **Conditional asymptotic equicontinuity of the circular block bootstrap process** for any
semimetric `ρ` dominating the variance semimetric. Let `μ` be the law of a strictly stationary
`m`-dependent sequence with marginal `P`, let the weighted class `{f_t}` be `P`-Donsker and
pointwise measurable with an envelope `G ∈ L₁(P)`, and let `ℓₙ → ∞` with `ℓₙ²/n → 0`. If
`ρ(s, t) < δ` implies `Var_P(f_s − f_t) < δ`, then
`μ*(∫ min(2, sup_{ρ(s, t) < δ} |z(s) − z(t)|) d(law_I V*ₙ)(z) > ε)` is eventually small for
small `δ`. -/
private theorem exists_delta_eventually_measure_osc_le (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) {φ G : ℝ → ℝ} (hφ : Measurable φ) (hGm : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    (hGi : Integrable G (μ.map fun ω => ω 0))
    (hD : IsDonsker (μ.map fun ω => ω 0) (weightedIndicatorClass φ))
    (hpm : IsPointwiseMeasurable (weightedIndicatorClass φ))
    {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) {ρ : ℝ → ℝ → ℝ}
    (hρ : ∀ δ s t, ρ s t < δ →
      Var[weightedIndicator φ s - weightedIndicator φ t; μ.map fun ω => ω 0] < δ)
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ᶠ n in atTop,
      μ {ω | ENNReal.ofReal ε < ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z))
        ∂((unifLaw fun I : Fin (n / ℓ n) → Fin n =>
          circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I).map Subtype.val)} ≤ ENNReal.ofReal η := by
  set P := μ.map fun ω : ℕ → ℝ => ω 0 with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hG' : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨t, rfl⟩ z; exact hG t z
  have hf2 : ∀ f ∈ weightedIndicatorClass φ, MemLp f 2 P := by
    rintro _ ⟨t, rfl⟩; exact memLp_weightedIndicator P φ t
  set τ := η * ε with hτ
  have hτ0 : 0 < τ := mul_pos hη hε
  set c₀ : ℝ := 1 + Real.sqrt 2 * Real.sqrt 5 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set εi := τ / (4 * (m + 1) * c₀) with hεi
  have hεi0 : 0 < εi := by positivity
  obtain ⟨δ, hδ, hev⟩ := hD.variance_mean_equicontinuous hpm hf2 hGi hG' εi hεi0
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  set PG := ∫ x, G x ∂P with hPG
  have hPG0 : 0 ≤ PG := integral_nonneg hG0
  set a : ℝ := 4 * n₀ * PG with ha
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) hPG0
  set κ := τ / (4 * (m + 1) * (a + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  set K : ℝ := (m + 1) * a * (1 + 5 / κ ^ 2) with hK
  have htail : Tendsto (fun n : ℕ => K * (Real.sqrt n)⁻¹ + 2 * PG * ((ℓ n : ℝ) *
      (Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
    have := (tendsto_inv_sqrt_natCast.const_mul K).add
      ((tendsto_div_sqrt_of_sq_div hℓ2).const_mul (2 * PG))
    simpa using this
  refine ⟨δ, hδ, ?_⟩
  have hℓlt : ∀ᶠ n : ℕ in atTop, (ℓ n : ℝ) ^ 2 / n < 1 := hℓ2.eventually (gt_mem_nhds one_pos)
  filter_upwards [htail.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < τ / 4)),
    hℓ.eventually (eventually_gt_atTop 0), hℓlt, eventually_gt_atTop 0] with n htn hℓ0 hℓn hn
  -- basic facts
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓle : ℓ n ≤ n := by
    rw [div_lt_one hn'] at hℓn
    have h1 : (ℓ n : ℝ) ≤ (ℓ n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ℓ n := by exact_mod_cast hℓ0
      nlinarith
    exact_mod_cast (h1.trans hℓn.le)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  set s := (Real.sqrt n)⁻¹ with hs'
  have hs0 : 0 < s := inv_pos.2 hsq
  have hsn : s * Real.sqrt n = 1 := inv_mul_cancel₀ hsq.ne'
  set A : ℕ := ⌊κ * Real.sqrt n⌋₊ with hA
  have hA1 : (A : ℝ) ≤ κ * Real.sqrt n := Nat.floor_le (by positivity)
  have hA2 : κ * Real.sqrt n < A + 1 := Nat.lt_floor_add_one _
  set T : (ℕ → ℝ) → ℝ≥0∞ := fun ω => ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z))
    ∂((unifLaw fun I : Fin (n / ℓ n) → Fin n =>
      circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I).map Subtype.val) with hT
  -- the bound on the outer expectation
  set F : ℝ := (m + 1) * (εi * c₀ + a * (1 + A + 5 * n / ((A : ℝ) + 1) ^ 2) * s) +
    s * ℓ n * (2 * PG) with hF
  have hET : outerLIntegral μ T ≤ ENNReal.ofReal F := by
    set N := Fintype.card (Fin (n / ℓ n) → Fin n) with hN
    have hN0 : (0 : ℝ) < N := by
      rw [hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; positivity
    have hpt : ∀ ω, T ω ≤ (N : ℝ≥0∞)⁻¹ * ∑ I : Fin (n / ℓ n) → Fin n,
        (ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (subMod P (weightedIndicatorClass φ) δ (Finset.range n) ω +
            ∑ a ∈ Finset.range (n / ℓ n), subMod P (weightedIndicatorClass φ) δ
              ((Finset.range n).filter fun i => a < winCount (ℓ n) I i) ω) +
          ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ n * (2 * ∫ x, G x ∂P))) := fun ω => by
      simp only [hT]
      rw [map_unifLaw _ measurable_subtypeVal, lintegral_unifLaw]
      gcongr with I
      exact ofReal_min_oscSup_circBlockBootProc_le hφ hGi hG (hρ δ) hn hℓ0 hℓle ω I
    calc outerLIntegral μ T
        ≤ (N : ℝ≥0∞)⁻¹ * ∑ I : Fin (n / ℓ n) → Fin n, outerLIntegral μ (fun ω =>
          ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (subMod P (weightedIndicatorClass φ) δ (Finset.range n) ω +
            ∑ a ∈ Finset.range (n / ℓ n), subMod P (weightedIndicatorClass φ) δ
              ((Finset.range n).filter fun i => a < winCount (ℓ n) I i) ω) +
          ENNReal.ofReal ((Real.sqrt n)⁻¹ * ℓ n * (2 * ∫ x, G x ∂P))) :=
          (outerLIntegral_mono hpt).trans ((outerLIntegral_const_mul_le _ _).trans
            (mul_le_mul' le_rfl (outerLIntegral_finsetSum_le' _ _)))
      _ ≤ (N : ℝ≥0∞)⁻¹ * ∑ I : Fin (n / ℓ n) → Fin n,
          ENNReal.ofReal (drawBound n (ℓ n) m n₀ εi PG I) := by
          gcongr with I
          exact outerLIntegral_draw_le hs hm hP.symm hGm hG0 hGi hG hεi0.le
            (fun c hc => hn₀ c hc) hn I
      _ = ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ I : Fin (n / ℓ n) → Fin n,
          drawBound n (ℓ n) m n₀ εi PG I) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hN0.le), ENNReal.ofReal_inv_of_pos hN0,
            ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun I _ =>
              drawBound_nonneg hεi0.le hPG0 I]
      _ ≤ ENNReal.ofReal F := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := sum_drawBound_le hn hℓle m n₀ hεi0.le hPG0 A
          rw [hF]
          convert this using 2
  -- the real bound
  have hFτ : F ≤ τ := by
    have hB : 5 * n / ((A : ℝ) + 1) ^ 2 ≤ 5 / κ ^ 2 := by
      have h1 : κ ^ 2 * n ≤ ((A : ℝ) + 1) ^ 2 := by
        have : κ ^ 2 * n = (κ * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn'.le]
        rw [this]
        exact pow_le_pow_left₀ (by positivity) hA2.le 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hAs : (A : ℝ) * s ≤ κ := by
      calc (A : ℝ) * s ≤ κ * Real.sqrt n * s := mul_le_mul_of_nonneg_right hA1 hs0.le
        _ = κ := by rw [mul_assoc, mul_comm (Real.sqrt n), hsn, mul_one]
    have h1 : (m + 1) * (εi * c₀) = τ / 4 := by
      rw [hεi]; field_simp
    have h2 : (m + 1) * a * κ ≤ τ / 4 := by
      rw [hκ]
      rw [show (m + 1) * a * (τ / (4 * (m + 1) * (a + 1))) = τ / 4 * (a / (a + 1)) by
        field_simp]
      have : a / (a + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      exact mul_le_of_le_one_right (by positivity) this
    have h3 : a * (1 + A + 5 * n / ((A : ℝ) + 1) ^ 2) * s ≤
        a * κ + a * (1 + 5 / κ ^ 2) * s := by
      have e : a * (1 + A + 5 * n / ((A : ℝ) + 1) ^ 2) * s =
          a * ((A : ℝ) * s) + a * (1 + 5 * n / ((A : ℝ) + 1) ^ 2) * s := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hAs ha0
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (add_le_add_left hB 1) hs0.le) ha0
      linarith
    have hm0 : (0 : ℝ) ≤ m + 1 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 hm0
    have h5 : K * s + 2 * PG * ((ℓ n : ℝ) * s) ≤ τ / 4 := htn
    have e : F = (m + 1) * (εi * c₀) + (m + 1) * (a * (1 + A + 5 * n / ((A : ℝ) + 1) ^ 2) * s) +
        2 * PG * ((ℓ n : ℝ) * s) := by rw [hF]; ring
    have e2 : (m + 1) * (a * κ + a * (1 + 5 / κ ^ 2) * s) = (m + 1) * a * κ + K * s := by
      rw [hK]; ring
    linarith
  -- Markov
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  calc μ {ω | ENNReal.ofReal ε < T ω}
      ≤ outerLIntegral μ T / ENNReal.ofReal ε :=
        measure_lt_le_outerLIntegral_div μ T hε' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal F / ENNReal.ofReal ε := ENNReal.div_le_div_right hET _
    _ = ENNReal.ofReal (F / ε) := (ENNReal.ofReal_div_of_pos hε).symm
    _ ≤ ENNReal.ofReal η := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ hε]
        linarith

end Equicontinuity

section Assembly

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ}

/-- **Consistency of the circular block bootstrap for the weighted empirical process of
`m`-dependent data.** Let `μ` be the law of a strictly stationary `m`-dependent sequence with
marginal `P`, let `φ ≥ 0` be continuous, nonincreasing on `(−∞, 0]` and nondecreasing on
`[0, ∞)` with `∫ φ² dP < ∞`, let `ℓₙ → ∞` with `ℓₙ²/n → 0` and `kₙ = ⌊n/ℓₙ⌋`, and let `L` be a
tight Borel probability law on `B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L`. Then the class-indexed circular
block bootstrap process `V*ₙ = circBlockBootProc` is consistent for `L` in outer probability:
`μ(d_BL(law_I V*ₙ, L) > ε) → 0` for every `ε > 0`.

The proof applies the conditional weak-convergence criterion with the semimetric
`ρ(s, t) = Var_P(f_s − f_t) + ρ_L(s, t)`, `ρ_L` the truncated `L`-semimetric. The marginals are
the conditional finite-dimensional CLT; `(ℝ, ρ)` is totally bounded because the weighted class is
`P`-Donsker and `(ℝ, ρ_L)` is totally bounded; `L`-almost all paths are uniformly
`ρ`-continuous because they are uniformly `ρ_L`-continuous; and the oscillation condition is
`exists_delta_eventually_measure_osc_le`. -/
theorem tendsto_measure_dBL_circBlockBootProc_of_mDep (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ0 : ∀ t, 0 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hφ2 : Integrable (fun x => φ x ^ 2) (μ.map fun ω => ω 0))
    {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0))
    {L : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure L]
    (hLt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η)
    (hL : WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω => ω 0) φ) atTop L)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε < dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n =>
      circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) L}) atTop (𝓝 0) := by
  classical
  set P := μ.map fun ω : ℕ → ℝ => ω 0 with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hφ := hφc.measurable
  have hG := abs_weightedIndicator_le hφ0 hanti hmono
  have hφL2 : MemLp φ 2 P :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2 hφ2
  have hGi : Integrable φ P := hφL2.integrable one_le_two
  have hB := isPointwiseCentredBounded_weightedIndicatorClass _ hG hGi
  have hD : IsDonsker P (weightedIndicatorClass φ) :=
    isDonsker_weightedIndicatorClass_of_integrable_sq P hφc hφ0 hanti hmono hφ2
  have hpm : IsPointwiseMeasurable (weightedIndicatorClass φ) := by
    have h := isPointwiseMeasurable_weightedIndicator_image (φ := φ)
      (fun _ => hφc.continuousWithinAt) (S := univ)
      (fun t _ => ⟨t + 1, by linarith, subset_univ _⟩)
    rwa [image_univ] at h
  have hFm : ∀ f ∈ weightedIndicatorClass φ, Measurable f := by
    rintro _ ⟨t, rfl⟩; exact measurable_weightedIndicator φ t
  have hf2 : ∀ f ∈ weightedIndicatorClass φ, MemLp f 2 P := by
    rintro _ ⟨t, rfl⟩; exact memLp_weightedIndicator P φ t
  set ν : Measure (LInf ℝ) := L.map Subtype.val with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 inferInstance
  obtain ⟨htb, hUC⟩ := totallyBounded_and_ae_uniformContinuous_truncDist
    (isTight_map_val_of_compl hLt)
  set ρ : ℝ → ℝ → ℝ := fun s t =>
    Var[weightedIndicator φ s - weightedIndicator φ t; P] + truncDist ν s t with hρ
  have hVar0 : ∀ s t, 0 ≤ Var[weightedIndicator φ s - weightedIndicator φ t; P] :=
    fun s t => variance_nonneg _ _
  have hsymm : ∀ s t, truncDist ν s t = truncDist ν t s := fun s t => by
    unfold truncDist
    simp_rw [abs_sub_comm]
  set κ : ℕ → (ℕ → ℝ) → Measure (LInf ℝ) := fun n ω =>
    (unifLaw fun I : Fin (n / ℓ n) → Fin n =>
      circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I).map Subtype.val with hκ
  have hcond : CondWeakConvOuterProb μ κ atTop ν := by
    refine condWeakConvOuterProb_of_marginals_of_osc (ρ := ρ) (D := univ) ?_ ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn ω
      have : Nonempty (Fin (n / ℓ n) → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
      have := isProbabilityMeasure_unifLaw
        (fun I : Fin (n / ℓ n) → Fin n => circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I)
      exact (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2
        inferInstance
    · -- a finite `ρ`-net from a variance net and a `ρ_L`-net
      intro δ hδ
      set δ₁ := δ / 6 with hδ₁
      have hδ₁0 : 0 < δ₁ := by positivity
      obtain ⟨S, hSF, hS⟩ := (hD.variance_net_and_equicontinuous hFm hf2).1 δ₁ hδ₁0
      obtain ⟨R, hRf, hR⟩ : ∃ R : Set ℝ, R.Finite ∧ ∀ t, ∃ r ∈ R, truncDist ν t r < δ₁ := by
        let _ := truncPseudoMetric ν
        obtain ⟨R, hRf, hR⟩ := Metric.totallyBounded_iff.1 htb δ₁ hδ₁0
        refine ⟨R, hRf, fun t => ?_⟩
        obtain ⟨r, hr, htr⟩ := mem_iUnion₂.1 (hR (mem_univ t))
        exact ⟨r, hr, htr⟩
      set W : Finset ((ℝ → ℝ) × ℝ) := S ×ˢ hRf.toFinset with hW
      let u : (ℝ → ℝ) × ℝ → ℝ := fun p =>
        if h : ∃ v : ℝ, Var[weightedIndicator φ v - p.1; P] < δ₁ ∧ truncDist ν v p.2 < δ₁
        then h.choose else 0
      refine ⟨W.card, fun j => u (W.equivFin.symm j), fun _ => mem_univ _, fun t => ?_⟩
      obtain ⟨g, hgS, hg⟩ := hS _ ⟨t, rfl⟩
      obtain ⟨r, hr, htr'⟩ := hR t
      have hmem : (g, r) ∈ W := Finset.mem_product.2 ⟨hgS, hRf.mem_toFinset.2 hr⟩
      refine ⟨W.equivFin ⟨(g, r), hmem⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      have hex : ∃ v : ℝ, Var[weightedIndicator φ v - g; P] < δ₁ ∧
          truncDist ν v r < δ₁ := ⟨t, hg, htr'⟩
      have hu : u (g, r) = hex.choose := by simp only [u, hex, ↓reduceDIte]
      rw [hu]
      obtain ⟨hv1, hv2⟩ := hex.choose_spec
      set v := hex.choose
      have hgL2 : MemLp g 2 P := hf2 g (hSF hgS)
      have hvar := variance_sub_le_two_mul_variance_sub_add (memLp_weightedIndicator P φ t)
        hgL2 (memLp_weightedIndicator P φ v)
      have htd := truncDist_triangle ν t r v
      rw [hsymm r v] at htd
      show Var[weightedIndicator φ t - weightedIndicator φ v; P] + truncDist ν t v < δ
      linarith
    · filter_upwards [hUC] with z hz ε hε
      obtain ⟨δ, hδ, h⟩ :=
        (@Metric.uniformContinuous_iff ℝ ℝ (truncPseudoMetric ν) _ _).1 hz ε hε
      refine ⟨δ, hδ, fun s t hst => ?_⟩
      have hst' : truncDist ν s t < δ := by
        have := hVar0 s t
        simp only [hρ] at hst
        linarith
      have h' := @h s t hst'
      rw [Real.dist_eq] at h'
      exact h'.le
    · intro d c _ ε hε
      have hmap : ∀ n ω, (κ n ω).map (coordVec c) =
          unifLaw fun I : Fin (n / ℓ n) → Fin n => (WithLp.toLp 2 fun a =>
            boundedMeasurableEval ℝ (circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) (c a) :
              EuclideanSpace ℝ (Fin d)) := fun n ω => by
        simp only [hκ]
        rw [Measure.map_map (continuous_coordVec c).measurable measurable_subtypeVal,
          map_unifLaw _ ((continuous_coordVec c).measurable.comp measurable_subtypeVal)]
        rfl
      simp_rw [hmap]
      rw [hν, map_coordVec_eq_of_weakConv_weightedEmpProc_of_mDep hs hm hφ hB hL c]
      exact tendsto_measure_dBL_circBlockBootProc_fidi hs hm hφ hG c hℓ hℓ2 hε
    · intro ε hε η hη
      exact exists_delta_eventually_measure_osc_le hs hm hφ hφ (fun z => hφ0 z) hG hGi hD hpm
        hℓ hℓ2 (fun δ s t hst => by
          have := truncDist_nonneg ν s t
          simp only [hρ] at hst
          linarith) ε hε η hη
  rw [condWeakConvOuterProb_iff] at hcond
  refine (hcond ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  simp only [mem_ofPred_eq, hκ, hν]
  have : Nonempty (Fin (n / ℓ n) → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  have := isProbabilityMeasure_unifLaw
    (fun I : Fin (n / ℓ n) → Fin n => circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I)
  rw [dBL_map_eq_of_isometry _ _ isometry_subtypeVal measurable_subtypeVal]

end Assembly

section Discharge

/-- Block lengths `ℓₙ = O(n^γ)` with `γ < 1/2` satisfy `ℓₙ²/n → 0`. -/
private theorem tendsto_sq_div_of_isBigO_rpow' {ℓ : ℕ → ℕ} {γ : ℝ} (hγ : γ < 1 / 2)
    (hℓγ : (fun n => (ℓ n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ γ) :
    Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hℓγ.bound
  have hlim : Tendsto (fun n : ℕ => C ^ 2 * (n : ℝ) ^ (-(1 - 2 * γ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * γ)).comp
      tendsto_natCast_atTop_atTop).const_mul (C ^ 2)
    rw [mul_zero] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [hC, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity)] at hn
  have e : ((n : ℝ) ^ γ) ^ 2 = (n : ℝ) ^ (2 * γ) := by
    rw [← Real.rpow_mul_natCast hn'.le]
    ring_nf
  have h2 : (ℓ n : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ (2 * γ) := by
    calc (ℓ n : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ γ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
      _ = C ^ 2 * (n : ℝ) ^ (2 * γ) := by rw [mul_pow, e]
  calc (ℓ n : ℝ) ^ 2 / n ≤ C ^ 2 * (n : ℝ) ^ (2 * γ) / n :=
        div_le_div_of_nonneg_right h2 hn'.le
    _ = C ^ 2 * (n : ℝ) ^ (-(1 - 2 * γ)) := by
        rw [show -(1 - 2 * γ) = 2 * γ - 1 by ring, Real.rpow_sub_one hn'.ne', mul_div_assoc]

/-- **BZ16, Theorem 5.4, for stationary `m`-dependent data, in the class-indexed form.**
Under the hypotheses of `MDependentCircBlockBootstrap` (stationary `m`-dependent data, a
continuous weight `φ ≥ 1` that is nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)` with
`∫ φ^p dP < ∞` for some `p > 2`, block lengths `ℓₙ → ∞` with `ℓₙ = O(n^γ)`,
`0 < γ < (p − 2)/(2(p − 1))`), the weighted empirical process converges weakly to a tight law
`L` (`mDependentWeightedFCLT`) and the class-indexed circular block bootstrap process is
consistent for `L` in outer probability (`tendsto_measure_dBL_circBlockBootProc_of_mDep`, which
needs only `∫ φ² dP < ∞` and `ℓₙ²/n → 0`). -/
theorem mDependentCircBlockBootstrap : MDependentCircBlockBootstrap := by
  intro μ _ m φ p γ ℓ hs hm hp hφc hφ1 hanti hmono hint hℓm hℓ hℓn hγ0 hγ hℓγ
  obtain ⟨L, hL, hLt, hconv⟩ := mDependentWeightedFCLT μ m φ p hs hm hp hφc hφ1 hanti hmono hint
  have : IsProbabilityMeasure L := hL
  have hγ2 : γ < 1 / 2 := by
    refine hγ.trans ?_
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hφ2 : Integrable (fun x => φ x ^ 2) (μ.map fun ω => ω 0) := by
    refine hint.mono' (hφc.measurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hφ1 x) (by push_cast; linarith)
  exact ⟨L, hL, hLt, hconv, fun ε hε => tendsto_measure_dBL_circBlockBootProc_of_mDep hs hm hφc
    (fun t => zero_le_one.trans (hφ1 t)) hanti hmono hφ2 hℓ
    (tendsto_sq_div_of_isBigO_rpow' hγ2 hℓγ) hLt hconv ε hε⟩

/-- **Conditional asymptotic equicontinuity of the circular block bootstrap for `m`-dependent
data** (from `mDependentCircBlockBootstrap` by
`mDependentCircBlockBootOsc_of_circBlockBootstrap`). -/
theorem mDependentCircBlockBootOsc : MDependentCircBlockBootOsc :=
  mDependentCircBlockBootOsc_of_circBlockBootstrap mDependentCircBlockBootstrap

end Discharge

section Consequences

/-- **Corrected BZ16, Theorem 5.4, for `m`-dependent data, with the limit identified, without
cited hypotheses**: under the hypotheses of `MDependentCircBlockBootstrap` there is a tight law
`L` on `B_m(ℝ)` whose coordinate process is centred Gaussian with the long-run covariance kernel,
`φ √n (𝔽ₙ − F) ⇝ L`, and the normalized circular block bootstrap
`Ẑ*ₙ = weightedBlockBootProc` is consistent for `L` in outer probability. -/
theorem exists_gaussian_weakConv_and_blockBootstrap_of_mDep
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    {m : ℕ} {φ : ℝ → ℝ} {p γ : ℝ} {ℓ : ℕ → ℕ} (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (hp : 2 < p) (hφc : Continuous φ) (hφ1 : ∀ t, 1 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hint : Integrable (fun x => φ x ^ p) (μ.map fun ω => ω 0)) (hℓm : Monotone ℓ)
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : ∀ᶠ n in atTop, ℓ n < n) (hγ0 : 0 < γ)
    (hγ : γ < (p - 2) / (2 * (p - 1)))
    (hℓγ : (fun n => (ℓ n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ γ) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (fun s t => mDepLongRunCov μ m (weightedIndicator φ s) (weightedIndicator φ t)) L ∧
      WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω => ω 0) φ) atTop L ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n =>
          weightedBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) L}) atTop (𝓝 0) :=
  exists_gaussian_weakConv_and_blockBootstrap_of_mDependent' mDependentCircBlockBootOsc μ hs hm
    hp hφc hφ1 hanti hmono hint hℓm hℓ hℓn hγ0 hγ hℓγ

/-- **The block-bootstrap delta method for stationary `m`-dependent data, without cited
hypotheses** (`QuasiHadamardDiff.empiricalCDF_blockBootstrap_of_mDependent` with
`mDependentCircBlockBootstrap`). -/
theorem QuasiHadamardDiff.empiricalCDF_blockBootstrap_of_mDep
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    {m : ℕ} {φ : ℝ → ℝ} {p γ : ℝ} {ℓ : ℕ → ℕ} (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (hp : 2 < p) (hφc : Continuous φ) (hφ1 : ∀ t, 1 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hint : Integrable (fun x => φ x ^ p) (μ.map fun ω => ω 0)) (hℓm : Monotone ℓ)
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : ∀ᶠ n in atTop, ℓ n < n) (hγ0 : 0 < γ)
    (hγ : γ < (p - 2) / (2 * (p - 1)))
    (hℓγ : (fun n => (ℓ n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ γ)
    {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)} {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : QuasiHadamardDiff ρ Vρ (cdf (μ.map fun ω => ω 0))
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hV : ∀ n ω, empiricalCDF n ω ∈ Vρ) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n *
        (ρ (empiricalCDF n ω) - ρ (cdf (μ.map fun ω => ω 0)))) atTop (L.map ρ') ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n => Real.sqrt n *
          (ρ (blockBootEmpiricalCDF n (ℓ n) (n / ℓ n) ω I) - ρ (empiricalCDF n ω)))
          (L.map ρ')}) atTop (𝓝 0) :=
  QuasiHadamardDiff.empiricalCDF_blockBootstrap_of_mDependent mDependentCircBlockBootstrap μ hs
    hm hp hφc hφ1 hanti hmono hint hℓm hℓ hℓn hγ0 hγ hℓγ hρ hV

/-- **The block bootstrap of `AVaR_{1/2}` for genuinely dependent data, without cited
hypotheses**: for the stationary `1`-dependent moving maxima `Xᵢ = max(ξᵢ, ξᵢ₊₁)` of i.i.d.
uniform `ξᵢ` on `[0, 1]`, the weight `φ(t) = (1 + |t|)²` and `ℓₙ = ⌊n^{1/8}⌋`,
`√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F)) ⇝ L ∘ ρ̇⁻¹` and its normalized circular block bootstrap is
consistent in outer probability (`avar_empiricalCDF_blockBootstrap_maxPair` with
`mDependentCircBlockBootstrap`). -/
theorem avar_empiricalCDF_blockBootstrap_maxPair_of_mDep :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => maxPairLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2))
            (cdf ((maxPairLaw unitUniform).map fun ω => ω 0)))) atTop
        (L.map fun h => ∫ x, (if cdf ((maxPairLaw unitUniform).map fun ω => ω 0) x < 1 / 2
          then (1 / 2 : ℝ)⁻¹ else 0) * (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => maxPairLaw unitUniform {ω | ε <
        dBL (unifLaw fun I : Fin (n / eighthRootBlockLength n) → Fin n => Real.sqrt n *
          (distortionOfCDF (avarDistortion (1 / 2)) (blockBootEmpiricalCDF n
            (eighthRootBlockLength n) (n / eighthRootBlockLength n) ω I) -
            distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
          (L.map fun h => ∫ x, (if cdf ((maxPairLaw unitUniform).map fun ω => ω 0) x < 1 / 2
            then (1 / 2 : ℝ)⁻¹ else 0) * (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x))})
        atTop (𝓝 0) :=
  avar_empiricalCDF_blockBootstrap_maxPair mDependentCircBlockBootstrap

end Consequences

section NonVacuity

/-- **Non-vacuity of the class-indexed block bootstrap theorem, for genuinely dependent data and
an unbounded weight**: for the stationary `1`-dependent (not independent) moving maxima
`Xᵢ = max(ξᵢ, ξᵢ₊₁)` of i.i.d. uniform `ξᵢ` on `[0, 1]`, the weight `φ(t) = (1 + |t|)²` and the
block lengths `ℓₙ = ⌊n^{1/8}⌋`, the class-indexed circular block bootstrap process is consistent
for the tight limit `L` of `φ √n (𝔽ₙ − F)`, with no cited hypothesis. -/
example : ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
    (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
    WeakConv (fun _ : ℕ => maxPairLaw unitUniform)
      (weightedEmpProc ((maxPairLaw unitUniform).map fun ω => ω 0)
        (fun x => (1 + |x|) ^ 2)) atTop L ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => maxPairLaw unitUniform {ω | ε <
      dBL (unifLaw fun I : Fin (n / eighthRootBlockLength n) → Fin n =>
        circBlockBootProc (fun x => (1 + |x|) ^ 2) n (eighthRootBlockLength n)
          (n / eighthRootBlockLength n) ω I) L}) atTop (𝓝 0) := by
  have hP := maxPairLaw_map_zero_compl_Icc
  obtain ⟨hφc, -, hanti, hmono, -⟩ := polySqWeight_props
  obtain ⟨hℓm, hℓ, hℓn, hℓγ⟩ := eighthRootBlockLength_props
  have hae : ∀ᵐ x ∂((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0), x ∈ Icc (0 : ℝ) 1 :=
    ae_iff.2 hP
  have hint : Integrable (fun x : ℝ => ((1 + |x|) ^ 2) ^ (3 : ℝ))
      ((maxPairLaw unitUniform).map fun ω => ω 0) := by
    have : IsProbabilityMeasure ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2
        inferInstance
    refine Integrable.mono' (integrable_const ((4 : ℝ) ^ (3 : ℝ)))
      (hφc.measurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    have h4 : (1 + |x|) ^ 2 ≤ 4 := by rw [abs_of_nonneg hx.1]; nlinarith [hx.1, hx.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  exact mDependentCircBlockBootstrap (maxPairLaw unitUniform) 1 _ 3 (1 / 8) _
    (isStationarySeq_maxPairLaw _) (isMDependentSeq_maxPairLaw _) (by norm_num) hφc
    (fun t => one_le_pow₀ (by linarith [abs_nonneg t])) hanti hmono hint hℓm hℓ hℓn
    (by norm_num) (by norm_num) hℓγ

/-- **Non-vacuity of the identified normalized block bootstrap, with no cited hypothesis**: for
the moving maxima of i.i.d. uniform variables, `φ(t) = (1 + |t|)²` (`p = 3`) and
`ℓₙ = ⌊n^{1/8}⌋` (`γ = 1/8`), the weighted empirical process converges to a tight centred
Gaussian law with the long-run covariance kernel, and the normalized circular block bootstrap is
consistent for it. -/
example : ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
    (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
    IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (fun s t => mDepLongRunCov (maxPairLaw unitUniform) 1
        (weightedIndicator (fun x => (1 + |x|) ^ 2) s)
        (weightedIndicator (fun x => (1 + |x|) ^ 2) t)) L ∧
    WeakConv (fun _ : ℕ => maxPairLaw unitUniform)
      (weightedEmpProc ((maxPairLaw unitUniform).map fun ω => ω 0)
        (fun x => (1 + |x|) ^ 2)) atTop L ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => maxPairLaw unitUniform {ω | ε <
      dBL (unifLaw fun I : Fin (n / eighthRootBlockLength n) → Fin n =>
        weightedBlockBootProc (fun x => (1 + |x|) ^ 2) n (eighthRootBlockLength n)
          (n / eighthRootBlockLength n) ω I) L}) atTop (𝓝 0) := by
  have hP := maxPairLaw_map_zero_compl_Icc
  obtain ⟨hφc, -, hanti, hmono, -⟩ := polySqWeight_props
  obtain ⟨hℓm, hℓ, hℓn, hℓγ⟩ := eighthRootBlockLength_props
  have hae : ∀ᵐ x ∂((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0), x ∈ Icc (0 : ℝ) 1 :=
    ae_iff.2 hP
  have hint : Integrable (fun x : ℝ => ((1 + |x|) ^ 2) ^ (3 : ℝ))
      ((maxPairLaw unitUniform).map fun ω => ω 0) := by
    have : IsProbabilityMeasure ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2
        inferInstance
    refine Integrable.mono' (integrable_const ((4 : ℝ) ^ (3 : ℝ)))
      (hφc.measurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    have h4 : (1 + |x|) ^ 2 ≤ 4 := by rw [abs_of_nonneg hx.1]; nlinarith [hx.1, hx.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  exact exists_gaussian_weakConv_and_blockBootstrap_of_mDep
    (maxPairLaw unitUniform) (m := 1) (p := 3) (γ := 1 / 8) (isStationarySeq_maxPairLaw _)
    (isMDependentSeq_maxPairLaw _) (by norm_num) hφc
    (fun t => one_le_pow₀ (by linarith [abs_nonneg t])) hanti hmono hint hℓm hℓ hℓn
    (by norm_num) (by norm_num) hℓγ

end NonVacuity

end EmpiricalProcess
