/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Marginals
import EmpiricalProcess.Weak.WeakConvergence
import EmpiricalProcess.Weak.ProductSpaces

/-!
# Spaces of bounded functions: the remaining results of §1.5

van der Vaart and Wellner (2023), §1.5 (pp. 33–40).

## Main declarations

* `evalLInf`, `evalPseudoMetric`: for a bounded `K ⊆ ℓ^∞(T)`, the semimetric
  `ρ_K(s, t) = sup_{z ∈ K} |z(s) − z(t)|` on `T` (the semimetrics `ρ_m` of the proof of
  Theorem 1.5.7, p. 36), realised as the pull-back of the uniform norm along `t ↦ (z ↦ z(t))`;
  `totallyBounded_evalPseudoMetric`: `T` is `ρ_K`-totally bounded when `K` is totally bounded.
* `totallyBounded_of_equicontinuous`: **Problem 1.5.1** (p. 40), the Arzelà–Ascoli deduction.
* `exists_pseudoMetric_of_asymptoticallyTight`, `asymptoticallyTight_iff_equicontinuous`:
  **Theorem 1.5.7** (p. 36), necessity and the equivalence.
* `asymptoticallyTight_iff_partition`, `asymptoticallyTight_iff_disjoint_partition`:
  **Theorem 1.5.6** (p. 35), necessity and the equivalence (with covers and with partitions).
* `asymptoticallyEquicontinuous_of_weakConv`: **Addendum 1.5.8** (p. 36), second statement.
* `exists_pseudoMetric_of_isTight`: **Lemma 1.5.9** (p. 38), first statement.
* `measure_eq_of_map_coordVec_eq`: **Lemma 1.5.3** (p. 34), "if" direction, for finite measures
  concentrated up to `ε` on compacts; `measure_eq_of_map_coordVec_eq_of_isTight` is the book's
  form. (The "only if" direction is immediate from `Measure.map` and is not stated.)
* `isBounded_of_equicontinuous`: Problem 1.5.1 (i).
* `sumLInf`, `isometry_sumLInf`, `exists_weakConv_sumLInf`: **Problem 1.5.3** (p. 40), without
  the clause on versions of `X`, `Y` with bounded sample paths.

Lemma 1.5.2 (both directions) is in `Weak.BoundedFunctionsMore`
(`asymptoticallyMeasurable_iff_coord`); the equivalences (i)–(iii) of Lemma 1.5.9 for the `L_p`
semimetrics `ρ_p` are in `Weak.LpSemimetric` (`tfae_lpSemimetric`).

Not formalized here: Example 1.5.1 (`C(T)` and the projection σ-field, which rests on
Problem 1.7.1, which is `borel_continuousMap_eq_iSup_comap` in `Weak.BallHilbertMore`), the
trivial converse of Lemma 1.5.3, Problem 1.5.1 (ii),
Problem 1.5.2, the versions clause of Problem 1.5.3, and the second sentence (versions with
bounded sample paths) of Theorem 1.5.4. The closing remark of Lemma 1.5.9 is in
`Weak.LpSemimetricCompact`, and Example 1.5.10 (Gaussian limits) in `Weak.GaussianLimit`.
Theorem 1.5.4 (first sentence), the sufficiency halves
of Theorems 1.5.6–1.5.7 and the first statement of Addendum 1.5.8 are in `Weak.LInfty`,
`Weak.TightMarginal` and `Weak.Marginals`.

## Deviations

The book's semimetric in the proof of Theorem 1.5.7 is `ρ = Σ_m 2^{-m} (ρ_m ∧ 1)` for an
increasing sequence of compacts `K_m`. Here a single totally bounded set
`K' = ⋃_m a_m K_m` with scalars `a_m = (1/2)^m / (1 + |R_m|)` (`R_m` a bound on the norms in
`K_m`) is used, and `ρ = ρ_{K'}`; then `a_m |z(s) − z(t)| ≤ ρ(s, t)` for `z ∈ K_m`. This scaling
device is the library's own; it gives the conclusions of the book, and the compacts need not be
increasing. The same device in Lemma 1.5.9 (`exists_pseudoMetric_of_ae_mem_iUnion`) makes almost
all paths of the law even `ρ`-Lipschitz.

Semimetrics on `T` are `PseudoMetricSpace T` structures, passed explicitly in existential
statements (`∃ m : PseudoMetricSpace T, …` with `letI := m`), matching the instance-based
`AsymptoticallyEquicontinuous` of `Weak.LInfty`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### The semimetric `ρ_K` -/

section EvalSemimetric

variable {T : Type*}

/-- The evaluation map `t ↦ (z ↦ z(t))` from `T` into `ℓ^∞(K)`, for a bounded `K ⊆ ℓ^∞(T)`. -/
noncomputable def evalLInf (K : Set (LInf T)) (hK : Bornology.IsBounded K) (t : T) : LInf K :=
  ⟨fun z => (z : LInf T) t, by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK
    refine memℓp_infty_iff.2 ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    show ‖(z : LInf T) t‖ ≤ C
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_norm _ t).trans (hC z z.2)⟩

theorem evalLInf_apply {K : Set (LInf T)} (hK : Bornology.IsBounded K) (t : T) (z : K) :
    evalLInf K hK t z = (z : LInf T) t := rfl

theorem abs_sub_le_norm_evalLInf {K : Set (LInf T)} (hK : Bornology.IsBounded K) {z : LInf T}
    (hz : z ∈ K) (s t : T) : |z s - z t| ≤ ‖evalLInf K hK s - evalLInf K hK t‖ :=
  abs_apply_sub_le (evalLInf K hK s) (evalLInf K hK t) ⟨z, hz⟩

theorem norm_evalLInf_sub_le {K : Set (LInf T)} (hK : Bornology.IsBounded K) {s t : T} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ z ∈ K, |z s - z t| ≤ c) : ‖evalLInf K hK s - evalLInf K hK t‖ ≤ c :=
  lp.norm_le_of_forall_le hc fun z => by
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    exact h z z.2

/-- **The semimetric `ρ_K(s, t) = sup_{z ∈ K} |z(s) − z(t)|`** on `T` (proof of Theorem 1.5.7,
p. 36, where `K = K_m`), as the pull-back of the uniform norm of `ℓ^∞(K)` along `evalLInf`. -/
noncomputable abbrev evalPseudoMetric (K : Set (LInf T)) (hK : Bornology.IsBounded K) :
    PseudoMetricSpace T :=
  PseudoMetricSpace.induced (evalLInf K hK) inferInstance

theorem evalPseudoMetric_dist {K : Set (LInf T)} (hK : Bornology.IsBounded K) (s t : T) :
    (evalPseudoMetric K hK).dist s t = ‖evalLInf K hK s - evalLInf K hK t‖ :=
  show dist (evalLInf K hK s) (evalLInf K hK t) = _ from dist_eq_norm _ _

/-- A bounded subset of a finite product of copies of `ℝ` is covered by finitely many
`e`-balls centered at its own points (finite dimensionality). -/
theorem exists_finite_near_of_bounded {κ α : Type*} [Fintype κ] (v : α → κ → ℝ) {R : ℝ}
    (hR : ∀ a c, |v a c| ≤ R) {e : ℝ} (he : 0 < e) :
    ∃ S : Set α, S.Finite ∧ ∀ a, ∃ b ∈ S, ∀ c, |v a c - v b c| < e := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨∅, finite_empty, fun a => isEmptyElim a⟩
  have hR0 : ∀ a, ‖v a‖ ≤ max R 0 := fun a =>
    (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun c => by
      rw [Real.norm_eq_abs]; exact (hR a c).trans (le_max_left _ _)
  have htb : TotallyBounded (range v) := by
    refine (isCompact_closedBall (0 : κ → ℝ) (max R 0)).totallyBounded.subset ?_
    rintro _ ⟨a, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hR0 a
  obtain ⟨F, hFs, hFfin, hcov⟩ := htb.exists_subset (dist_mem_uniformity he)
  have hpre : ∀ y ∈ F, ∃ b, v b = y := fun y hy => hFs hy
  choose! g hg using hpre
  refine ⟨g '' F, hFfin.image g, fun a => ?_⟩
  obtain ⟨y, hy, hay⟩ := mem_iUnion₂.1 (hcov (mem_range_self a))
  refine ⟨g y, mem_image_of_mem g hy, fun c => ?_⟩
  have hd : dist (v a) (v (g y)) < e := by rw [hg y hy]; exact hay
  have := (dist_le_pi_dist (v a) (v (g y)) c).trans_lt hd
  rwa [Real.dist_eq] at this

/-- The core of the total-boundedness claim in the proof of Theorem 1.5.7 (p. 36): if `K` is
totally bounded, then for every `ε > 0` finitely many points of `T` are `ρ_K`-within `ε` of
every point. The book covers `K` by balls around `z₁, …, z_k` and partitions `ℝ^k` into cubes;
here the finite-dimensional step is `exists_finite_near_of_bounded`. -/
theorem exists_finite_evalLInf_near {K : Set (LInf T)} (htb : TotallyBounded K)
    (hK : Bornology.IsBounded K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set T, S.Finite ∧ ∀ s, ∃ t ∈ S, ‖evalLInf K hK s - evalLInf K hK t‖ < ε := by
  classical
  set e := ε / 4 with he_def
  have he : 0 < e := by positivity
  obtain ⟨u, hu, hcov⟩ := Metric.totallyBounded_iff.1 htb e he
  set U := hu.toFinset
  set v : T → U → ℝ := fun t c => (c : LInf T) t
  have hR : ∀ t (c : U), |v t c| ≤ ∑ c : U, ‖(c : LInf T)‖ := fun t c =>
    (abs_apply_le_norm _ t).trans (Finset.single_le_sum (f := fun c : U => ‖(c : LInf T)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ c))
  obtain ⟨S, hS, hnear⟩ := exists_finite_near_of_bounded v hR he
  refine ⟨S, hS, fun s => ?_⟩
  obtain ⟨t, ht, hst⟩ := hnear s
  refine ⟨t, ht, lt_of_le_of_lt (norm_evalLInf_sub_le hK (c := 3 * e) (by positivity)
    fun z hz => ?_) (by rw [he_def]; linarith)⟩
  obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hcov hz)
  have h1 := abs_apply_sub_le z c s
  have h2 := abs_apply_sub_le z c t
  have h3 := hst ⟨c, hu.mem_toFinset.2 hc⟩
  rw [← dist_eq_norm] at h1 h2
  have hzc' : dist z c < e := hzc
  simp only [v] at h3
  calc |z s - z t| ≤ |z s - c s| + |c s - c t| + |c t - z t| := by
        have := abs_sub_le (z s) (c s) (z t)
        have := abs_sub_le (c s) (c t) (z t)
        linarith
    _ ≤ e + e + e := by
        rw [abs_sub_comm (c t)]
        exact add_le_add (add_le_add (h1.trans hzc'.le) h3.le) (h2.trans hzc'.le)
    _ = 3 * e := by ring

/-- **`T` is `ρ_K`-totally bounded** when `K ⊆ ℓ^∞(T)` is totally bounded (proof of
Theorem 1.5.7, p. 36, for `K = K_m` compact). -/
theorem totallyBounded_evalPseudoMetric {K : Set (LInf T)} (htb : TotallyBounded K)
    (hK : Bornology.IsBounded K) :
    @TotallyBounded T (evalPseudoMetric K hK).toUniformSpace univ := by
  let _ := evalPseudoMetric K hK
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨S, hS, hnear⟩ := exists_finite_evalLInf_near htb hK hε
  refine ⟨S, hS, fun s _ => ?_⟩
  obtain ⟨t, ht, hst⟩ := hnear s
  exact mem_iUnion₂.2 ⟨t, ht, show dist s t < ε by rw [evalPseudoMetric_dist]; exact hst⟩

end EvalSemimetric

/-! ### Problem 1.5.1: Arzelà–Ascoli in `ℓ^∞(T)` -/

section ArzelaAscoli

variable {T : Type*} [PseudoMetricSpace T]

/-- **Problem 1.5.1 (i)** (p. 40): on a totally bounded semimetric space `T`, a set
`K ⊆ ℓ^∞(T)` that is pointwise bounded and satisfies `|z(s) − z(t)| < ε` whenever
`ρ(s, t) < δ`, for one pair `ε, δ` and every `z ∈ K`, is uniformly bounded. Only `δ > 0` is
required (no sign condition on `ε`). -/
theorem isBounded_of_equicontinuous (hT : TotallyBounded (univ : Set T)) {K : Set (LInf T)}
    {ε δ : ℝ} (hδ : 0 < δ) (heq : ∀ z ∈ K, ∀ s t, dist s t < δ → |z s - z t| < ε)
    (hpt : ∀ t, ∃ C, ∀ z ∈ K, |z t| ≤ C) : Bornology.IsBounded K := by
  classical
  obtain ⟨u, hu, hcov⟩ := Metric.totallyBounded_iff.1 hT δ hδ
  set U := hu.toFinset
  choose C hC using hpt
  refine isBounded_iff_forall_norm_le.2 ⟨∑ c ∈ U, |C c| + |ε|, fun z hz => ?_⟩
  refine lp.norm_le_of_forall_le (by positivity) fun s => ?_
  obtain ⟨c, hc, hsc⟩ := mem_iUnion₂.1 (hcov (mem_univ s))
  have h1 := heq z hz s c hsc
  have h2 := (hC c z hz).trans (le_abs_self (C c))
  have h3 : |C c| ≤ ∑ c ∈ U, |C c| :=
    Finset.single_le_sum (f := fun c => |C c|) (fun _ _ => abs_nonneg _) (hu.mem_toFinset.2 hc)
  rw [Real.norm_eq_abs]
  calc |z s| ≤ |z s - z c| + |z c| := by
        have := abs_sub_abs_le_abs_sub (z s) (z c); linarith
    _ ≤ ∑ c ∈ U, |C c| + |ε| := by linarith [le_abs_self ε]

/-- **The Arzelà–Ascoli theorem in `ℓ^∞(T)`** (Problem 1.5.1, p. 40, the deduction): on a
totally bounded semimetric space `T`, a uniformly bounded, uniformly equicontinuous subset of
`ℓ^∞(T)` is totally bounded. (Part (ii) of the problem, with centres of the covering balls in
`UC(T, ρ)`, is not formalized; the centres here are members of `K`.) -/
theorem totallyBounded_of_equicontinuous (hT : TotallyBounded (univ : Set T))
    {K : Set (LInf T)} (hb : ∃ C, ∀ z ∈ K, ‖z‖ ≤ C)
    (heq : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ s t, dist s t < δ → |z s - z t| ≤ ε) :
    TotallyBounded K := by
  classical
  obtain ⟨C, hC⟩ := hb
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  set e := ε / 4 with he_def
  have he : 0 < e := by positivity
  obtain ⟨δ, hδ, hδK⟩ := heq e he
  obtain ⟨u, hu, hcov⟩ := Metric.totallyBounded_iff.1 hT δ hδ
  set U := hu.toFinset
  set v : K → U → ℝ := fun z c => (z : LInf T) c
  have hR : ∀ z (c : U), |v z c| ≤ C := fun z c => (abs_apply_le_norm _ _).trans (hC z z.2)
  obtain ⟨S, hS, hnear⟩ := exists_finite_near_of_bounded v hR he
  refine ⟨Subtype.val '' S, hS.image _, fun z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hnear ⟨z, hz⟩
  refine mem_iUnion₂.2 ⟨w, mem_image_of_mem _ hw, ?_⟩
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (C := 3 * e) (by positivity) fun t => ?_)
    (by rw [he_def]; linarith)
  obtain ⟨c, hc, htc⟩ := mem_iUnion₂.1 (hcov (mem_univ t))
  have h1 := hδK z hz t c htc
  have h2 := hδK w w.2 t c htc
  have h3 := hzw ⟨c, hu.mem_toFinset.2 hc⟩
  simp only [v] at h3
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
  calc |z t - (w : LInf T) t| ≤ |z t - z c| + |z c - (w : LInf T) c| +
        |(w : LInf T) c - (w : LInf T) t| := by
        have := abs_sub_le (z t) (z c) ((w : LInf T) t)
        have := abs_sub_le (z c) ((w : LInf T) c) ((w : LInf T) t)
        linarith
    _ ≤ e + e + e := by
        rw [abs_sub_comm ((w : LInf T) c)]
        exact add_le_add (add_le_add h1 h3.le) h2
    _ = 3 * e := by ring

end ArzelaAscoli

/-! ### A single totally bounded set from a sequence of compacts -/

section Scaled

variable {T : Type*}

/-- The scaled union `⋃_m a_m K_m`. -/
def scaledUnion (K : ℕ → Set (LInf T)) (a : ℕ → ℝ) : Set (LInf T) :=
  ⋃ m, (fun z => a m • z) '' K m

theorem smul_mem_scaledUnion {K : ℕ → Set (LInf T)} (a : ℕ → ℝ) {m : ℕ} {z : LInf T}
    (hz : z ∈ K m) : a m • z ∈ scaledUnion K a :=
  mem_iUnion.2 ⟨m, mem_image_of_mem _ hz⟩

/-- **Scaling a sequence of compacts into one totally bounded set** (the library's device that
replaces the sum `Σ_m 2^{-m} (ρ_m ∧ 1)` in the proof of Theorem 1.5.7, p. 36): for compacts
`K_m ⊆ ℓ^∞(T)` there are `a_m > 0` such that `⋃_m a_m K_m` is bounded and totally bounded. -/
theorem exists_scaledUnion_totallyBounded {K : ℕ → Set (LInf T)} (hK : ∀ m, IsCompact (K m)) :
    ∃ a : ℕ → ℝ, (∀ m, 0 < a m) ∧ TotallyBounded (scaledUnion K a) ∧
      Bornology.IsBounded (scaledUnion K a) := by
  have hR := fun m => isBounded_iff_forall_norm_le.1 (hK m).isBounded
  choose R hR using hR
  set a : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ m / (1 + |R m|) with ha_def
  have ha : ∀ m, 0 < a m := fun m => by positivity
  have hsmall : ∀ m, ∀ z ∈ K m, ‖a m • z‖ ≤ (1 / 2 : ℝ) ^ m := by
    intro m z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha m)]
    have h1 : ‖z‖ ≤ 1 + |R m| := (hR m z hz).trans (by linarith [le_abs_self (R m)])
    calc a m * ‖z‖ ≤ a m * (1 + |R m|) := mul_le_mul_of_nonneg_left h1 (ha m).le
      _ = (1 / 2 : ℝ) ^ m := by rw [ha_def]; field_simp
  have hmem : ∀ w ∈ scaledUnion K a, ∃ m, ∃ z ∈ K m, w = a m • z := by
    intro w hw
    obtain ⟨m, z, hz, rfl⟩ := mem_iUnion.1 hw
    exact ⟨m, z, hz, rfl⟩
  refine ⟨a, ha, Metric.totallyBounded_iff.2 fun ε hε => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hC : IsCompact (⋃ m ∈ Finset.range M, (fun z => a m • z) '' K m) :=
      (Finset.range M).isCompact_biUnion fun m _ => (hK m).image (continuous_const_smul _)
    obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hC.totallyBounded ε hε
    refine ⟨insert 0 t, ht.insert 0, fun w hw => ?_⟩
    obtain ⟨m, z, hz, rfl⟩ := hmem w hw
    rcases lt_or_ge m M with hmM | hMm
    · obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.1
        (hcov (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hmM, mem_image_of_mem _ hz⟩))
      exact mem_iUnion₂.2 ⟨c, mem_insert_of_mem _ hc, hwc⟩
    · refine mem_iUnion₂.2 ⟨0, mem_insert _ _, ?_⟩
      rw [mem_ball, dist_zero_right]
      exact ((hsmall m z hz).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hMm)).trans_lt
        hM
  · refine isBounded_iff_forall_norm_le.2 ⟨1, fun w hw => ?_⟩
    obtain ⟨m, z, hz, rfl⟩ := hmem w hw
    exact (hsmall m z hz).trans (pow_le_one₀ (by norm_num) (by norm_num))

/-- Members of `K_m` are `ρ`-Lipschitz with constant `1 / a_m` for `ρ = ρ_{⋃ a_m K_m}`. -/
theorem mul_abs_sub_le_norm_evalLInf {K : ℕ → Set (LInf T)} {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (hb : Bornology.IsBounded (scaledUnion K a)) {m : ℕ} {z : LInf T} (hz : z ∈ K m) (s t : T) :
    a m * |z s - z t| ≤ ‖evalLInf _ hb s - evalLInf _ hb t‖ := by
  have := abs_sub_le_norm_evalLInf hb (smul_mem_scaledUnion a hz) s t
  rwa [FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
    abs_mul, abs_of_pos (ha m)] at this

end Scaled

/-! ### Theorem 1.5.7: necessity -/

section Necessity

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- **Theorem 1.5.7, necessity** (p. 36): if `Xα : Ωα → ℓ^∞(T)` is asymptotically tight, there
is a semimetric `ρ` on `T` for which `T` is totally bounded and `Xα` is asymptotically uniformly
`ρ`-equicontinuous in probability. (The construction of `ρ` deviates from the book's sum; see
the module docstring.) -/
theorem exists_pseudoMetric_of_asymptoticallyTight (h : AsymptoticallyTight μ X l) :
    ∃ m : PseudoMetricSpace T, (letI := m; TotallyBounded (univ : Set T)) ∧
      (letI := m; AsymptoticallyEquicontinuous μ X l) := by
  have hK := fun m : ℕ => h (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose K hKc hKlim using hK
  obtain ⟨a, ha, htb, hb⟩ := exists_scaledUnion_totallyBounded hKc
  refine ⟨evalPseudoMetric _ hb, totallyBounded_evalPseudoMetric htb hb, ?_⟩
  intro ε η hε hη
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  refine ⟨a m * (ε / 3), mul_pos (ha m) (by positivity),
    lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hη).2 hm)⟩
  refine (limsup_mono_ennreal fun i => measure_mono ?_).trans (hKlim m (ε / 3) (by positivity))
  rintro ω ⟨s, t, hst, hgt⟩
  show X i ω ∉ thickening (ε / 3) (K m)
  intro hin
  obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.1 hin
  have hkey := mul_abs_sub_le_norm_evalLInf ha hb hz s t
  rw [← evalPseudoMetric_dist hb] at hkey
  have hzst : |z s - z t| < ε / 3 :=
    lt_of_mul_lt_mul_left (hkey.trans_lt hst) (ha m).le
  have h1 := abs_apply_sub_le (X i ω) z s
  have h2 := abs_apply_sub_le (X i ω) z t
  rw [← dist_eq_norm] at h1 h2
  have h3 : |X i ω s - X i ω t| ≤ |X i ω s - z s| + |z s - z t| + |z t - X i ω t| := by
    have := abs_sub_le (X i ω s) (z s) (X i ω t)
    have := abs_sub_le (z s) (z t) (X i ω t)
    linarith
  rw [abs_sub_comm (z t)] at h3
  linarith

/-- **Theorem 1.5.7** (p. 36): a net `Xα : Ωα → ℓ^∞(T)` is asymptotically tight if and only if
every coordinate `Xα(t)` is asymptotically tight in `ℝ` and there is a semimetric `ρ` on `T`
for which `T` is totally bounded and `Xα` is asymptotically uniformly `ρ`-equicontinuous in
probability. -/
theorem asymptoticallyTight_iff_equicontinuous :
    AsymptoticallyTight μ X l ↔ (∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l) ∧
      ∃ m : PseudoMetricSpace T, (letI := m; TotallyBounded (univ : Set T)) ∧
        (letI := m; AsymptoticallyEquicontinuous μ X l) := by
  constructor
  · intro h
    refine ⟨fun t => ?_, exists_pseudoMetric_of_asymptoticallyTight h⟩
    exact AsymptoticallyTight.comp_continuous (F := ℝ) (g := fun z : LInf T => z t) h
      (continuous_apply_linf t)
  · rintro ⟨hcoord, m, htb, heq⟩
    let _ := m
    exact asymptoticallyTight_of_equicontinuous htb hcoord heq

end Necessity

/-! ### Theorem 1.5.6: necessity -/

section PartitionNecessity

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- Asymptotic uniform equicontinuity for a totally bounded semimetric gives the
finite-approximation condition (1.5.5): cover `T` by finitely many `δ/2`-balls (proof of
Theorem 1.5.7, "⇐", p. 36). -/
theorem partitionCondition_of_equicontinuous [PseudoMetricSpace T]
    (hT : TotallyBounded (univ : Set T)) (heq : AsymptoticallyEquicontinuous μ X l) :
    PartitionCondition μ X l := by
  classical
  intro ε η hε hη
  obtain ⟨δ, hδ, hlim⟩ := heq ε η hε hη
  obtain ⟨u, hu, hcov⟩ := Metric.totallyBounded_iff.1 hT (δ / 2) (half_pos hδ)
  set S := hu.toFinset
  let e := S.equivFin
  refine ⟨S.card, fun j => ball (e.symm j : T) (δ / 2), fun t => ?_, lt_of_le_of_lt ?_ hlim⟩
  · obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hcov (mem_univ t))
    exact ⟨e ⟨s, hu.mem_toFinset.2 hs⟩, by simpa using hts⟩
  · refine limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_
    obtain ⟨j, s, hs, t, ht, hst⟩ := hω
    refine ⟨s, t, ?_, hst⟩
    calc dist s t ≤ dist s (e.symm j) + dist t (e.symm j) := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (mem_ball.1 hs) (mem_ball.1 ht)
      _ = δ := add_halves δ

/-- **Theorem 1.5.6** (p. 35), with finite covers of `T` in condition (1.5.5): a net
`Xα : Ωα → ℓ^∞(T)` is asymptotically tight iff its coordinates are asymptotically tight and
(1.5.5) holds. Necessity goes through Theorem 1.5.7, as in the book. -/
theorem asymptoticallyTight_iff_partition :
    AsymptoticallyTight μ X l ↔ (∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l) ∧
      PartitionCondition μ X l := by
  refine ⟨fun h => ?_, fun h => asymptoticallyTight_of_partition h.1 h.2⟩
  obtain ⟨hcoord, m, htb, heq⟩ := asymptoticallyTight_iff_equicontinuous.1 h
  let _ := m
  exact ⟨hcoord, partitionCondition_of_equicontinuous htb heq⟩

/-- Disjointification of a finite cover: `P' j = P j \ ⋃_{i < j} P i`. -/
theorem exists_disjoint_refinement {k : ℕ} {P : Fin k → Set T} (hcov : ∀ t, ∃ j, t ∈ P j) :
    ∃ P' : Fin k → Set T, (∀ t, ∃ j, t ∈ P' j) ∧ Pairwise (fun i j => Disjoint (P' i) (P' j)) ∧
      ∀ j, P' j ⊆ P j := by
  classical
  refine ⟨fun j => {t | t ∈ P j ∧ ∀ i < j, t ∉ P i}, fun t => ?_, fun i j hij => ?_,
    fun j t ht => ht.1⟩
  · have hne : (Finset.univ.filter fun j => t ∈ P j).Nonempty := by
      obtain ⟨j, hj⟩ := hcov t
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    set j := (Finset.univ.filter fun j => t ∈ P j).min' hne
    refine ⟨j, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun i hij hi => ?_⟩
    have hi' : i ∈ Finset.univ.filter (fun j => t ∈ P j) := by simpa using hi
    have := Finset.min'_le _ i hi'
    exact absurd hij (not_lt.2 this)
  · refine Set.disjoint_left.2 fun t hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 i h hi.1
    · exact hi.2 j h hj.1

/-- **Theorem 1.5.6** (p. 35), with partitions as in the book: a net `Xα : Ωα → ℓ^∞(T)` is
asymptotically tight iff its coordinates are asymptotically tight and for all `ε, η > 0` there
is a finite partition `T = ⋃ Tⱼ` (pairwise disjoint pieces) with
`limsup P*(sup_j sup_{s,t ∈ Tⱼ} |Xα(s) − Xα(t)| > ε) < η`. -/
theorem asymptoticallyTight_iff_disjoint_partition :
    AsymptoticallyTight μ X l ↔ (∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l) ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ (k : ℕ) (P : Fin k → Set T), (∀ t, ∃ j, t ∈ P j) ∧
        Pairwise (fun i j => Disjoint (P i) (P j)) ∧
        limsup (fun i => μ i {ω | OscEvent P ε (X i ω)}) l < ENNReal.ofReal η := by
  rw [asymptoticallyTight_iff_partition]
  refine and_congr_right fun _ => ⟨fun h ε η hε hη => ?_, fun h ε η hε hη => ?_⟩
  · obtain ⟨k, P, hcov, hlim⟩ := h ε η hε hη
    obtain ⟨P', hcov', hdisj, hsub⟩ := exists_disjoint_refinement hcov
    refine ⟨k, P', hcov', hdisj, lt_of_le_of_lt (limsup_mono_ennreal fun i =>
      measure_mono fun ω hω => ?_) hlim⟩
    obtain ⟨j, s, hs, t, ht, hst⟩ := hω
    exact ⟨j, s, hsub j hs, t, hsub j ht, hst⟩
  · obtain ⟨k, P, hcov, -, hlim⟩ := h ε η hε hη
    exact ⟨k, P, hcov, hlim⟩

end PartitionNecessity

/-! ### Addendum 1.5.8 and Lemma 1.5.9: semimetrics for limits -/

section Limits

variable {T : Type*}

/-- For a measurable `K` and a probability measure, `ν(K) ≥ 1 − ε` gives `ν(Kᶜ) ≤ ε`. -/
theorem measure_compl_le_of_ofReal_one_sub_le {D : Type*} [MeasurableSpace D] {ν : Measure D}
    [IsProbabilityMeasure ν] {K : Set D} (hK : MeasurableSet K) {ε : ℝ}
    (h : ENNReal.ofReal (1 - ε) ≤ ν K) : ν Kᶜ ≤ ENNReal.ofReal ε := by
  rw [prob_compl_eq_one_sub hK, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (ε + (1 - ε)) := by simp
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ε + ν K := by gcongr

/-- A tight Borel probability measure (in the form used by `weakConv_tight_iff`) concentrates on
a countable union of compacts. -/
theorem exists_compacts_of_isTight {D : Type*} [MetricSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) :
    ∃ K : ℕ → Set D, (∀ m, IsCompact (K m)) ∧ ∀ᵐ z ∂ν, ∃ m, z ∈ K m := by
  have h := fun m : ℕ => hν (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose K hKc hKν using h
  refine ⟨K, hKc, ae_iff.2 ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  rw [zero_add]
  calc ν {z | ¬∃ m, z ∈ K m} ≤ ν (K m)ᶜ := measure_mono fun z hz hzm => hz ⟨m, hzm⟩
    _ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
        measure_compl_le_of_ofReal_one_sub_le (hKc m).isClosed.measurableSet (hKν m)
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hm.le
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- **Lemma 1.5.9, first statement, in general form**: if a measure `ν` on `ℓ^∞(T)` concentrates
on a countable union of compacts (for instance a tight Borel law), there is a semimetric `ρ` on
`T` for which `T` is totally bounded and `ν`-almost every path is `ρ`-Lipschitz (in particular
uniformly `ρ`-continuous). The book (p. 38) derives the first statement from Addendum 1.5.8; this
direct construction gives Lipschitz paths, which is stronger. -/
theorem exists_pseudoMetric_of_ae_mem_iUnion {ν : Measure (LInf T)} {K : ℕ → Set (LInf T)}
    (hK : ∀ m, IsCompact (K m)) (hν : ∀ᵐ z ∂ν, ∃ m, z ∈ K m) :
    ∃ m : PseudoMetricSpace T, (letI := m; TotallyBounded (univ : Set T)) ∧
      ∀ᵐ z ∂ν, ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, |z s - z t| ≤ C * m.dist s t := by
  obtain ⟨a, ha, htb, hb⟩ := exists_scaledUnion_totallyBounded hK
  refine ⟨evalPseudoMetric _ hb, totallyBounded_evalPseudoMetric htb hb, ?_⟩
  filter_upwards [hν] with z ⟨m, hzm⟩
  refine ⟨1 / a m, by have := ha m; positivity, fun s t => ?_⟩
  rw [evalPseudoMetric_dist hb, one_div, ← div_eq_inv_mul, le_div_iff₀ (ha m), mul_comm]
  exact mul_abs_sub_le_norm_evalLInf ha hb hzm s t

/-- **Lemma 1.5.9, first statement** (p. 38): for a tight Borel probability measure `ν` on
`ℓ^∞(T)` there is a semimetric on `T` for which `T` is totally bounded and almost all paths are
uniformly continuous (indeed Lipschitz). -/
theorem exists_pseudoMetric_of_isTight {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) :
    ∃ m : PseudoMetricSpace T, (letI := m; TotallyBounded (univ : Set T)) ∧
      ∀ᵐ z ∂ν, (letI := m; UniformContinuous fun t => z t) := by
  obtain ⟨K, hK, hae⟩ := exists_compacts_of_isTight hν
  obtain ⟨m, htb, hlip⟩ := exists_pseudoMetric_of_ae_mem_iUnion hK hae
  refine ⟨m, htb, ?_⟩
  filter_upwards [hlip] with z ⟨C, hC0, hC⟩
  let _ := m
  refine Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε / (C + 1), by positivity,
    fun {s t} hst => ?_⟩
  rw [Real.dist_eq]
  calc |z s - z t| ≤ C * dist s t := hC s t
    _ ≤ (C + 1) * dist s t := by nlinarith [dist_nonneg (x := s) (y := t)]
    _ < (C + 1) * (ε / (C + 1)) := by gcongr
    _ = ε := by field_simp

variable [PseudoMetricSpace T]

/-- The uniformly continuous functions form a closed subset of `ℓ^∞(T)`. -/
theorem isClosed_setOf_uniformContinuous :
    IsClosed {z : LInf T | UniformContinuous fun t => z t} := by
  refine isClosed_of_closure_subset fun z hz => ?_
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hwδ⟩ := Metric.uniformContinuous_iff.1 (show UniformContinuous fun t => w t
    from hw) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {s t} hst => ?_⟩
  have h1 := abs_apply_sub_le z w s
  have h2 := abs_apply_sub_le z w t
  rw [← dist_eq_norm] at h1 h2
  have h3 := hwδ hst
  rw [Real.dist_eq] at h3 ⊢
  have : |z s - z t| ≤ |z s - w s| + |w s - w t| + |w t - z t| := by
    have := abs_sub_le (z s) (w s) (z t)
    have := abs_sub_le (w s) (w t) (z t)
    linarith
  rw [abs_sub_comm (w t)] at this
  linarith

/-- A compact set of uniformly continuous functions in `ℓ^∞(T)` is uniformly equicontinuous
(proof of Addendum 1.5.8, p. 37). -/
theorem exists_delta_of_isCompact {K : Set (LInf T)} (hK : IsCompact K)
    (hU : ∀ z ∈ K, UniformContinuous fun t => z t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ s t, dist s t < δ → |z s - z t| < ε := by
  obtain ⟨u, huK, hu, hcov⟩ := finite_cover_balls_of_compact hK (show 0 < ε / 3 by positivity)
  have hmem : (⋂ c ∈ u, {p : T × T | dist (c p.1) (c p.2) < ε / 3}) ∈ uniformity T :=
    (biInter_mem hu).2 fun c hc => hU c (huK hc) (dist_mem_uniformity (show 0 < ε / 3 by positivity))
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_uniformity_dist.1 hmem
  refine ⟨δ, hδ, fun z hz s t hst => ?_⟩
  obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hcov hz)
  have h3 := mem_iInter₂.1 (hδu hst) c hc
  simp only [mem_ofPred_eq, Real.dist_eq] at h3
  have h1 := abs_apply_sub_le z c s
  have h2 := abs_apply_sub_le z c t
  rw [← dist_eq_norm] at h1 h2
  have hzc' : dist z c < ε / 3 := hzc
  have : |z s - z t| ≤ |z s - c s| + |c s - c t| + |c t - z t| := by
    have := abs_sub_le (z s) (c s) (z t)
    have := abs_sub_le (c s) (c t) (z t)
    linarith
  rw [abs_sub_comm (c t)] at this
  linarith

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {X : ∀ i, Ω i → LInf T}

/-- **Addendum 1.5.8, second statement** (p. 36): if `Xα ⇝ ν` with `ν` a tight Borel probability
measure on `ℓ^∞(T)` and `ν`-almost all paths are uniformly continuous for the semimetric of `T`,
then `Xα` is asymptotically uniformly equicontinuous in probability for that semimetric. Total
boundedness of `T` is not needed for this implication (with it, the conditions of
Theorem 1.5.7 hold for this `ρ`). The book assumes `Xα` asymptotically tight and the limit
tight; here tightness of `ν` is assumed instead, which is equivalent given `Xα ⇝ ν`
(Lemma 1.3.8 (ii), `WeakConv.asymptoticallyTight_of_isTight`). -/
theorem asymptoticallyEquicontinuous_of_weakConv {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : WeakConv μ X l ν) (hpath : ∀ᵐ z ∂ν, UniformContinuous fun t => z t) :
    AsymptoticallyEquicontinuous μ X l := by
  intro ε η hε hη
  obtain ⟨K, hK, hKν⟩ := hν (η / 2) (half_pos hη)
  set U := {z : LInf T | UniformContinuous fun t => z t}
  have hUc : ν Uᶜ = 0 := ae_iff.1 hpath
  have hK' : IsCompact (K ∩ U) := hK.inter_right isClosed_setOf_uniformContinuous
  have hK'ν : ENNReal.ofReal (1 - η / 2) ≤ ν (K ∩ U) := by rwa [measure_inter_conull hUc]
  obtain ⟨δ, hδ, hδK⟩ := exists_delta_of_isCompact hK' (fun z hz => hz.2)
    (show 0 < ε / 3 by positivity)
  refine ⟨δ, hδ, lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη))⟩
  have hF : IsClosed (thickening (ε / 3) (K ∩ U))ᶜ := isOpen_thickening.isClosed_compl
  refine (limsup_mono_ennreal fun i => measure_mono ?_).trans
    ((h.limsup_measure_le_of_isClosed hF).trans ?_)
  · rintro ω ⟨s, t, hst, hgt⟩ hin
    obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.1 hin
    have h3 := hδK z hz s t hst
    have h1 := abs_apply_sub_le (X i ω) z s
    have h2 := abs_apply_sub_le (X i ω) z t
    rw [← dist_eq_norm] at h1 h2
    have : |X i ω s - X i ω t| ≤ |X i ω s - z s| + |z s - z t| + |z t - X i ω t| := by
      have := abs_sub_le (X i ω s) (z s) (X i ω t)
      have := abs_sub_le (z s) (z t) (X i ω t)
      linarith
    rw [abs_sub_comm (z t)] at this
    linarith
  · refine (measure_mono (compl_subset_compl.2 (self_subset_thickening (by positivity) _))).trans
      ?_
    exact measure_compl_le_of_ofReal_one_sub_le hK'.isClosed.measurableSet hK'ν

end Limits

/-! ### Lemma 1.5.3: tight laws are determined by their marginals -/

section Marginals

open scoped BoundedContinuousFunction

variable {T : Type*}

/-- The approximation estimate behind Lemma 1.5.3: if `ν(Kᶜ) ≤ ε`, `f` varies by less than `ε`
within `θ` of `K`, and the members of `K` oscillate by at most `δ < θ` on the pieces of a cover,
then `|∫ f dν − ∫ f(step(z(c₁), …, z(c_k))) dν(z)| ≤ ε ν(ℓ^∞(T)) + 2‖f‖ε`. -/
theorem abs_integral_sub_integral_step_le {ν : Measure (LInf T)} [IsFiniteMeasure ν]
    (f : LInf T →ᵇ ℝ) {K : Set (LInf T)} (hKm : MeasurableSet K) {ε θ δ : ℝ} (hε : 0 < ε)
    (hνK : ν Kᶜ ≤ ENNReal.ofReal ε)
    (hθ : ∀ z ∈ K, ∀ w w' : LInf T, dist w z < θ → dist w' z < θ → |f w - f w'| < ε)
    (hδ : 0 ≤ δ) (hδθ : δ < θ) {k : ℕ} {P : Fin k → Set T} {jf : T → Fin k}
    (hjf : ∀ t, t ∈ P (jf t)) {c : Fin k → T} (hc : ∀ t, c (jf t) ∈ P (jf t))
    (hosc : ∀ z ∈ K, ∀ j, ∀ s ∈ P j, ∀ t ∈ P j, |z s - z t| ≤ δ) :
    |∫ z, f z ∂ν - ∫ z, f (realStep jf (coordVec c z)) ∂ν| ≤
      ε * ν.real univ + 2 * ‖f‖ * ε := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hδ hδθ
  set g : LInf T →ᵇ ℝ := f.compContinuous
    ⟨fun z => realStep jf (coordVec c z), (continuous_realStep jf).comp (continuous_coordVec c)⟩
  have hbound : ∀ z, ‖f z - g z‖ ≤ ε + Kᶜ.indicator (fun _ => 2 * ‖f‖) z := by
    intro z
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ K
    · rw [indicator_of_notMem (show z ∉ Kᶜ from fun h => h hz), add_zero]
      have hnear := norm_sub_realStep_coordVec_le hjf hc hδ (hosc z hz)
      refine (hθ z hz z _ (by rw [dist_self]; exact hθ0) ?_).le
      rw [dist_comm, dist_eq_norm]; exact hnear.trans_lt hδθ
    · rw [indicator_of_mem (show z ∈ Kᶜ from hz)]
      have h1 := f.norm_coe_le_norm z
      have h2 := f.norm_coe_le_norm (realStep jf (coordVec c z))
      rw [Real.norm_eq_abs] at h1 h2
      have : |f z - g z| ≤ |f z| + |g z| := abs_sub _ _
      have hg : g z = f (realStep jf (coordVec c z)) := rfl
      rw [hg] at this
      rw [hg]
      linarith
  have hint : Integrable (fun z => ε + Kᶜ.indicator (fun _ => 2 * ‖f‖) z) ν :=
    (integrable_const _).add ((integrable_const _).indicator hKm.compl)
  have h := norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hKm.compl),
    integral_const, integral_indicator_const _ hKm.compl, smul_eq_mul, smul_eq_mul,
    integral_sub (f.integrable ν) (g.integrable ν), Real.norm_eq_abs] at h
  have hνr : ν.real Kᶜ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hνK
  have hf0 : 0 ≤ 2 * ‖f‖ := by positivity
  calc _ = |∫ z, f z ∂ν - ∫ z, g z ∂ν| := rfl
    _ ≤ ν.real univ * ε + ν.real Kᶜ * (2 * ‖f‖) := h
    _ ≤ ε * ν.real univ + 2 * ‖f‖ * ε := by nlinarith

/-- **Lemma 1.5.3, "if" direction, general form** (p. 34): two finite Borel measures on
`ℓ^∞(T)`, each concentrated up to `ε` on a compact for every `ε > 0`, are equal as soon as all
their finite-dimensional marginals are. (The book states it for tight Borel measurable maps,
i.e. probability laws; its "only if" direction is immediate from `Measure.map` and is not
stated.) -/
theorem measure_eq_of_map_coordVec_eq {ν₁ ν₂ : Measure (LInf T)} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂]
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ν₁ Kᶜ ≤ ENNReal.ofReal ε)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ν₂ Kᶜ ≤ ENNReal.ofReal ε)
    (hmarg : ∀ k (c : Fin k → T), ν₁.map (coordVec c) = ν₂.map (coordVec c)) : ν₁ = ν₂ := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · -- `ℓ^∞(∅)` is a point; compare total masses through the empty marginal
    have hsub : Subsingleton (LInf T) := ⟨fun z w => lp.ext (funext fun t => isEmptyElim t)⟩
    have huniv : ν₁ univ = ν₂ univ := by
      have := congrArg (fun L : Measure (EuclideanSpace ℝ (Fin 0)) => L univ)
        (hmarg 0 Fin.elim0)
      simpa [Measure.map_apply (continuous_coordVec _).measurable MeasurableSet.univ] using this
    ext s _
    rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    · have : s = univ := eq_univ_of_forall fun w => Subsingleton.elim z w ▸ hz
      rw [this, huniv]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  set A := ∫ z, f z ∂ν₁
  set B := ∫ z, f z ∂ν₂
  have key : ∀ ε : ℝ, 0 < ε → |A - B| ≤ ε * (ν₁.real univ + ν₂.real univ + 4 * ‖f‖) := by
    intro ε hε
    obtain ⟨K₁, hK₁, hν₁⟩ := h₁ ε hε
    obtain ⟨K₂, hK₂, hν₂⟩ := h₂ ε hε
    set K := K₁ ∪ K₂
    have hK : IsCompact K := hK₁.union hK₂
    have hν₁K : ν₁ Kᶜ ≤ ENNReal.ofReal ε :=
      (measure_mono (compl_subset_compl.2 subset_union_left)).trans hν₁
    have hν₂K : ν₂ Kᶜ ≤ ENNReal.ofReal ε :=
      (measure_mono (compl_subset_compl.2 subset_union_right)).trans hν₂
    obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact f.continuous hK hε
    obtain ⟨k, P, hcov, hosc⟩ := exists_partition_osc_le hK (half_pos hθ0)
    let jf : T → Fin k := fun t => (hcov t).choose
    have hjf : ∀ t, t ∈ P (jf t) := fun t => (hcov t).choose_spec
    let c : Fin k → T := fun j => if h : (P j).Nonempty then h.some else Classical.arbitrary T
    have hc : ∀ t, c (jf t) ∈ P (jf t) := fun t => by
      have h : (P (jf t)).Nonempty := ⟨t, hjf t⟩
      simp only [c]
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact h.some_mem
    have e₁ := abs_integral_sub_integral_step_le f hK.isClosed.measurableSet hε hν₁K hθ
      (half_pos hθ0).le (half_lt_self hθ0) hjf hc hosc
    have e₂ := abs_integral_sub_integral_step_le f hK.isClosed.measurableSet hε hν₂K hθ
      (half_pos hθ0).le (half_lt_self hθ0) hjf hc hosc
    have hm : Measurable (coordVec c) := (continuous_coordVec c).measurable
    have hsame : ∫ z, f (realStep jf (coordVec c z)) ∂ν₁ =
        ∫ z, f (realStep jf (coordVec c z)) ∂ν₂ := by
      have hg : Continuous fun v => f (realStep jf v) :=
        f.continuous.comp (continuous_realStep jf)
      rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable,
        ← integral_map hm.aemeasurable hg.aestronglyMeasurable, hmarg k c]
    rw [hsame] at e₁
    set M := ∫ z, f (realStep jf (coordVec c z)) ∂ν₂
    change |A - M| ≤ _ at e₁
    change |B - M| ≤ _ at e₂
    have h3 := abs_sub_le A M B
    rw [abs_sub_comm M B] at h3
    nlinarith
  by_contra hne
  have hpos : 0 < |A - B| := abs_pos.2 (sub_ne_zero.2 hne)
  set C := ν₁.real univ + ν₂.real univ + 4 * ‖f‖
  have hC : 0 ≤ C := by positivity
  have := key (|A - B| / (2 * (C + 1))) (by positivity)
  have h2 : |A - B| / (2 * (C + 1)) * C < |A - B| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Lemma 1.5.3, "if" direction** (p. 34): tight Borel probability measures on `ℓ^∞(T)` with
the same finite-dimensional marginals are equal (tightness in the form used by
`weakConv_tight_iff`). The trivial "only if" direction is not stated. -/
theorem measure_eq_of_map_coordVec_eq_of_isTight {ν₁ ν₂ : Measure (LInf T)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₁ K)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₂ K)
    (hmarg : ∀ k (c : Fin k → T), ν₁.map (coordVec c) = ν₂.map (coordVec c)) : ν₁ = ν₂ := by
  refine measure_eq_of_map_coordVec_eq (fun ε hε => ?_) (fun ε hε => ?_) hmarg
  · obtain ⟨K, hK, hν⟩ := h₁ ε hε
    exact ⟨K, hK, measure_compl_le_of_ofReal_one_sub_le hK.isClosed.measurableSet hν⟩
  · obtain ⟨K, hK, hν⟩ := h₂ ε hε
    exact ⟨K, hK, measure_compl_le_of_ofReal_one_sub_le hK.isClosed.measurableSet hν⟩

end Marginals

/-! ### Problem 1.5.3: joint convergence through the formal union of index sets -/

section FormalUnion

variable {S T : Type*}

/-- The identification of `ℓ^∞(S) × ℓ^∞(T)` with `ℓ^∞(S ⊔ T)` (Problem 1.5.3, hint, p. 40),
`S ⊔ T` the formal (disjoint) union. -/
noncomputable def sumLInf (p : LInf S × LInf T) : LInf (S ⊕ T) :=
  ⟨Sum.elim (fun s => p.1 s) (fun t => p.2 t), by
    refine memℓp_infty_iff.2 ⟨max ‖p.1‖ ‖p.2‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    cases x with
    | inl s => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero p.1 s).trans (le_max_left _ _)
    | inr t => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero p.2 t).trans (le_max_right _ _)⟩

@[simp] theorem sumLInf_inl (p : LInf S × LInf T) (s : S) : sumLInf p (Sum.inl s) = p.1 s := rfl

@[simp] theorem sumLInf_inr (p : LInf S × LInf T) (t : T) : sumLInf p (Sum.inr t) = p.2 t := rfl

/-- **The identification is an isometry** (Problem 1.5.3, hint, p. 40), for the maximum metric
on the product. -/
theorem dist_sumLInf (p q : LInf S × LInf T) : dist (sumLInf p) (sumLInf q) = dist p q := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  refine le_antisymm (lp.norm_le_of_forall_le (le_max_of_le_left (norm_nonneg _)) fun x => ?_)
    (max_le ?_ ?_)
  · rw [FunLike.coe_sub, Pi.sub_apply]
    cases x with
    | inl s =>
      have := lp.norm_apply_le_norm ENNReal.top_ne_zero (p.1 - q.1) s
      rw [FunLike.coe_sub, Pi.sub_apply] at this
      exact this.trans (le_max_left _ _)
    | inr t =>
      have := lp.norm_apply_le_norm ENNReal.top_ne_zero (p.2 - q.2) t
      rw [FunLike.coe_sub, Pi.sub_apply] at this
      exact this.trans (le_max_right _ _)
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun s => ?_
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (sumLInf p - sumLInf q) (Sum.inl s)
    rwa [FunLike.coe_sub, Pi.sub_apply, sumLInf_inl, sumLInf_inl] at this
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (sumLInf p - sumLInf q) (Sum.inr t)
    rwa [FunLike.coe_sub, Pi.sub_apply, sumLInf_inr, sumLInf_inr] at this

theorem isometry_sumLInf : Isometry (sumLInf : LInf S × LInf T → LInf (S ⊕ T)) :=
  Isometry.of_dist_eq dist_sumLInf

theorem surjective_sumLInf : Function.Surjective (sumLInf : LInf S × LInf T → LInf (S ⊕ T)) := by
  intro z
  have hb : ∀ x, ‖z x‖ ≤ ‖z‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero z
  refine ⟨(⟨fun s => z (Sum.inl s), memℓp_infty_iff.2 ⟨‖z‖, ?_⟩⟩,
    ⟨fun t => z (Sum.inr t), memℓp_infty_iff.2 ⟨‖z‖, ?_⟩⟩), ?_⟩
  · rintro _ ⟨s, rfl⟩; exact hb _
  · rintro _ ⟨t, rfl⟩; exact hb _
  · ext x
    cases x <;> rfl

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {X : ∀ i, Ω i → LInf S} {Y : ∀ i, Ω i → LInf T}

omit [∀ i, MeasurableSpace (Ω i)] in
theorem continuous_sumLInf : Continuous (sumLInf : LInf S × LInf T → LInf (S ⊕ T)) :=
  isometry_sumLInf.continuous

/-- **Problem 1.5.3** (p. 40): if `Xα` in `ℓ^∞(S)` and `Yα` in `ℓ^∞(T)` are asymptotically tight
and every finite-dimensional marginal of the joint net converges weakly, then `(Xα, Yα)`,
identified with a net in `ℓ^∞(S ⊔ T)` through the isometry `sumLInf`, converges weakly to a tight
Borel probability measure `ν` whose marginals are the given limits `L k c`. The marginals are
indexed by tuples of points of `S ⊔ T`, which covers the book's
`(Xα(s₁), …, Xα(s_k), Yα(t₁), …, Yα(t_l))` up to a reordering of coordinates; the limit is
identified on `ℓ^∞(S ⊔ T)` rather than on the product, whose product σ-field need not be the
Borel σ-field. The book's clause on versions of `X`, `Y` with bounded sample paths is not
formalized. The hypotheses `[l.NeBot]` (automatic for nets over directed sets) and
`[Nonempty (S ⊕ T)]` (for `S`, `T` empty `ℓ^∞(S ⊔ T)` is a point and the claim is trivial) are
the library's. -/
theorem exists_weakConv_sumLInf [∀ i, IsProbabilityMeasure (μ i)] [l.NeBot] [Nonempty (S ⊕ T)]
    (hX : AsymptoticallyTight μ X l) (hY : AsymptoticallyTight μ Y l)
    (L : ∀ k, (Fin k → S ⊕ T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → S ⊕ T),
      WeakConv μ (fun i ω => coordVec c (sumLInf (X i ω, Y i ω))) l (L k c)) :
    ∃ ν : Measure (LInf (S ⊕ T)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (S ⊕ T)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ (fun i ω => sumLInf (X i ω, Y i ω)) l ν ∧
      ∀ k (c : Fin k → S ⊕ T), ν.map (coordVec c) = L k c := by
  obtain ⟨ν, hν, htν, hw, hint⟩ := exists_weakConv_of_asymptoticallyTight L
    (AsymptoticallyTight.comp_continuous (asymptoticallyTight_prod_iff.1 ⟨hX, hY⟩)
      continuous_sumLInf) hmarg
  refine ⟨ν, hν, htν, hw, fun k c => ?_⟩
  have := (hmarg k c).isProbabilityMeasure
  exact map_coordVec_eq (hint k c)

end FormalUnion

end EmpiricalProcess
