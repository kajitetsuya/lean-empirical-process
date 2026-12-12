/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLineModulus
import EmpiricalProcess.Weak.SkorokhodHalfLineTight

/-!
# Theorem 1.14.17: tightness in `D[0, ∞)` through the infinite-time modulus

van der Vaart and Wellner (2023), §1.14.2, pp. 95–96: **Theorem 1.14.17** in the book's form,
with the infinite-time modulus `w'_{∞, T}` and without end point conditions: a net of arbitrary
maps `Xα` into `D[0, ∞)` is asymptotically tight if and only if `Xα(t)` is asymptotically tight
for every `t` in a dense set and, for every `T, ε, η > 0`, some `δ > 0` has
`limsup P*(w'_{∞, T}(Xα, δ) > ε) < η`; in this case `sup_{t ≤ T} d(Xα(t), c)` is asymptotically
tight.

## Main declarations

* `asymptoticallyTight_skorokhodHalfLine_of_halfLineModulus`: sufficiency;
  `asymptoticallyTight_taperRestrict_of_halfLineModulus`: its core, the asymptotic tightness of
  the tapered restrictions `(Xα g_m)|[0, m]` in `D[0, m]` through Theorem 1.14.5 and the two
  inequalities of p. 96 (`skorokhodModulus_taperRestrict_le`,
  `edist_le_two_mul_halfLineModulus_add`).
* `AsymptoticallyTight.apply_skorokhodHalfLine`, `AsymptoticallyTight.limsup_halfLineModulus_lt`:
  necessity (marginal tightness at every time, and the modulus condition).
* `asymptoticallyTight_skorokhodHalfLine_iff_halfLineModulus`: **Theorem 1.14.17**.
* `AsymptoticallyTight.iSup_dist_apply_skorokhodHalfLine`: the last sentence of the theorem.
* Auxiliary: `AsymptoticallyTight.of_isClosedEmbedding` (tightness pulls back through a closed
  embedding), `exists_finset_subset_forall_exists_mem` (finite subsets of a dense set meeting
  every interval of length `δ`), `AsymptoticallyTight.exists_limsup_norm_gt_le` (tight normed
  nets are bounded in outer probability), `AsymptoticallyTight.of_le` (domination for real
  nets).
* Non-vacuity: the moving jumps `1{1 + 1/(n + 1) ≤ ·}` satisfy the hypotheses
  (`halfLineModulus_halfLineJump_eq_zero`); the "only if" direction and the last sentence are
  applied to them.

## Conventions and deviations

* Values in a complete metric space (the book: `ℝ`). The tapering of the book's proof needs a
  linear structure, so the values are embedded isometrically in the Banach space `E →ᵇ ℝ`
  (`distEmbedding`); the modulus is invariant under this embedding.
* The book's first inequality on p. 96 is false as stated (see
  `EmpiricalProcess.Weak.SkorokhodHalfLineModulus`); its corrected form, with a factor `2` in
  front of `w'_{∞, T}`, serves the same purpose.
* Necessity is proved without Prohorov's theorem and without passing to subnets (the book's
  route): the tapered restrictions of an asymptotically tight net are asymptotically tight, and
  `w'_{∞, T}(z, δ)` is at most the modulus of the tapered restriction `(z g_m)|[0, m]` for
  `m ≥ T + 3` and `δ ≤ 1/2` (`halfLineModulus_le_skorokhodModulus`). Marginal tightness holds
  at every time (the book: on a dense set).
* The last sentence is proved for `sup_{t ≤ T} d(Xα(t), c)` with any `c` (the book:
  `sup_{t ≤ T} |Xα(t)|`).
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Auxiliary facts -/

section Auxiliary

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

/-- **Asymptotic tightness pulls back through a closed embedding**: if `Φ : D → F` is a closed
embedding of metric spaces and `Φ(Xα)` is asymptotically tight, so is `Xα`. -/
theorem AsymptoticallyTight.of_isClosedEmbedding {D F : Type*} [MetricSpace D] [MetricSpace F]
    {X : ∀ i, Ω i → D} {Φ : D → F} (hΦ : IsClosedEmbedding Φ)
    (h : AsymptoticallyTight μ (fun i ω => Φ (X i ω)) l) : AsymptoticallyTight μ X l := by
  have hdiag : IsClosedEmbedding fun y : F => fun _ : ℕ => y :=
    Function.LeftInverse.isClosedEmbedding (f := fun y : ℕ → F => y 0) (fun _ => rfl)
      (continuous_apply 0) (continuous_pi fun _ => continuous_id)
  exact AsymptoticallyTight.of_isClosedEmbedding_pi (Y := fun _ : ℕ => F)
    (Φ := fun x _ => Φ x) (hdiag.comp hΦ) fun _ => h

/-- A constant net is asymptotically tight. -/
theorem asymptoticallyTight_const {D : Type*} [PseudoMetricSpace D] (c : D) :
    AsymptoticallyTight μ (fun _ _ => c) l := fun _ _ => ⟨{c}, isCompact_singleton, fun δ hδ => by
  have : ∀ i, {_ω : Ω i | c ∉ thickening δ ({c} : Set D)} = ∅ := fun i =>
    eq_empty_of_forall_notMem fun _ h => h (self_subset_thickening hδ _ rfl)
  simp only [this, measure_empty]
  exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => zero_le)⟩

/-- **A tight net in a seminormed space is bounded in outer probability.** -/
theorem AsymptoticallyTight.exists_limsup_norm_gt_le {B : Type*} [SeminormedAddCommGroup B]
    {Y : ∀ i, Ω i → B} (h : AsymptoticallyTight μ Y l) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, limsup (fun i => μ i {ω | M < ‖Y i ω‖}) l ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hKl⟩ := h η hη
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨R + 1, (limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_).trans
    (hKl 1 one_pos)⟩
  intro hmem
  obtain ⟨k, hk, hd⟩ := mem_thickening_iff.1 hmem
  have hk' := hR hk
  rw [mem_closedBall, dist_zero_right] at hk'
  have hω' : R + 1 < ‖Y i ω‖ := hω
  rw [dist_eq_norm] at hd
  linarith [norm_sub_norm_le (Y i ω) k]

/-- **Domination for real nets**: if `0 ≤ Aα ≤ Bα` and `Bα` is asymptotically tight, so is
`Aα`. -/
theorem AsymptoticallyTight.of_le {A B : ∀ i, Ω i → ℝ} (hB : AsymptoticallyTight μ B l)
    (hA0 : ∀ i ω, 0 ≤ A i ω) (hAB : ∀ i ω, A i ω ≤ B i ω) : AsymptoticallyTight μ A l := by
  intro ε hε
  obtain ⟨K, hK, hKl⟩ := hB ε hε
  obtain ⟨R₁, hR₁⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₁ 0 with hRdef
  refine ⟨Icc 0 R, isCompact_Icc, fun δ hδ => (limsup_mono_ennreal fun i => measure_mono
    ?_).trans (hKl δ hδ)⟩
  intro ω hω hmem
  apply hω
  obtain ⟨k, hk, hd⟩ := mem_thickening_iff.1 hmem
  have hk' := hR₁ hk
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hk'
  replace hk' : |k| ≤ R := hk'.trans (le_max_left _ _)
  rw [Real.dist_eq] at hd
  have hBk : B i ω < R + δ := by linarith [le_abs_self (B i ω - k), le_abs_self k]
  rcases le_or_gt (A i ω) R with hAR | hAR
  · exact self_subset_thickening hδ _ ⟨hA0 i ω, hAR⟩
  · refine mem_thickening_iff.2 ⟨R, ⟨le_max_right _ _, le_rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [hAB i ω]

/-- **Finite subsets of a dense set meeting every interval of length `δ`**: for a dense
`S ⊆ [0, ∞)`, `T ∈ ℝ` and `δ > 0`, some finite `F ⊆ S` has a point in `[a, a + δ]` for every
`a ∈ [0, T]`. -/
theorem exists_finset_subset_forall_exists_mem {S : Set ℝ≥0} (hS : Dense S) (T : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ F : Finset ℝ≥0, (↑F : Set ℝ≥0) ⊆ S ∧
      ∀ a : ℝ≥0, (a : ℝ) ≤ T → ∃ s ∈ F, a ≤ s ∧ (s : ℝ) ≤ a + δ := by
  classical
  have hδ2 : 0 < δ / 2 := half_pos hδ
  set g : ℕ → ℝ≥0 := fun j => Real.toNNReal (j * (δ / 2)) with hg
  have hgv : ∀ j, (g j : ℝ) = j * (δ / 2) := fun j => Real.coe_toNNReal _ (by positivity)
  have hex : ∀ j, ∃ s ∈ S, g j < s ∧ (s : ℝ) < g j + δ / 2 := fun j => by
    have hlt : g j < g j + Real.toNNReal (δ / 2) := by
      rw [← NNReal.coe_lt_coe]; push_cast; rw [Real.coe_toNNReal _ hδ2.le]; linarith
    obtain ⟨s, hsS, h1, h2⟩ := hS.exists_between hlt
    refine ⟨s, hsS, h1, ?_⟩
    have := NNReal.coe_lt_coe.2 h2
    push_cast at this
    rwa [Real.coe_toNNReal _ hδ2.le] at this
  choose s hsS hs1 hs2 using hex
  set N : ℕ := ⌈T / (δ / 2)⌉₊ with hN
  refine ⟨(Finset.range (N + 1)).image s, ?_, fun a ha => ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact hsS j
  · set j : ℕ := ⌈(a : ℝ) / (δ / 2)⌉₊ with hj
    have hj1 : (a : ℝ) / (δ / 2) ≤ j := Nat.le_ceil _
    have hj2 : (j : ℝ) < (a : ℝ) / (δ / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ hδ2] at hj1
    have hj2' : (j : ℝ) * (δ / 2) < a + δ / 2 := by
      have := mul_lt_mul_of_pos_right hj2 hδ2
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hδ2.ne'] at this
    have hjN : j ≤ N := Nat.ceil_mono (div_le_div_of_nonneg_right ha hδ2.le)
    refine ⟨s j, Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hjN), rfl⟩, ?_, ?_⟩
    · have := hs1 j
      rw [← NNReal.coe_lt_coe, hgv] at this
      exact NNReal.coe_le_coe.1 (by linarith)
    · have := hs2 j
      rw [hgv] at this
      linarith

end Auxiliary

/-! ### Sufficiency -/

section Sufficiency

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

section Normed

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

open SkorokhodHalfLine in
/-- **The core of the sufficiency in Theorem 1.14.17** (p. 96): under the hypotheses of the
theorem, for values in a real Banach space, the tapered restrictions `(Xα g_m)|[0, m]` are
asymptotically tight in `D[0, m]`. As in the book, Theorem 1.14.5 is applied on `[0, m]`: the
end point `m` is harmless since the tapered paths vanish there, the marginals are multiples of
those of `Xα`, and the modulus of `(z g_m)|[0, m]` is bounded through the first inequality of
p. 96 (corrected, `skorokhodModulus_taperRestrict_le`) with `‖z‖_m` bounded in outer
probability through the second (`edist_le_two_mul_halfLineModulus_add`) and the marginals on a
finite subset of `S`. -/
theorem asymptoticallyTight_taperRestrict_of_halfLineModulus [CompleteSpace B]
    {X : ∀ i, Ω i → SkorokhodHalfLine B} {S : Set ℝ≥0} (hS : Dense S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun i ω => X i ω t) l)
    (hw : ∀ T : ℝ, 0 < T → ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ > 0, limsup (fun i =>
      μ i {ω | ENNReal.ofReal ε < halfLineModulus (X i ω) T δ}) l < ENNReal.ofReal η)
    (m : ℕ) : AsymptoticallyTight μ (fun i ω => taperRestrict m (X i ω)) l := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- the tapered restriction to `[0, 0]` is constant
    set z₀ : SkorokhodHalfLine B := SkorokhodHalfLine.mk (fun _ => 0) IsCadlag.const
    have : ∀ z : SkorokhodHalfLine B, taperRestrict 0 z = taperRestrict 0 z₀ := fun z =>
      SkorokhodSpace.ext fun t => by
        rw [taperRestrict_apply, taperRestrict_apply,
          halfLineTaper_of_ge (by push_cast; linarith [t.2.1])]
        simp
    simp_rw [this]
    exact asymptoticallyTight_const _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set S' : Set (Icc (0 : ℝ) m) := {t | (⟨t, t.2.1⟩ : ℝ≥0) ∈ S ∨ (t : ℝ) = m} with hS'
  have hS'd : Dense S' := (dense_setOf_mk_mem hS hm').mono fun t ht => Or.inl ht
  refine asymptoticallyTight_skorokhodSpace_of_skorokhodModulus hm' hS'd (Or.inr rfl)
    (fun t ht => ?_) fun ε η hε hη => ?_
  · simp_rw [taperRestrict_apply]
    rcases ht with ht | ht
    · exact (hmarg _ ht).comp_continuous (continuous_const_smul (halfLineTaper m t))
    · simp_rw [halfLineTaper_of_ge (show (m : ℝ) - 1 ≤ t by rw [ht]; linarith), zero_smul]
      exact asymptoticallyTight_const _
  -- the bound on `‖Xα‖_m`
  have hη8 : 0 < η / 4 := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := hw (m + 1) (by positivity) 1 (η / 4) one_pos hη8
  obtain ⟨F, hFS, hF⟩ := exists_finset_subset_forall_exists_mem hS m hδ₁
  set c : ℝ := η / (8 * (F.card + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hMex : ∀ s : ℝ≥0, ∃ M : ℝ, s ∈ F →
      limsup (fun i => μ i {ω | M < ‖X i ω s‖}) l ≤ ENNReal.ofReal c := fun s => by
    by_cases hs : s ∈ F
    · obtain ⟨M, hM⟩ := (hmarg s (hFS hs)).exists_limsup_norm_gt_le hc0
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose M hM using hMex
  set R₀ : ℝ := ∑ s ∈ F, |M s| with hR₀
  have hR₀0 : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMR : ∀ s ∈ F, M s ≤ R₀ := fun s hs =>
    (le_abs_self _).trans
      (Finset.single_le_sum (f := fun s => |M s|) (fun _ _ => abs_nonneg _) hs)
  set R : ℝ := 2 + R₀ with hR
  have hR0 : 0 < R := by positivity
  -- the modulus
  obtain ⟨δ₂, hδ₂, h2⟩ := hw m hm' (ε / 4) (η / 4) (by positivity) hη8
  set δ := min δ₂ (min (m / 2) (ε / (44 * R))) with hδdef
  have hδ0 : 0 < δ := lt_min hδ₂ (lt_min (by positivity) (by positivity))
  have hδm : δ < m := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδR : 11 * δ * R ≤ ε / 4 := by
    have : δ ≤ ε / (44 * R) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨δ, hδ0, ?_⟩
  set A1 : ∀ i, Set (Ω i) := fun i =>
    {ω | ENNReal.ofReal (ε / 4) < halfLineModulus (X i ω) m δ₂}
  set A2 : ∀ i, Set (Ω i) := fun i => {ω | ENNReal.ofReal 1 < halfLineModulus (X i ω) (m + 1) δ₁}
  set A3 : ∀ i, ℝ≥0 → Set (Ω i) := fun i s => {ω | M s < ‖X i ω s‖}
  have hsub : ∀ i, {ω | ENNReal.ofReal ε < skorokhodModulus
      (taperRestrict m (X i ω) : Icc (0 : ℝ) m → B) δ} ⊆ A1 i ∪ A2 i ∪ ⋃ s ∈ F, A3 i s := by
    intro i ω hω
    by_contra hgood
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hgood
    obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hgood
    simp only [A1, A2, A3, mem_ofPred_eq, not_lt] at hg1 hg2 hg3
    have hnorm : ∀ t : ℝ≥0, (t : ℝ) ≤ m → ‖X i ω t‖ ≤ R := fun t ht => by
      have hb := edist_le_two_mul_halfLineModulus_add (z := (X i ω : ℝ≥0 → B))
        (T := m) (T' := m + 1) (lt_add_one _) (F := (F : Set ℝ≥0)) hF (e := 0)
        (M := ENNReal.ofReal R₀) (fun s hs => by
          rw [edist_dist, dist_zero_right]
          exact ENNReal.ofReal_le_ofReal ((hg3 s hs).trans (hMR s hs))) ht
      rw [edist_dist, dist_zero_right] at hb
      have : ENNReal.ofReal ‖X i ω t‖ ≤ ENNReal.ofReal R := by
        refine hb.trans ?_
        rw [hR, ENNReal.ofReal_add (by norm_num) hR₀0]
        gcongr
        calc 2 * halfLineModulus (X i ω) (m + 1) δ₁ ≤ 2 * ENNReal.ofReal 1 := by gcongr
          _ = ENNReal.ofReal 2 := by
            rw [ENNReal.ofReal_one, mul_one, ENNReal.ofReal_ofNat]
      exact (ENNReal.ofReal_le_ofReal_iff hR0.le).1 this
    have hmod := skorokhodModulus_taperRestrict_le (X i ω) m hδ0 hδm hnorm
    have hmono := halfLineModulus_mono (X i ω) m (min_le_left δ₂ (min (m / 2) (ε / (44 * R))))
    have : skorokhodModulus (taperRestrict m (X i ω) : Icc (0 : ℝ) m → B) δ ≤
        ENNReal.ofReal (3 * ε / 4) := by
      refine hmod.trans ?_
      calc 2 * halfLineModulus (X i ω) m δ + ENNReal.ofReal (11 * δ * R)
          ≤ 2 * ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
            gcongr
            exact hmono.trans hg1
        _ = ENNReal.ofReal (3 * ε / 4) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    exact absurd (hω.trans_le this) (not_lt.2 (ENNReal.ofReal_le_ofReal (by linarith)))
  -- the outer probabilities
  have e1 := eventually_lt_of_limsup_lt h2
  have e2 := eventually_lt_of_limsup_lt h1
  have e3 : ∀ s ∈ F, ∀ᶠ i in l, μ i (A3 i s) < ENNReal.ofReal (2 * c) := fun s hs =>
    eventually_lt_of_limsup_lt ((hM s hs).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have hsum : (F.card : ℝ) * (2 * c) ≤ η / 4 := by
    rw [hc, show (F.card : ℝ) * (2 * (η / (8 * (F.card + 1)))) =
      η / 4 * (F.card / (F.card + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right hη8.le
      ((div_le_one (by positivity)).2 (by linarith))
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hη).2 (show 3 * η / 4 < η by linarith))
  filter_upwards [e1, e2, (F.eventually_all).2 e3] with i hi1 hi2 hi3
  calc μ i _ ≤ μ i (A1 i ∪ A2 i ∪ ⋃ s ∈ F, A3 i s) := measure_mono (hsub i)
    _ ≤ μ i (A1 i) + μ i (A2 i) + ∑ s ∈ F, μ i (A3 i s) := by
        refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
          (measure_biUnion_finset_le _ _))
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) +
        ∑ s ∈ F, ENNReal.ofReal (2 * c) :=
        add_le_add (add_le_add hi1.le hi2.le) (Finset.sum_le_sum fun s hs => (hi3 s hs).le)
    _ = ENNReal.ofReal (η / 4 + η / 4 + F.card * (2 * c)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
            (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (3 * η / 4) := ENNReal.ofReal_le_ofReal (by linarith)

end Normed

variable {E : Type*} [MetricSpace E]

open SkorokhodHalfLine in
/-- **Theorem 1.14.17, sufficiency** (p. 95): a net of arbitrary maps `Xα` into `D[0, ∞)`, with
values in a complete metric space (the book: `ℝ`), is asymptotically tight if `Xα(t)` is
asymptotically tight for every `t` in a dense set `S ⊆ [0, ∞)` and, for all `T, ε, η > 0`,
some `δ > 0` has `limsup P*(w'_{∞, T}(Xα, δ) > ε) < η`. No end point conditions are imposed. As
in the book, the tapered restrictions `(Xα g_m)|[0, m]` are shown to be asymptotically tight
(`asymptoticallyTight_taperRestrict_of_halfLineModulus`, after an isometric embedding of the
values in the Banach space `E →ᵇ ℝ`), and they determine the topology of `D[0, ∞)`
(Lemma 1.14.12 (iv), through the closed embedding `embedTaper`). -/
theorem asymptoticallyTight_skorokhodHalfLine_of_halfLineModulus [CompleteSpace E]
    {X : ∀ i, Ω i → SkorokhodHalfLine E} {S : Set ℝ≥0} (hS : Dense S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun i ω => X i ω t) l)
    (hw : ∀ T : ℝ, 0 < T → ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ > 0, limsup (fun i =>
      μ i {ω | ENNReal.ofReal ε < halfLineModulus (X i ω) T δ}) l < ENNReal.ofReal η) :
    AsymptoticallyTight μ X l := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · intro ε hε
    refine ⟨∅, isCompact_empty, fun δ hδ => ?_⟩
    have : ∀ i, {ω | X i ω ∉ thickening δ (∅ : Set (SkorokhodHalfLine E))} = ∅ :=
      fun i => eq_empty_of_forall_notMem fun ω _ => isEmptyElim ((X i ω) 0)
    exact limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun i => by rw [this i, measure_empty]; exact zero_le)
  have hiso := isometry_distEmbedding e₀
  have hmod : ∀ (z : SkorokhodHalfLine E) (T δ : ℝ),
      halfLineModulus (map (distEmbedding e₀) hiso.continuous z) T δ =
        halfLineModulus z T δ := fun z T δ => halfLineModulus_comp_isometry hiso z T δ
  refine AsymptoticallyTight.of_isClosedEmbedding_pi (isClosedEmbedding_embedTaper e₀)
    fun m => ?_
  exact asymptoticallyTight_taperRestrict_of_halfLineModulus (B := E →ᵇ ℝ)
    (X := fun i ω => map (distEmbedding e₀) hiso.continuous (X i ω)) hS
    (fun t ht => (hmarg t ht).comp_continuous hiso.continuous)
    (fun T hT ε η hε hη => by
      simp only [hmod]; exact hw T hT ε η hε hη) m

end Sufficiency

/-! ### Necessity -/

section Necessity

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {E : Type*} [MetricSpace E] {X : ∀ i, Ω i → SkorokhodHalfLine E}

open SkorokhodHalfLine

/-- The `m`-th tapered restriction of an asymptotically tight net is asymptotically tight. -/
theorem AsymptoticallyTight.comp_embedTaper [CompleteSpace E] (h : AsymptoticallyTight μ X l)
    (e₀ : E) (m : ℕ) : AsymptoticallyTight μ (fun i ω => embedTaper e₀ (X i ω) m) l :=
  h.comp_continuous (g := fun z => embedTaper e₀ z m)
    ((continuous_apply m).comp (isClosedEmbedding_embedTaper e₀).continuous)

theorem embedTaper_apply (e₀ : E) (z : SkorokhodHalfLine E) (m : ℕ) (t : Icc (0 : ℝ) m) :
    embedTaper e₀ z m t = halfLineTaper m t • distEmbedding e₀ (z ⟨t, t.2.1⟩) := rfl

/-- **Theorem 1.14.17, necessity of marginal tightness** (p. 96), at every time: if `Xα` is
asymptotically tight in `D[0, ∞)`, with values in a complete metric space, then `Xα(t)` is
asymptotically tight for every `t ≥ 0` (the book: on a dense set, through Prohorov's theorem;
here directly, from the tightness of the tapered restrictions and
`AsymptoticallyTight.apply_skorokhodSpace`). -/
theorem AsymptoticallyTight.apply_skorokhodHalfLine [CompleteSpace E]
    (h : AsymptoticallyTight μ X l) (t : ℝ≥0) :
    AsymptoticallyTight μ (fun i ω => X i ω t) l := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · intro ε hε
    refine ⟨∅, isCompact_empty, fun δ hδ => ?_⟩
    have : ∀ i, {ω | X i ω t ∉ thickening δ (∅ : Set E)} = ∅ :=
      fun i => eq_empty_of_forall_notMem fun ω _ => isEmptyElim ((X i ω) 0)
    exact limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun i => by rw [this i, measure_empty]; exact zero_le)
  set m : ℕ := ⌈(t : ℝ)⌉₊ + 2 with hm
  have htm : (t : ℝ) ≤ m - 2 := by rw [hm]; push_cast; linarith [Nat.le_ceil (t : ℝ)]
  set s : Icc (0 : ℝ) m := ⟨t, t.2, by linarith⟩ with hs
  have h1 := (h.comp_embedTaper e₀ m).apply_skorokhodSpace s
  have heq : (fun i ω => embedTaper e₀ (X i ω) m s) =
      fun i ω => distEmbedding e₀ (X i ω t) := by
    funext i ω
    rw [embedTaper_apply, halfLineTaper_of_le htm, one_smul]
    rfl
  rw [heq] at h1
  exact AsymptoticallyTight.of_isClosedEmbedding (isometry_distEmbedding e₀).isClosedEmbedding h1

/-- **Theorem 1.14.17, necessity of the modulus condition** (p. 96): if `Xα` is asymptotically
tight in `D[0, ∞)`, with values in a complete metric space, then for all `T ≥ 0` and
`ε, η > 0` some `δ > 0` has `limsup P*(w'_{∞, T}(Xα, δ) > ε) < η`. The book argues through
Prohorov's theorem, subnets and Theorem 1.14.2; here the condition is transferred from the
tapered restrictions `(Xα g_m)|[0, m]`, `m ≥ T + 3`, which are asymptotically tight, so satisfy
the modulus condition of Theorem 1.14.5, through `halfLineModulus_le_skorokhodModulus`. -/
theorem AsymptoticallyTight.limsup_halfLineModulus_lt [CompleteSpace E]
    (h : AsymptoticallyTight μ X l) {T : ℝ} (hT : 0 ≤ T) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, limsup (fun i => μ i {ω | ENNReal.ofReal ε < halfLineModulus (X i ω) T δ}) l <
      ENNReal.ofReal η := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · refine ⟨1, one_pos, ?_⟩
    have : ∀ i, {ω | ENNReal.ofReal ε < halfLineModulus (X i ω) T 1} = ∅ :=
      fun i => eq_empty_of_forall_notMem fun ω _ => isEmptyElim ((X i ω) 0)
    exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun i =>
      le_of_eq (by rw [this i, measure_empty]))).trans_lt (ENNReal.ofReal_pos.2 hη)
  set m : ℕ := ⌈T⌉₊ + 3 with hm
  have hTm : T + 3 ≤ m := by rw [hm]; push_cast; linarith [Nat.le_ceil T]
  have : Nonempty (Icc (0 : ℝ) m) := ⟨⟨0, le_rfl, Nat.cast_nonneg m⟩⟩
  obtain ⟨δ₀, hδ₀, hlim⟩ := (h.comp_embedTaper e₀ m).limsup_skorokhodModulus_lt hε hη
  have hδ : 0 < min δ₀ (1 / 2) := lt_min hδ₀ one_half_pos
  refine ⟨min δ₀ (1 / 2), hδ, (limsup_mono_ennreal fun i => measure_mono ?_).trans_lt hlim⟩
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  refine lt_of_lt_of_le hω ?_
  rw [← halfLineModulus_comp_isometry (isometry_distEmbedding e₀)]
  refine (halfLineModulus_le_skorokhodModulus (u := m) (c := m - 2) hT hδ.le
    (by linarith [min_le_right δ₀ (1 / 2)]) (by linarith)
    (y := embedTaper e₀ (X i ω) m) fun s hs => ?_).trans
    (skorokhodModulus_mono _ (min_le_left _ _))
  rw [embedTaper_apply, halfLineTaper_of_le hs, one_smul]
  rfl

/-- **Theorem 1.14.17** (p. 95): a net of arbitrary maps `Xα` into `D[0, ∞)`, with values in a
complete metric space (the book: `ℝ`), is asymptotically tight if and only if `Xα(t)` is
asymptotically tight for every `t` in a dense subset of `[0, ∞)` and, for all `T, ε, η > 0`,
some `δ > 0` has `limsup P*(w'_{∞, T}(Xα, δ) > ε) < η`. In the "only if" direction the dense set
can be all of `[0, ∞)`. -/
theorem asymptoticallyTight_skorokhodHalfLine_iff_halfLineModulus [CompleteSpace E] :
    AsymptoticallyTight μ X l ↔ ∃ S : Set ℝ≥0, Dense S ∧
      (∀ t ∈ S, AsymptoticallyTight μ (fun i ω => X i ω t) l) ∧
      ∀ T : ℝ, 0 < T → ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ > 0, limsup (fun i =>
        μ i {ω | ENNReal.ofReal ε < halfLineModulus (X i ω) T δ}) l < ENNReal.ofReal η :=
  ⟨fun h => ⟨univ, dense_univ, fun t _ => h.apply_skorokhodHalfLine t,
    fun _ hT _ _ hε hη => h.limsup_halfLineModulus_lt hT.le hε hη⟩,
   fun ⟨_, hS, hm, hw⟩ => asymptoticallyTight_skorokhodHalfLine_of_halfLineModulus hS hm hw⟩

theorem distEmbedding_self (e₀ : E) : distEmbedding e₀ e₀ = 0 := by
  ext x; simp [distEmbedding_apply]

/-- **Theorem 1.14.17, last sentence** (p. 95): if `Xα` is asymptotically tight in `D[0, ∞)`,
with values in a complete metric space, then `sup_{t ≤ T} d(Xα(t), c)` is asymptotically tight
in `ℝ` for every `T` and every `c` (the book: `sup_{t ∈ [0, T]} |Xα(t)|`). It is dominated by
the supremum of the norm of the tapered restriction to `[0, m]`, `m ≥ T + 2`, of the embedded
path, which is asymptotically tight by Theorem 1.14.5 (`AsymptoticallyTight.iSup_dist_apply`). -/
theorem AsymptoticallyTight.iSup_dist_apply_skorokhodHalfLine [CompleteSpace E]
    (h : AsymptoticallyTight μ X l) (T : ℝ) (c : E) :
    AsymptoticallyTight μ (fun i ω => ⨆ t : {t : ℝ≥0 // (t : ℝ) ≤ T}, dist (X i ω t.1) c) l := by
  set m : ℕ := ⌈T⌉₊ + 2 with hm
  have hTm : T ≤ m - 2 := by rw [hm]; push_cast; linarith [Nat.le_ceil T]
  have hB := (h.comp_embedTaper c m).iSup_dist_apply 0
  refine hB.of_le (fun i ω => Real.iSup_nonneg fun _ => dist_nonneg) fun i ω => ?_
  refine Real.iSup_le (fun t => ?_) (Real.iSup_nonneg fun _ => dist_nonneg)
  have htm : (t.1 : ℝ) ≤ m - 2 := t.2.trans hTm
  set s : Icc (0 : ℝ) m := ⟨t.1, t.1.2, by linarith⟩ with hs
  have hbdd : BddAbove (range fun s : Icc (0 : ℝ) m => dist (embedTaper c (X i ω) m s) 0) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (IsCadlag.isBounded_range (embedTaper c (X i ω) m).2)
    exact ⟨C, by
      rintro _ ⟨s, rfl⟩
      exact (dist_zero_right _).le.trans (hC _ (mem_range_self s))⟩
  refine le_trans (le_of_eq ?_) (le_ciSup hbdd s)
  rw [embedTaper_apply, halfLineTaper_of_le htm, one_smul, dist_zero_right]
  have := (isometry_distEmbedding c).dist_eq (X i ω t.1) c
  rw [distEmbedding_self, dist_zero_right] at this
  exact this.symm

end Necessity

/-! ### Non-vacuity -/

section Examples

/-- The block oscillation of a jump `1{b ≤ ·}`, `b > 0`, vanishes over a partition containing
`b` whose other points are `0` or at least `b`. -/
theorem halfLineBlockOsc_halfLineJump_eq_zero {b : ℝ≥0} (hb : 0 < b) {P : Finset ℝ≥0}
    (hbP : b ∈ P) (hP : ∀ p ∈ P, p = 0 ∨ b ≤ p) : halfLineBlockOsc (halfLineJump b) P = 0 := by
  refine le_antisymm (iSup₂_le fun p hp => iSup₂_le fun t ht => ?_) zero_le
  rcases hP p hp with rfl | hbp
  · have htb : t < b := ht.2.1 b hbP hb
    simp [halfLineJump_apply, not_le.2 htb, not_le.2 hb]
  · simp [halfLineJump_apply, hbp.trans ht.1, hbp]

/-- **The infinite-time modulus of a jump** `1{b ≤ ·}` vanishes for `0 ≤ δ < b` and `δ < T`:
the partition `{0, b}` (if `T ≤ b`) or `{0, b, b + T}` has constant blocks. -/
theorem halfLineModulus_halfLineJump_eq_zero {b : ℝ≥0} {T δ : ℝ} (hδ : 0 ≤ δ) (hδb : δ < b)
    (hδT : δ < T) : halfLineModulus (halfLineJump b) T δ = 0 := by
  classical
  have hb : 0 < b := by exact_mod_cast hδ.trans_lt hδb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine le_antisymm ?_ zero_le
  by_cases hTb : T ≤ b
  · have hP : IsHalfLinePartition T δ {0, b} := by
      refine ⟨by simp, ⟨b, by simp, hTb⟩, fun p hp q hq hTp hTq => ?_,
        fun p hp q hq hpq => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        have hp' : p = b := by
          rcases hp with rfl | rfl
          · simp only [NNReal.coe_zero] at hTp; linarith
          · rfl
        have hq' : q = b := by
          rcases hq with rfl | rfl
          · simp only [NNReal.coe_zero] at hTq; linarith
          · rfl
        rw [hp', hq']
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        have hlt := NNReal.coe_lt_coe.2 hpq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
          (try simp only [NNReal.coe_zero] at hlt ⊢) <;> linarith
    refine (halfLineModulus_le hP).trans (le_of_eq ?_)
    refine halfLineBlockOsc_halfLineJump_eq_zero hb (by simp) fun p hp => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr le_rfl
  · push Not at hTb
    set q : ℝ≥0 := b + Real.toNNReal T with hq
    have hqv : (q : ℝ) = b + T := by
      rw [hq, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
    have hP : IsHalfLinePartition T δ {0, b, q} := by
      refine ⟨by simp, ⟨q, by simp, by rw [hqv]; linarith⟩, fun p hp p' hp' hTp hTp' => ?_,
        fun p hp p' hp' hpq => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hp'
        have hp1 : p = q := by
          rcases hp with rfl | rfl | rfl
          · simp only [NNReal.coe_zero] at hTp; linarith
          · linarith
          · rfl
        have hp2 : p' = q := by
          rcases hp' with rfl | rfl | rfl
          · simp only [NNReal.coe_zero] at hTp'; linarith
          · linarith
          · rfl
        rw [hp1, hp2]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hp'
        have hlt := NNReal.coe_lt_coe.2 hpq
        rcases hp with rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl <;>
          (try simp only [NNReal.coe_zero, hqv] at hlt ⊢) <;> linarith
    refine (halfLineModulus_le hP).trans (le_of_eq ?_)
    refine halfLineBlockOsc_halfLineJump_eq_zero hb (by simp) fun p hp => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr le_rfl
    · exact Or.inr (by rw [hq]; exact le_self_add)

/-- A net with values in a fixed compact set is asymptotically tight. -/
theorem asymptoticallyTight_of_forall_mem {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {l : Filter ι} {D : Type*}
    [PseudoMetricSpace D] {X : ∀ i, Ω i → D} {K : Set D} (hK : IsCompact K)
    (hX : ∀ i ω, X i ω ∈ K) : AsymptoticallyTight μ X l := fun _ _ =>
  ⟨K, hK, fun δ hδ => by
    have : ∀ i, {ω | X i ω ∉ thickening δ K} = ∅ := fun i =>
      eq_empty_of_forall_notMem fun ω h => h (self_subset_thickening hδ _ (hX i ω))
    simp only [this, measure_empty]
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => zero_le)⟩

/-- The moving jumps `1{1 + 1/(n + 1) ≤ ·}` on a one-point probability space. -/
private noncomputable def movingJumpCrit (n : ℕ) (_ : Unit) : SkorokhodHalfLine ℝ :=
  halfLineJump (1 + 1 / (n + 1))

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_halfLineModulus`**: the moving
jumps `1{1 + 1/(n + 1) ≤ ·}` satisfy its hypotheses (marginals in `{0, 1}`, and
`w'_{∞, T}(·, δ) = 0` for `δ < min(1, T)`), so they are asymptotically tight, although their
jump times approach `1` from the right. -/
private theorem asymptoticallyTight_movingJumpCrit :
    AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) movingJumpCrit atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_halfLineModulus dense_univ (fun t _ => ?_)
    fun T hT ε η hε hη => ?_
  · refine asymptoticallyTight_of_forall_mem (K := {0, 1}) (Set.toFinite _).isCompact
      fun n ω => ?_
    simp only [movingJumpCrit, halfLineJump_apply]
    split_ifs <;> simp
  · have hδ : 0 < min (1 / 2) (T / 2) := lt_min one_half_pos (half_pos hT)
    refine ⟨min (1 / 2) (T / 2), hδ, ?_⟩
    have : ∀ n : ℕ, {ω : Unit | ENNReal.ofReal ε <
        halfLineModulus (movingJumpCrit n ω) T (min (1 / 2) (T / 2))} = ∅ := fun n =>
      eq_empty_of_forall_notMem fun ω hω => by
        have h0 : halfLineModulus (movingJumpCrit n ω) T (min (1 / 2) (T / 2)) = 0 := by
          refine halfLineModulus_halfLineJump_eq_zero hδ.le ?_
            ((min_le_right _ _).trans_lt (half_lt_self hT))
          refine (min_le_left _ _).trans_lt ?_
          push_cast
          have : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
          linarith
        rw [mem_ofPred_eq, h0] at hω
        exact not_lt.2 zero_le hω
    simp only [this, measure_empty]
    exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)).trans_lt
      (ENNReal.ofReal_pos.2 hη)

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_iff_halfLineModulus`**, "only if"
direction, and of `AsymptoticallyTight.limsup_halfLineModulus_lt`: the moving jumps satisfy the
modulus condition with any prescribed `T, ε, η`. -/
example (T : ℝ) (hT : 0 < T) : ∃ δ > 0, limsup (fun n => (Measure.dirac () : Measure Unit)
    {ω | ENNReal.ofReal (1 / 2) < halfLineModulus (movingJumpCrit n ω) T δ}) atTop <
      ENNReal.ofReal (1 / 2) := by
  obtain ⟨S, -, -, hw⟩ :=
    asymptoticallyTight_skorokhodHalfLine_iff_halfLineModulus.1 asymptoticallyTight_movingJumpCrit
  exact hw T hT _ _ one_half_pos one_half_pos

/-- **Non-vacuity of `AsymptoticallyTight.apply_skorokhodHalfLine`** and of
`AsymptoticallyTight.iSup_dist_apply_skorokhodHalfLine`: the marginals of the moving jumps at
the time `1` and their suprema over `[0, 3]` are asymptotically tight. -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) (fun n ω => movingJumpCrit n ω 1)
    atTop ∧ AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
      (fun n ω => ⨆ t : {t : ℝ≥0 // (t : ℝ) ≤ 3}, dist (movingJumpCrit n ω t.1) 0) atTop :=
  ⟨asymptoticallyTight_movingJumpCrit.apply_skorokhodHalfLine 1,
    asymptoticallyTight_movingJumpCrit.iSup_dist_apply_skorokhodHalfLine 3 0⟩

end Examples

end EmpiricalProcess
