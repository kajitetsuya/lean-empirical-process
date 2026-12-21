/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationSmoothSubgraphs
import EmpiricalProcess.Statistics.ClassificationSmoothEndpoint

/-!
# Finite intersections of smooth subgraphs

Example 3.4.25 of van der Vaart and Wellner (2023), p. 460, also allows finite
intersections of smooth subgraphs. Their boundary is the pointwise minimum of
the component boundaries. Uniform approximation of every component approximates
the minimum at the same radius, and the cardinality of a net is raised to the
number of components. Thus a fixed finite intersection preserves the entropy power.
The smooth classification theorems assume positive boundary dimension. In input dimension
one, `realThreshold_finiteIntersection` identifies intersections with thresholds; their
rates are `classification_rate_realThreshold` and
`classification_rate_realThreshold_boundedAway`.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

/-- Pointwise minimum of a nonempty finite family of boundary functions. -/
noncomputable def minBoundary {Y : Type*} (k : ℕ) (f : Fin (k + 1) → Y → ℝ) (y : Y) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => f i y)

/-- The strict subgraph of the minimum is the intersection of the strict subgraphs. -/
theorem lt_minBoundary_iff {Y : Type*} {k : ℕ} (f : Fin (k + 1) → Y → ℝ) (y : Y) (t : ℝ) :
    t < minBoundary k f y ↔ ∀ i, t < f i y := by
  simp [minBoundary, Finset.lt_inf'_iff]

/-- Boundaries obtained by taking the minimum of `k+1` members of a class. -/
noncomputable def finiteMinClass {Y : Type*} (k : ℕ) (G : Set (Y → ℝ)) : Set (Y → ℝ) :=
  minBoundary k '' {f : Fin (k + 1) → Y → ℝ | ∀ i, f i ∈ G}

private theorem measurable_minBoundary {Y : Type*} [MeasurableSpace Y] {k : ℕ}
    {f : Fin (k + 1) → Y → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (minBoundary k f) := by
  have he : minBoundary k f =
      (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty f := by
    funext y
    simp [minBoundary]
  rw [he]
  exact Finset.measurable_sup' (α := ℝᵒᵈ) Finset.univ_nonempty fun i _ => hf i

private theorem abs_minBoundary_sub_le {Y : Type*} {k : ℕ}
    {f g : Fin (k + 1) → Y → ℝ} {ε : ℝ} (y : Y)
    (h : ∀ i, |f i y - g i y| ≤ ε) :
    |minBoundary k f y - minBoundary k g y| ≤ ε := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => f j y)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => g j y)
  have hfi := Finset.inf'_le (fun j => f j y) (Finset.mem_univ j)
  have hgj := Finset.inf'_le (fun j => g j y) (Finset.mem_univ i)
  change |Finset.univ.inf' _ (fun j => f j y) - Finset.univ.inf' _ (fun j => g j y)| ≤ ε
  rw [hi, hj]
  rw [hi] at hfi
  rw [hj] at hgj
  exact abs_le.2 ⟨by linarith [(abs_le.1 (h i)).1], by linarith [(abs_le.1 (h j)).2]⟩

/-- A uniform `ε`-net of size `n` for measurable boundary functions gives at most
`n^(k+1)` subgraph brackets for intersections of `k+1` subgraphs. The band-size
condition is the same as for a single boundary. -/
theorem lpBracketingNumber_subgraph_finiteMin_le {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] {Q : Measure (Y × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hQ : Q ≤ c • ν.prod volume) (k : ℕ) (S : Finset (Y → ℝ))
    (hSm : ∀ g ∈ S, Measurable g) {G : Set (Y → ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    (hnet : ∀ f ∈ G, ∃ g ∈ S, ∀ y, |f y - g y| ≤ ε)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {η : ℝ≥0∞}
    (hη : (c * (ENNReal.ofReal (2 * ε) * ν univ)) ^ (1 / p.toReal) < η) :
    lpBracketingNumber Q p η (subgraphInd '' finiteMinClass k G) ≤ S.card ^ (k + 1) := by
  classical
  let T := Finset.univ.image fun g : Fin (k + 1) → S => minBoundary k fun i => (g i).1
  have hTm : ∀ f ∈ T, Measurable f := by
    rintro _ hf
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hf
    exact measurable_minBoundary fun i => hSm (g i).1 (g i).2
  have hTcard : T.card ≤ S.card ^ (k + 1) := by
    calc T.card ≤ Fintype.card (Fin (k + 1) → S) := Finset.card_image_le
      _ = S.card ^ (k + 1) := by simp
  have hTnet : ∀ f ∈ finiteMinClass k G, ∃ g ∈ T, ∀ y, |f y - g y| ≤ ε := by
    rintro _ ⟨f, hf, rfl⟩
    choose g hg hfg using fun i => hnet (f i) (hf i)
    let gS : Fin (k + 1) → S := fun i => ⟨g i, hg i⟩
    exact ⟨minBoundary k g, Finset.mem_image.2 ⟨gS, Finset.mem_univ _, rfl⟩,
      fun y => abs_minBoundary_sub_le y (fun i => hfg i y)⟩
  exact (lpBracketingNumber_subgraph_le hQ T hTm hε hTnet hp0 hptop hη).trans
    (by exact_mod_cast hTcard)

variable {d : ℕ}

/-- **Finite-intersection mesh count in Example 3.4.25** (p. 460). Intersections
of `k+1` Hölder subgraphs have at most `n^(k+1)` brackets, where
`n≤jetBracketBound d m α R u` and the radius condition is unchanged. -/
theorem lpBracketingNumber_subgraph_finiteMin_holderBall_le
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hα : (m : ℝ) < α) (hL : 0 ≤ L) (hB : 0 < B)
    (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) (k : ℕ) {u : ℝ} (hu : 1 ≤ u)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {η : ℝ≥0∞}
    (hη : (c * (ENNReal.ofReal (2 * ((2 + Real.exp d) * B / u)) * ν univ)) ^
      (1 / p.toReal) < η) :
    ∃ n : ℕ, (n : ℝ) ≤ jetBracketBound d m α R u ∧
      lpBracketingNumber Q p η (subgraphInd ''
        finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L)) ≤ n ^ (k + 1) := by
  classical
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  let δ : ℝ := (1 / u) ^ α⁻¹
  have hb0 : 0 < 1 / u := by positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hb0 _
  have hδα : δ ^ α = 1 / u := Real.rpow_inv_rpow hb0.le hα0.ne'
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hb0.le
    ((div_le_one hu0).2 hu) (inv_nonneg.2 hα0.le)
  have hG := (holderBall_subset_jetClass hU hUc hα hL).trans
    (jetClass_mono subset_rfl hMB hLB)
  obtain ⟨S, hSG, hSc, hnet⟩ := exists_supNet_jetClass_box hUc.isPreconnected hR hUR hα
    hB.le hB hδ hδ1 hG
  have hcount : (S.card : ℝ) ≤ jetBracketBound d m α R u := by
    refine hSc.trans (le_of_eq ?_)
    unfold jetBracketBound
    have h1 : 2 * B / (B * δ ^ α) = 2 * u := by rw [hδα]; field_simp
    have h2 : 2 * R / δ = 2 * R * u ^ α⁻¹ := by
      dsimp [δ]
      rw [div_eq_mul_inv, ← Real.inv_rpow hb0.le]
      simp
    rw [h1, h2]
  let T := S.image fun f => U.indicator f
  have hTm : ∀ g ∈ T, Measurable g := by
    rintro _ hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    exact measurable_indicator_of_mem_holderBall hU (hSG hf)
  have hnet' : ∀ f ∈ (fun f => U.indicator f) '' holderBall U m α M L, ∃ g ∈ T,
      ∀ x, |f x - g x| ≤ (2 + Real.exp d) * B / u := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hnet f hf
    refine ⟨U.indicator g, Finset.mem_image.2 ⟨g, hg, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
      simpa only [hδα, div_eq_mul_inv, mul_assoc, one_mul] using hfg x hx
    · simp only [indicator_of_notMem hx, sub_self, abs_zero]
      positivity
  have hN := lpBracketingNumber_subgraph_finiteMin_le hQ k T hTm
    (by positivity : 0 ≤ (2 + Real.exp d) * B / u) hnet' hp0 hptop hη
  refine ⟨S.card, hcount, hN.trans ?_⟩
  exact_mod_cast Nat.pow_le_pow_left (Finset.card_image_le : T.card ≤ S.card) (k + 1)

private theorem exists_log_jet_power_for_intersections (m : ℕ) {α R : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u →
      Real.log (jetBracketBound d m α R u) ≤ K * u ^ ((d : ℝ) / α) := by
  let q : ℝ := (d : ℝ) / α
  have hq : 0 < q := by dsimp [q]; positivity
  let N := Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d)
  let b : ℝ := (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^ N : ℕ) : ℝ)
  have hb : 1 ≤ b := Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb
  let K : ℝ := 1 + N * (Real.log 4 + 1 / q) + Real.log b * (2 * R + 2) ^ d
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun u hu => ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have huq : 1 ≤ u ^ q := Real.one_le_rpow hu hq.le
  have hlog : Real.log (2 * u + 2) ≤ (Real.log 4 + 1 / q) * u ^ q := by
    calc Real.log (2 * u + 2) ≤ Real.log (4 * u) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 4 + Real.log u := Real.log_mul (by norm_num) hu0.ne'
      _ ≤ Real.log 4 + u ^ q / q := by
          linarith [Real.log_le_rpow_div hu0.le hq]
      _ ≤ (Real.log 4 + 1 / q) * u ^ q := by
          have h4 := mul_le_mul_of_nonneg_left huq hlog4
          simp only [div_eq_mul_inv] at *
          nlinarith
  have hj := log_jetBracketBound_le d m hα hR hu
  change Real.log (jetBracketBound d m α R u) ≤ K * u ^ q
  change Real.log (jetBracketBound d m α R u) ≤
    N * Real.log (2 * u + 2) + Real.log b * ((2 * R + 2) ^ d * u ^ q) at hj
  have hn := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)
  dsimp [K]
  nlinarith [Real.rpow_nonneg hu0.le q]

/-- Finite intersections multiply the logarithmic mesh entropy by at most the
number of component boundaries. -/
theorem exists_log_lpBracketingNumber_subgraph_finiteMin_holderBall_le
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hL : 0 ≤ L) (hB : 0 < B)
    (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ →
      ∀ η : ℝ≥0∞,
      (c * (ENNReal.ofReal (2 * ((2 + Real.exp d) * B / u)) * ν univ)) ^
        (1 / p.toReal) < η →
      lpBracketingNumber Q p η (subgraphInd ''
        finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L)) ≠ ⊤ ∧
      Real.log (lpBracketingNumber Q p η (subgraphInd ''
        finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L))).toNat ≤
          K * u ^ ((d : ℝ) / α) := by
  obtain ⟨K, hK, hpow⟩ := exists_log_jet_power_for_intersections m hd
    (lt_of_le_of_lt (Nat.cast_nonneg _) hα) hR
  refine ⟨((k + 1 : ℕ) : ℝ) * K, by positivity, fun u hu p hp0 hptop η hη => ?_⟩
  obtain ⟨n, hn, hN⟩ := lpBracketingNumber_subgraph_finiteMin_holderBall_le hQ hU hUc hR
    hUR hα hL hB hMB hLB k hu hp0 hptop hη
  have hne := ne_top_of_le_ne_top (ENat.natCast_ne_top (n ^ (k + 1))) hN
  refine ⟨hne, ?_⟩
  have hlogn : Real.log n ≤ Real.log (jetBracketBound d m α R u) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_jetBracketBound d m α hR (by linarith))
    · exact Real.log_le_log (by exact_mod_cast hn0) hn
  have hNat := ENat.toNat_le_toNat hN (ENat.natCast_ne_top (n ^ (k + 1)))
  have hlogN : Real.log (lpBracketingNumber Q p η (subgraphInd ''
      finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L))).toNat ≤
        Real.log (n ^ (k + 1) : ℕ) := by
    rcases Nat.eq_zero_or_pos (lpBracketingNumber Q p η (subgraphInd ''
      finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L))).toNat with hz | hz
    · rw [hz, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast hNat)
  calc Real.log (lpBracketingNumber Q p η (subgraphInd ''
        finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L))).toNat
      ≤ Real.log (n ^ (k + 1) : ℕ) := hlogN
    _ = ((k + 1 : ℕ) : ℝ) * Real.log n := by rw [Nat.cast_pow, Real.log_pow]
    _ ≤ ((k + 1 : ℕ) : ℝ) * (K * u ^ ((d : ℝ) / α)) :=
      mul_le_mul_of_nonneg_left (hlogn.trans (hpow u hu)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **The radius form of the entropy bound in Example 3.4.25** (p. 460): the
logarithmic `L₂(Q)` bracketing number is at most `C ε^(-2d/α)` for `0 < ε ≤ 1`.
The constant is uniform over the radius. Input dimension is `d+1`. -/
theorem exists_log_l2BracketingNumber_subgraph_finiteMin_holderBall_le
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hL : 0 ≤ L) (hB : 0 < B)
    (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      l2BracketingNumber Q (ENNReal.ofReal ε)
        (subgraphInd '' finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L)) ≠ ⊤ ∧
      Real.log (l2BracketingNumber Q (ENNReal.ofReal ε)
        (subgraphInd ''
          finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L))).toNat ≤
          C * ε ^ (-(2 * ((d : ℝ) / α))) := by
  obtain ⟨K, hK, hbound⟩ := exists_log_lpBracketingNumber_subgraph_finiteMin_holderBall_le
    hQ hU hUc hR hUR hd hα hL hB hMB hLB k
  let w : ℝ := 2 * c.toReal * (2 + Real.exp d) * B * (ν univ).toReal
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let A : ℝ := 2 * w + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨K * A ^ ((d : ℝ) / α), by positivity, fun ε hε hε1 => ?_⟩
  let u : ℝ := A / ε ^ 2
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu : 1 ≤ u := by
    rw [show u = A / ε ^ 2 from rfl, le_div_iff₀ (sq_pos_of_pos hε)]
    dsimp [A]
    nlinarith
  have he : c * (ENNReal.ofReal (2 * ((2 + Real.exp d) * B / u)) * ν univ) =
      ENNReal.ofReal (w / u) := by
    calc c * (ENNReal.ofReal (2 * ((2 + Real.exp d) * B / u)) * ν univ)
        = ENNReal.ofReal c.toReal *
            (ENNReal.ofReal (2 * ((2 + Real.exp d) * B / u)) *
              ENNReal.ofReal (ν univ).toReal) := by
                rw [ENNReal.ofReal_toReal hc, ENNReal.ofReal_toReal (measure_ne_top ν univ)]
      _ = ENNReal.ofReal c.toReal * ENNReal.ofReal
          ((2 * ((2 + Real.exp d) * B / u)) * (ν univ).toReal) := by
            congr 1
            exact (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal
          (c.toReal * ((2 * ((2 + Real.exp d) * B / u)) * (ν univ).toReal)) := by
            exact (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
      _ = ENNReal.ofReal (w / u) := by congr 1; dsimp [w]; ring
  have hη : (c * (ENNReal.ofReal (2 * ((2 + Real.exp d) * B / u)) * ν univ)) ^
      (1 / (2 : ℝ≥0∞).toReal) < ENNReal.ofReal ε := by
    rw [he, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hw hu0.le) (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff hε, ← Real.sqrt_eq_rpow]
    have hEq : ε ^ 2 * u = A := by dsimp [u]; field_simp
    have hlt : w / u < ε ^ 2 := (div_lt_iff₀ hu0).2 (by dsimp [A] at hEq; nlinarith)
    calc Real.sqrt (w / u) < Real.sqrt (ε ^ 2) :=
          Real.sqrt_lt_sqrt (div_nonneg hw hu0.le) hlt
      _ = ε := Real.sqrt_sq hε.le
  obtain ⟨hne, hlog⟩ := hbound u hu 2 two_ne_zero ENNReal.ofNat_ne_top
    (ENNReal.ofReal ε) hη
  rw [l2BracketingNumber_eq_lpBracketingNumber]
  refine ⟨hne, hlog.trans (le_of_eq ?_)⟩
  have hp : u ^ ((d : ℝ) / α) =
      A ^ ((d : ℝ) / α) * ε ^ (-(2 * ((d : ℝ) / α))) := by
    dsimp [u]
    rw [Real.div_rpow hA.le (sq_nonneg ε), ← Real.rpow_natCast,
      ← Real.rpow_mul hε.le, Real.rpow_neg hε.le, div_eq_mul_inv]
    norm_num
  rw [hp]
  ring

/-- **The entropy integral in Example 3.4.25** (p. 460). For smoothness exceeding
the boundary dimension, `J_[](δ) ≤ K δ^(1-d/α)` on `0 ≤ δ ≤ 1`. Thus the integral
is finite and is bounded with the power appearing in the classification example. -/
theorem exists_l2BracketingIntegral_subgraph_finiteMin_holderBall_le
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hdα : (d : ℝ) < α)
    (hL : 0 ≤ L) (hB : 0 < B) (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      l2BracketingIntegral Q δ
        (subgraphInd '' finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L)) ≤
          ENNReal.ofReal (K * δ ^ (1 - (d : ℝ) / α)) := by
  obtain ⟨C, hC, hlog⟩ := exists_log_l2BracketingNumber_subgraph_finiteMin_holderBall_le
    hc hQ hU hUc hR hUR hd hα hL hB hMB hLB k
  let q : ℝ := (d : ℝ) / α
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one hα0).2 hdα
  let G := subgraphInd '' finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L)
  refine ⟨Real.sqrt (1 + C) / (1 - q), by positivity, fun δ hδ hδ1 => ?_⟩
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) δ,
      entropyIntegrand (l2BracketingNumber Q (ENNReal.ofReal ε) G) ≤
        ENNReal.ofReal (Real.sqrt (1 + C)) * ENNReal.ofReal (ε ^ (-q)) := by
    intro ε hε
    have hε1 : ε ≤ 1 := hε.2.trans hδ1
    obtain ⟨hne, hb⟩ := hlog ε hε.1 hε1
    have hp1 : 1 ≤ ε ^ (-(2 * q)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε1 (by linarith)
    have hsq : Real.sqrt (ε ^ (-(2 * q))) = ε ^ (-q) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.1.le]
      congr 1
      ring
    rw [entropyIntegrand_eq_of_ne_top hne,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    change Real.sqrt (1 + Real.log (l2BracketingNumber Q (ENNReal.ofReal ε) G).toNat) ≤ _
    calc Real.sqrt (1 + Real.log (l2BracketingNumber Q (ENNReal.ofReal ε) G).toNat)
        ≤ Real.sqrt ((1 + C) * ε ^ (-(2 * q))) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (1 + C) * ε ^ (-q) := by
          rw [Real.sqrt_mul (by linarith), hsq]
  change l2BracketingIntegral Q δ G ≤ _
  unfold l2BracketingIntegral bracketingIntegral
  calc ∫⁻ ε in Ioc 0 δ, entropyIntegrand
        (bracketingNumber (L2Admissible Q) (l2BracketSize Q) (ENNReal.ofReal ε) G)
      ≤ ∫⁻ ε in Ioc 0 δ, ENNReal.ofReal (Real.sqrt (1 + C)) *
          ENNReal.ofReal (ε ^ (-q)) := setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (Real.sqrt (1 + C)) *
        ENNReal.ofReal (δ ^ (1 - q) / (1 - q)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow_neg hq1 hδ]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      dsimp [q]
      ring

/-- **An all-radius modulus for smooth boundaries**: `J_[](δ) ≤ aδ+bδ^(1-d/α)`.
The linear term controls radii larger than one, as required when using the maximal
inequality in the classification-rate theorem. -/
theorem exists_l2BracketingIntegral_subgraph_finiteMin_holderBall_le_all
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hdα : (d : ℝ) < α)
    (hL : 0 ≤ L) (hB : 0 < B) (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) (k : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ δ : ℝ, 0 ≤ δ →
      l2BracketingIntegral Q δ
        (subgraphInd '' finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L)) ≤
          ENNReal.ofReal (a * δ + b * δ ^ (1 - (d : ℝ) / α)) := by
  obtain ⟨b, hb, hJ⟩ := exists_l2BracketingIntegral_subgraph_finiteMin_holderBall_le
    hc hQ hU hUc hR hUR hd hα hdα hL hB hMB hLB k
  obtain ⟨C, _, hlog⟩ := exists_log_l2BracketingNumber_subgraph_finiteMin_holderBall_le
    hc hQ hU hUc hR hUR hd hα hL hB hMB hLB k
  let G := subgraphInd '' finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L)
  have hN : l2BracketingNumber Q 1 G ≠ ⊤ := by
    simpa [G] using (hlog 1 zero_lt_one le_rfl).1
  let a := Real.sqrt (1 + Real.log (l2BracketingNumber Q 1 G).toNat)
  have ha : 0 < a := Real.sqrt_pos.2 (by
    have := Real.log_natCast_nonneg (l2BracketingNumber Q 1 G).toNat
    linarith)
  let r : ℝ := 1 - (d : ℝ) / α
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  have hr : 0 < r := sub_pos.2 ((div_lt_one hα0).2 hdα)
  refine ⟨a, b, ha, hb, fun δ hδ => ?_⟩
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · exact (hJ δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have h01 := hJ 1 zero_le_one le_rfl
  simp only [Real.one_rpow, mul_one] at h01
  have hpt : ∀ ε ∈ Ioc (1 : ℝ) δ,
      entropyIntegrand (l2BracketingNumber Q (ENNReal.ofReal ε) G) ≤ ENNReal.ofReal a := by
    intro ε hε
    have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
      simpa using ENNReal.ofReal_le_ofReal hε.1.le
    exact (entropyIntegrand_mono (bracketingNumber_antitone_radius he)).trans
      (le_of_eq (entropyIntegrand_eq_of_ne_top hN))
  have hs : Ioc (0 : ℝ) δ ⊆ Ioc 0 1 ∪ Ioc 1 δ := by
    intro ε hε
    rcases le_or_gt ε 1 with he | he
    · exact Or.inl ⟨hε.1, he⟩
    · exact Or.inr ⟨he, hε.2⟩
  change l2BracketingIntegral Q δ G ≤ _
  unfold l2BracketingIntegral bracketingIntegral
  calc ∫⁻ ε in Ioc 0 δ, entropyIntegrand
        (bracketingNumber (L2Admissible Q) (l2BracketSize Q) (ENNReal.ofReal ε) G)
      ≤ (∫⁻ ε in Ioc 0 1, entropyIntegrand
          (l2BracketingNumber Q (ENNReal.ofReal ε) G)) +
        ∫⁻ ε in Ioc 1 δ, entropyIntegrand
          (l2BracketingNumber Q (ENNReal.ofReal ε) G) :=
            (lintegral_mono_set hs).trans (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal b + ∫⁻ _ in Ioc (1 : ℝ) δ, ENNReal.ofReal a :=
      add_le_add h01 (setLIntegral_mono' measurableSet_Ioc hpt)
    _ = ENNReal.ofReal (b + a * (δ - 1)) := by
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul ha.le,
        ← ENNReal.ofReal_add hb.le (mul_nonneg ha.le (by linarith))]
    _ ≤ ENNReal.ofReal (a * δ + b * δ ^ r) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hp := Real.one_le_rpow hδ1.le hr.le
      nlinarith

private theorem measurable_classifier_in_finiteMin {k : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {m : ℕ} {α M L : ℝ} {θ : ((Fin d → ℝ) × ℝ) → Bool}
    (hθ : classifierIndicator θ ∈ subgraphInd ''
      finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L)) : Measurable θ := by
  obtain ⟨_, ⟨f, hf, rfl⟩, heq⟩ := hθ
  have hmf : ∀ i, Measurable (f i) := by
    intro i
    obtain ⟨g, hg, he⟩ := hf i
    rw [← he]
    exact measurable_indicator_of_mem_holderBall hU hg
  have hm : Measurable (classifierIndicator θ) := by
    rw [← heq]
    exact measurable_subgraphInd (measurable_minBoundary hmf)
  apply measurable_to_bool
  have he : θ ⁻¹' {true} = classifierIndicator θ ⁻¹' {(1 : ℝ)} := by
    ext x
    cases hx : θ x <;> simp [classifierIndicator, hx]
  rw [he]
  exact hm (measurableSet_singleton 1)

open ProbabilityTheory MEstimators SupportVectorMachines

/-- **Example 3.4.25 for finite intersections and a finite margin exponent**
(p. 460). Any fixed number `k+1` of Hölder subgraphs has the same excess-risk
exponent `(κ+1)/(κ+2+κd/α)` as a single subgraph. Constants may depend on `k`. -/
theorem classification_rate_finiteMin_smooth_subgraphs {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    (μ : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure μ] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hμ : μ ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hdα : (d : ℝ) < α)
    (hL : 0 ≤ L) (hB : 0 < B) (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) (k : ℕ)
    (κ : Kernel ((Fin d → ℝ) × ℝ) Bool) [IsMarkovKernel κ]
    {Z : ℕ → Ω → ((Fin d → ℝ) × ℝ) × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ)
    (S : Set (((Fin d → ℝ) × ℝ) → Bool))
    (hS : classifierIndicator '' S ⊆ subgraphInd ''
      finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L))
    (hθ0 : bayesClassifier κ ∈ S) (θh : ℕ → Ω → ((Fin d → ℝ) × ℝ) → Bool)
    (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          powerClassificationRate kap (1 - (d : ℝ) / α) n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
          powerClassificationRate kap (1 - (d : ℝ) / α) n := by
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_l2BracketingIntegral_subgraph_finiteMin_holderBall_le_all
    hc hμ hU hUc hR hUR hd hα hdα hL hB hMB hLB k
  exact classification_rate_power_bracketing μ κ hZ hind hlaw S
    (fun θ hθ => measurable_classifier_in_finiteMin hU (hS ⟨θ, hθ, rfl⟩)) hθ0 θh hθh hC hkap
    (sub_pos.2 ((div_lt_one hα0).2 hdα))
    (by
      have hd0 : 0 < (d : ℝ) / α := by positivity
      linarith) ha.le hb.le
    (fun t ht => (bracketingIntegral_mono_set hS).trans (hJ t ht)) hT hnear

/-- **Example 3.4.25, bounded-away-margin endpoint for finite intersections**
(p. 460). The excess-risk rate is `n^(-α/(α+d))` for a fixed number of
component boundaries, under an almost-sure positive margin gap. -/
theorem classification_rate_finiteMin_smooth_subgraphs_boundedAway {Ω : Type*}
    [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    (μ : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure μ] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hμ : μ ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hdα : (d : ℝ) < α)
    (hL : 0 ≤ L) (hB : 0 < B) (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) (k : ℕ)
    (κ : Kernel ((Fin d → ℝ) × ℝ) Bool) [IsMarkovKernel κ]
    {Z : ℕ → Ω → ((Fin d → ℝ) × ℝ) × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ)
    (S : Set (((Fin d → ℝ) × ℝ) → Bool))
    (hS : classifierIndicator '' S ⊆ subgraphInd ''
      finiteMinClass k ((fun f => U.indicator f) '' holderBall U m α M L))
    (hθ0 : bayesClassifier κ ∈ S) (θh : ℕ → Ω → ((Fin d → ℝ) × ℝ) → Bool)
    (hθh : ∀ n ω, θh n ω ∈ S) {gap : ℝ} (hgap0 : 0 < gap)
    (hgap : ∀ᵐ x ∂μ, gap ≤ |2 * condProb κ x - 1|)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          boundedAwayClassificationRate (1 - (d : ℝ) / α) n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
          boundedAwayClassificationRate (1 - (d : ℝ) / α) n := by
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_l2BracketingIntegral_subgraph_finiteMin_holderBall_le_all
    hc hμ hU hUc hR hUR hd hα hdα hL hB hMB hLB k
  exact classification_rate_power_bracketing_boundedAway μ κ hZ hind hlaw S
    (fun θ hθ => measurable_classifier_in_finiteMin hU (hS ⟨θ, hθ, rfl⟩)) hθ0 θh hθh
    hgap0 (sub_pos.2 ((div_lt_one hα0).2 hdα))
    (by
      have hd0 : 0 < (d : ℝ) / α := by positivity
      linarith) ha.le hb.le hgap
    (fun t ht => (bracketingIntegral_mono_set hS).trans (hJ t ht)) hnear

/-- Intersection of the subgraphs with boundaries `a x` and `-a x` on `(-1,1)`. -/
noncomputable def smoothIntersectionClassifier (a : ℝ) (z : (Fin 1 → ℝ) × ℝ) : Bool :=
  smoothBoundaryClassifier a z && smoothBoundaryClassifier (-a) z

private noncomputable def intersectionFamily (a : ℝ) (i : Fin 2) : (Fin 1 → ℝ) → ℝ :=
  (ball (0 : Fin 1 → ℝ) 1).indicator fun x => (if i = 0 then a else -a) * x 0

private theorem intersection_indicator (a : ℝ) :
    classifierIndicator (smoothIntersectionClassifier a) =
      subgraphInd (minBoundary 1 (intersectionFamily a)) := by
  funext z
  have he : z.2 < minBoundary 1 (intersectionFamily a) z.1 ↔
      (z.2 < (ball (0 : Fin 1 → ℝ) 1).indicator (fun x => a * x 0) z.1 ∧
       z.2 < (ball (0 : Fin 1 → ℝ) 1).indicator (fun x => -a * x 0) z.1) := by
    rw [lt_minBoundary_iff]
    constructor
    · intro h
      exact ⟨by simpa [intersectionFamily] using h 0,
        by simpa [intersectionFamily] using h 1⟩
    · rintro ⟨hp, hm⟩ i
      fin_cases i
      · simpa [intersectionFamily] using hp
      · simpa [intersectionFamily] using hm
  simp [classifierIndicator, subgraphInd, smoothIntersectionClassifier,
    smoothBoundaryClassifier, Set.indicator, he]

private theorem intersection_in_class {a : ℝ} (ha : |a| ≤ 1) :
    classifierIndicator (smoothIntersectionClassifier a) ∈ subgraphInd '' finiteMinClass 1
      ((fun f => (ball (0 : Fin 1 → ℝ) 1).indicator f) '' holderBall (ball 0 1) 1 2 1 1) := by
  refine ⟨minBoundary 1 (intersectionFamily a), ⟨intersectionFamily a, ?_, rfl⟩,
    (intersection_indicator a).symm⟩
  intro i
  refine ⟨fun x : Fin 1 → ℝ => (if i = 0 then a else -a) * x 0, ?_, rfl⟩
  apply smul_coord_mem_holderBall
  split_ifs <;> simpa using ha

private theorem measurable_intersection {a : ℝ} (ha : |a| ≤ 1) :
    Measurable (smoothIntersectionClassifier a) :=
  measurable_classifier_in_finiteMin isOpen_ball (intersection_in_class ha)

/-- A symmetric horizontal law, with mass `1/2` at each of `-1/2` and `1/2`. -/
noncomputable def smoothIntersectionBaseLaw : Measure (Fin 1 → ℝ) :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (fun _ => (1 / 2 : ℝ)) +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (fun _ => -(1 / 2 : ℝ))

instance isProbabilityMeasure_smoothIntersectionBaseLaw :
    IsProbabilityMeasure smoothIntersectionBaseLaw := by
  refine ⟨?_⟩
  norm_num [smoothIntersectionBaseLaw]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Input law for the intersection model, with symmetric horizontal coordinate
and independent uniform vertical coordinate on `[-1,0]`. -/
noncomputable def smoothIntersectionInputLaw : Measure ((Fin 1 → ℝ) × ℝ) :=
  smoothIntersectionBaseLaw.prod (volume.restrict (Icc (-1 : ℝ) 0))

instance isProbabilityMeasure_smoothIntersectionInputLaw :
    IsProbabilityMeasure smoothIntersectionInputLaw := by
  have : IsProbabilityMeasure (volume.restrict (Icc (-1 : ℝ) 0)) := ⟨by simp⟩
  unfold smoothIntersectionInputLaw
  infer_instance

/-- Noisy labels with conditional error probability `1/4` relative to the
intersection classifier with boundary `min(x,-x)`. -/
noncomputable def smoothIntersectionLabelKernel : Kernel ((Fin 1 → ℝ) × ℝ) Bool :=
  coinLabelKernel.comap (smoothIntersectionClassifier 1) (measurable_intersection (by norm_num))

instance isMarkovKernel_smoothIntersectionLabelKernel :
    IsMarkovKernel smoothIntersectionLabelKernel := by
  unfold smoothIntersectionLabelKernel
  infer_instance

private theorem intersection_model_bayes :
    bayesClassifier smoothIntersectionLabelKernel = smoothIntersectionClassifier 1 := by
  funext z
  change decide (1 / 2 < condProb coinLabelKernel (smoothIntersectionClassifier 1 z)) = _
  rw [condProb_coinLabelKernel]
  cases smoothIntersectionClassifier 1 z <;> norm_num

private theorem intersection_model_gap :
    ∀ᵐ z ∂smoothIntersectionInputLaw,
      (1 / 2 : ℝ) ≤ |2 * condProb smoothIntersectionLabelKernel z - 1| := by
  refine Eventually.of_forall fun z => ?_
  change (1 / 2 : ℝ) ≤ |2 * condProb coinLabelKernel (smoothIntersectionClassifier 1 z) - 1|
  rw [condProb_coinLabelKernel]
  cases smoothIntersectionClassifier 1 z <;> norm_num

/-- The two different intersections used by the empirical risk minimizer. -/
noncomputable def smoothIntersectionModelClass : Finset (((Fin 1 → ℝ) × ℝ) → Bool) := by
  classical
  exact {smoothIntersectionClassifier 1, smoothIntersectionClassifier (1 / 2)}

private theorem intersection_model_class :
    classifierIndicator '' (smoothIntersectionModelClass : Set (((Fin 1 → ℝ) × ℝ) → Bool)) ⊆
      subgraphInd '' finiteMinClass 1
        ((fun f => (ball (0 : Fin 1 → ℝ) 1).indicator f) '' holderBall (ball 0 1) 1 2 1 1) := by
  classical
  rintro _ ⟨θ, hθ, rfl⟩
  have hmem : θ = smoothIntersectionClassifier 1 ∨ θ = smoothIntersectionClassifier (1 / 2) :=
    by simpa [smoothIntersectionModelClass] using hθ
  rcases hmem with rfl | rfl <;> exact intersection_in_class (by norm_num)

private theorem intersection_model_density :
    smoothIntersectionInputLaw ≤ (1 : ℝ≥0∞) • smoothIntersectionBaseLaw.prod volume := by
  simpa [smoothIntersectionInputLaw] using Measure.prod_mono
    (le_refl smoothIntersectionBaseLaw) (Measure.restrict_le_self (μ := volume))

private theorem intersection_model_box :
    ∀ x ∈ ball (0 : Fin 1 → ℝ) 1, ∀ i, |x i - (0 : Fin 1 → ℝ) i| ≤ 1 := by
  intro x hx i
  simp only [Pi.zero_apply, sub_zero, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans (mem_ball_zero_iff.1 hx).le

/-- **Non-vacuity for finite intersections at the bounded-away-margin endpoint**.
The data-dependent ERM compares boundaries `min(x,-x)` and `min(x/2,-x/2)`.
Both components are active on input events of positive probability. Labels are
noisy with error probability `1/4`, and the excess-risk bound is `n^(-2/3)`. -/
theorem classification_rate_finiteMin_smooth_subgraphs_boundedAway_nonvacuous :
    ∃ hs : smoothIntersectionModelClass.Nonempty,
    BoundedOuterProb
      (fun _ => Measure.infinitePi fun _ : ℕ =>
        smoothIntersectionInputLaw ⊗ₘ smoothIntersectionLabelKernel)
      fun n (ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool) =>
        Real.sqrt (∫ z, zeroOneLoss (ermClassifier smoothIntersectionModelClass hs
            (fun i : Fin n => ω i)) z
              ∂(smoothIntersectionInputLaw ⊗ₘ smoothIntersectionLabelKernel) -
          ∫ z, zeroOneLoss (bayesClassifier smoothIntersectionLabelKernel) z
            ∂(smoothIntersectionInputLaw ⊗ₘ smoothIntersectionLabelKernel)) /
          boundedAwayClassificationRate (1 - (1 : ℝ) / 2) n := by
  classical
  have hs : smoothIntersectionModelClass.Nonempty := by simp [smoothIntersectionModelClass]
  refine ⟨hs, ?_⟩
  let s := smoothIntersectionModelClass
  have hθ0 : bayesClassifier smoothIntersectionLabelKernel ∈ s := by
    rw [intersection_model_bayes]
    simp [s, smoothIntersectionModelClass]
  let P := smoothIntersectionInputLaw ⊗ₘ smoothIntersectionLabelKernel
  have hZ : ∀ i, Measurable fun ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool => ω i :=
    fun i => measurable_pi_apply i
  have hind : iIndepFun (fun i (ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool) => ω i)
      (Measure.infinitePi fun _ : ℕ => P) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => id) fun _ => measurable_id
  have hlaw : ∀ i, (Measure.infinitePi fun _ : ℕ => P).map
      (fun ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool => ω i) = P :=
    fun i => Measure.infinitePi_map_eval _ i
  have hnear := boundedOuterProb_ermClassifier_near
    (Pr := Measure.infinitePi fun _ : ℕ => P)
    (Z := fun i (ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool) => ω i)
    s hs hθ0 (fun n => boundedAwayClassificationRate (1 - (1 : ℝ) / 2) n ^ 2)
    (fun _ => sq_nonneg _)
  have h := classification_rate_finiteMin_smooth_subgraphs_boundedAway smoothIntersectionInputLaw
    (c := 1) (by simp) intersection_model_density isOpen_ball
    (convex_ball (0 : Fin 1 → ℝ) 1) (by norm_num) intersection_model_box
    (m := 1) (α := 2) (M := 1) (L := 1) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 smoothIntersectionLabelKernel hZ hind hlaw s
    intersection_model_class hθ0 (fun n ω => ermClassifier s hs (fun i : Fin n => ω i))
    (fun _ _ => ermClassifier_mem s hs _) (gap := 1 / 2) (by norm_num) intersection_model_gap
    (by simpa only [Nat.cast_one] using hnear)
  simpa only [Nat.cast_one] using h

/-- Each component of `min(x,-x)` is essential on the model support. Removing
either component changes predictions throughout a rectangle of input probability `1/8`. -/
theorem smoothIntersectionModel_nonredundant :
    let xPos : Fin 1 → ℝ := fun _ => 1 / 2
    let xNeg : Fin 1 → ℝ := fun _ => -(1 / 2)
    smoothIntersectionInputLaw ({xPos} ×ˢ Icc (-1 / 4 : ℝ) 0) = ENNReal.ofReal (1 / 8 : ℝ) ∧
    smoothIntersectionInputLaw ({xNeg} ×ˢ Icc (-1 / 4 : ℝ) 0) = ENNReal.ofReal (1 / 8 : ℝ) ∧
    (∀ z ∈ {xPos} ×ˢ Icc (-1 / 4 : ℝ) 0,
      smoothIntersectionClassifier 1 z ≠ smoothBoundaryClassifier 1 z) ∧
    (∀ z ∈ {xNeg} ×ˢ Icc (-1 / 4 : ℝ) 0,
      smoothIntersectionClassifier 1 z ≠ smoothBoundaryClassifier (-1) z) := by
  let xPos : Fin 1 → ℝ := fun _ => 1 / 2
  let xNeg : Fin 1 → ℝ := fun _ => -(1 / 2)
  have hbp : smoothIntersectionBaseLaw {xPos} = ENNReal.ofReal (1 / 2 : ℝ) := by
    simp [smoothIntersectionBaseLaw, ← show (fun _ : Fin 1 => (1 / 2 : ℝ)) = xPos from rfl]
    intro he
    have h0 := congrFun he (0 : Fin 1)
    norm_num at h0
  have hbm : smoothIntersectionBaseLaw {xNeg} = ENNReal.ofReal (1 / 2 : ℝ) := by
    simp [smoothIntersectionBaseLaw, ← show (fun _ : Fin 1 => -(1 / 2 : ℝ)) = xNeg from rfl]
    intro he
    have h0 := congrFun he (0 : Fin 1)
    norm_num at h0
  have hv : (volume.restrict (Icc (-1 : ℝ) 0)) (Icc (-1 / 4 : ℝ) 0) =
      ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [Measure.restrict_apply measurableSet_Icc]
    have hsub : Icc (-1 / 4 : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 := by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    rw [inter_eq_left.2 hsub, Real.volume_Icc]
    norm_num
  have hp : xPos ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro i
    norm_num [xPos]
  have hm : xNeg ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro i
    norm_num [xNeg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change smoothIntersectionBaseLaw.prod (volume.restrict (Icc (-1 : ℝ) 0))
      ({xPos} ×ˢ Icc (-1 / 4 : ℝ) 0) = _
    rw [Measure.prod_prod, hbp, hv, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · change smoothIntersectionBaseLaw.prod (volume.restrict (Icc (-1 : ℝ) 0))
      ({xNeg} ×ˢ Icc (-1 / 4 : ℝ) 0) = _
    rw [Measure.prod_prod, hbm, hv, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    have he : x = xPos := mem_singleton_iff.1 hx
    subst x
    have hpos : smoothBoundaryClassifier 1 (xPos, t) = true := by
      change decide (t < (ball 0 1).indicator (fun x : Fin 1 → ℝ => 1 * x 0) xPos) = true
      rw [indicator_of_mem hp]
      norm_num [xPos]
      linarith [ht.2]
    have hneg : smoothBoundaryClassifier (-1) (xPos, t) = false := by
      change decide (t < (ball 0 1).indicator (fun x : Fin 1 → ℝ => -1 * x 0) xPos) = false
      rw [indicator_of_mem hp]
      norm_num [xPos]
      linarith [ht.1]
    simp [smoothIntersectionClassifier, hpos, hneg]
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    have he : x = xNeg := mem_singleton_iff.1 hx
    subst x
    have hpos : smoothBoundaryClassifier 1 (xNeg, t) = false := by
      change decide (t < (ball 0 1).indicator (fun x : Fin 1 → ℝ => 1 * x 0) xNeg) = false
      rw [indicator_of_mem hm]
      norm_num [xNeg]
      linarith [ht.1]
    have hneg : smoothBoundaryClassifier (-1) (xNeg, t) = true := by
      change decide (t < (ball 0 1).indicator (fun x : Fin 1 → ℝ => -1 * x 0) xNeg) = true
      rw [indicator_of_mem hm]
      norm_num [xNeg]
      linarith [ht.2]
    simp [smoothIntersectionClassifier, hpos, hneg]

end EmpiricalProcess.RateApplications
