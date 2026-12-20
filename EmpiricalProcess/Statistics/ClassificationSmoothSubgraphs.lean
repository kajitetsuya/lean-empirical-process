/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.SmoothFunctions
import EmpiricalProcess.Donsker.UniformEntropyDonsker
import EmpiricalProcess.Statistics.ClassificationBayes

/-!
# Bracketing smooth decision boundaries

The entropy step of Example 3.4.25 of van der Vaart and Wellner (2023), p. 460,
combines Theorem 2.7.1 with Corollary 2.7.22. Uniform nets of boundary functions
give brackets of subgraph indicators because a vertical band of width `2ε` has
measure at most `2cεν(Y)` under `Q ≤ c (ν ⊗ λ)`.

The resulting polynomial logarithmic entropy and its integral yield the finite-margin
classification rate through Theorem 3.4.23. In boundary dimension `d` the excess-risk
exponent is `(κ+1)/(κ+2+κd/α)`. A noisy-label, sample-dependent two-boundary empirical
risk minimizer discharges every hypothesis of the classification theorem.
The bounded-away-margin endpoint is `classification_rate_smooth_subgraphs_boundedAway`.
Fixed finite intersections are `classification_rate_finiteMin_smooth_subgraphs` and
`classification_rate_finiteMin_smooth_subgraphs_boundedAway`. These smooth results assume
positive boundary dimension. Input dimension one is `classification_rate_realThreshold`
and `classification_rate_realThreshold_boundedAway`, with localized threshold entropy.

The domain is an open convex subset of a box in `ℝ^d`, so classifiers live on
`ℝ^d × ℝ`. Boundary functions are set equal to zero outside the domain. The
measure `ν` is any finite measure, and `Q` is any finite measure satisfying the
displayed domination. These hypotheses include bounded Lebesgue densities on
bounded input domains. Smoothness and norms use the library's coordinate convention.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

variable {d : ℕ}

/-- **Smooth subgraph bracketing, with explicit constants** (the entropy construction
of Example 3.4.25, p. 460). For jets bounded by `B`, a parameter `u ≥ 1` gives
at most `jetBracketBound d m α R u` brackets, each of `L_p(Q)` size less than `η`
whenever `η > (2c(2+exp d)Bν(univ)/u)^(1/p)`. -/
theorem lpBracketingNumber_subgraph_jetClass_le
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hQ : Q ≤ c • ν.prod volume) {A : Set (Fin d → ℝ)}
    (hAc : IsPreconnected A) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hAR : ∀ x ∈ A, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α B : ℝ}
    (hα : (m : ℝ) < α) (hB : 0 < B) {G : Set ((Fin d → ℝ) → ℝ)}
    (hG : G ⊆ jetClass A m α B B) (hm : ∀ f ∈ G, Measurable (A.indicator f))
    {u : ℝ} (hu : 1 ≤ u) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {η : ℝ≥0∞}
    (hη : (c * (ENNReal.ofReal (2 * ((2 + Real.exp d) * B / u)) * ν univ)) ^
      (1 / p.toReal) < η) :
    ∃ n : ℕ, (n : ℝ) ≤ jetBracketBound d m α R u ∧
      lpBracketingNumber Q p η
        (subgraphInd '' ((fun f => A.indicator f) '' G)) ≤ n := by
  classical
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  let δ : ℝ := (1 / u) ^ α⁻¹
  have hb0 : 0 < 1 / u := by positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hb0 _
  have hδα : δ ^ α = 1 / u := Real.rpow_inv_rpow hb0.le hα0.ne'
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hb0.le
    ((div_le_one hu0).2 hu) (inv_nonneg.2 hα0.le)
  obtain ⟨S, hSG, hSc, hnet⟩ := exists_supNet_jetClass_box hAc hR hAR hα
    hB.le hB hδ hδ1 hG
  have hcount : (S.card : ℝ) ≤ jetBracketBound d m α R u := by
    refine hSc.trans (le_of_eq ?_)
    unfold jetBracketBound
    have h1 : 2 * B / (B * δ ^ α) = 2 * u := by
      rw [hδα]
      field_simp
    have h2 : 2 * R / δ = 2 * R * u ^ α⁻¹ := by
      dsimp [δ]
      rw [div_eq_mul_inv, ← Real.inv_rpow hb0.le]
      simp
    rw [h1, h2]
  let T := S.image fun f => A.indicator f
  have hTm : ∀ g ∈ T, Measurable g := by
    rintro _ hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    exact hm f (hSG hf)
  have hnet' : ∀ f ∈ (fun f => A.indicator f) '' G, ∃ g ∈ T,
      ∀ x, |f x - g x| ≤ (2 + Real.exp d) * B / u := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hnet f hf
    refine ⟨A.indicator g, Finset.mem_image.2 ⟨g, hg, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      simpa only [hδα, div_eq_mul_inv, mul_assoc, one_mul] using hfg x hx
    · simp only [indicator_of_notMem hx, sub_self, abs_zero]
      positivity
  have hN := lpBracketingNumber_subgraph_le hQ T hTm
    (by positivity : 0 ≤ (2 + Real.exp d) * B / u) hnet' hp0 hptop hη
  exact ⟨S.card, hcount, hN.trans (by exact_mod_cast Finset.card_image_le)⟩

/-- **The Hölder boundary class in Example 3.4.25** (p. 460), for every smoothness
order `α > m`. The cutoff makes no assumption on the boundary functions outside `U`.
Measurability of every boundary used in the brackets follows from Hölder smoothness. -/
theorem lpBracketingNumber_subgraph_holderBall_le
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hα : (m : ℝ) < α) (hL : 0 ≤ L) (hB : 0 < B)
    (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) {u : ℝ} (hu : 1 ≤ u)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {η : ℝ≥0∞}
    (hη : (c * (ENNReal.ofReal (2 * ((2 + Real.exp d) * B / u)) * ν univ)) ^
      (1 / p.toReal) < η) :
    ∃ n : ℕ, (n : ℝ) ≤ jetBracketBound d m α R u ∧
      lpBracketingNumber Q p η
        (subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L)) ≤ n := by
  exact lpBracketingNumber_subgraph_jetClass_le hQ hUc.isPreconnected hR
    hUR hα hB ((holderBall_subset_jetClass hU hUc hα hL).trans
      (jetClass_mono subset_rfl hMB hLB))
    (fun _ hf => measurable_indicator_of_mem_holderBall hU hf) hu hp0 hptop hη

private theorem exists_log_jetBracketBound_le_power (m : ℕ) {α R : ℝ}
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

/-- **Polynomial entropy of smooth boundaries** (Example 3.4.25, p. 460). The constant
is independent of `u` and the bracket radius. With `L₂` brackets of radius proportional
to `u^(-1/2)`, the bound has exponent `2d/α` in the radius, as in the book with input
dimension `d+1`. The bracketing number itself, and its logarithm, are bounded here.
The radius and entropy-integral forms below give the corresponding analytic bounds. -/
theorem exists_log_lpBracketingNumber_subgraph_holderBall_le
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hL : 0 ≤ L) (hB : 0 < B)
    (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ →
      ∀ η : ℝ≥0∞,
      (c * (ENNReal.ofReal (2 * ((2 + Real.exp d) * B / u)) * ν univ)) ^
        (1 / p.toReal) < η →
      lpBracketingNumber Q p η
        (subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L)) ≠ ⊤ ∧
      Real.log (lpBracketingNumber Q p η
        (subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L))).toNat ≤
          K * u ^ ((d : ℝ) / α) := by
  obtain ⟨K, hK, hpow⟩ := exists_log_jetBracketBound_le_power m hd
    (lt_of_le_of_lt (Nat.cast_nonneg _) hα) hR
  refine ⟨K, hK, fun u hu p hp0 hptop η hη => ?_⟩
  obtain ⟨n, hn, hN⟩ := lpBracketingNumber_subgraph_holderBall_le hQ hU hUc hR
    hUR hα hL hB hMB hLB hu hp0 hptop hη
  have hne := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hN
  refine ⟨hne, ?_⟩
  have hlogn : Real.log n ≤ Real.log (jetBracketBound d m α R u) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_jetBracketBound d m α hR (by linarith))
    · exact Real.log_le_log (by exact_mod_cast hn0) hn
  have hNat := ENat.toNat_le_toNat hN (ENat.natCast_ne_top n)
  simp only [ENat.toNat_natCast] at hNat
  have hlogN : Real.log (lpBracketingNumber Q p η
      (subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L))).toNat ≤
      Real.log n := by
    rcases Nat.eq_zero_or_pos (lpBracketingNumber Q p η
      (subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L))).toNat with hz | hz
    · rw [hz, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg n
    · exact Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast hNat)
  exact hlogN.trans (hlogn.trans (hpow u hu))

/-- **The radius form of the entropy bound in Example 3.4.25** (p. 460): the
logarithmic `L₂(Q)` bracketing number is at most `C ε^(-2d/α)` for `0 < ε ≤ 1`.
The constant is uniform over the radius. Input dimension is `d+1`. -/
theorem exists_log_l2BracketingNumber_subgraph_holderBall_le
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hL : 0 ≤ L) (hB : 0 < B)
    (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      l2BracketingNumber Q (ENNReal.ofReal ε)
        (subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L)) ≠ ⊤ ∧
      Real.log (l2BracketingNumber Q (ENNReal.ofReal ε)
        (subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L))).toNat ≤
          C * ε ^ (-(2 * ((d : ℝ) / α))) := by
  obtain ⟨K, hK, hbound⟩ := exists_log_lpBracketingNumber_subgraph_holderBall_le
    hQ hU hUc hR hUR hd hα hL hB hMB hLB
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
theorem exists_l2BracketingIntegral_subgraph_holderBall_le
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hdα : (d : ℝ) < α)
    (hL : 0 ≤ L) (hB : 0 < B) (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      l2BracketingIntegral Q δ
        (subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L)) ≤
          ENNReal.ofReal (K * δ ^ (1 - (d : ℝ) / α)) := by
  obtain ⟨C, hC, hlog⟩ := exists_log_l2BracketingNumber_subgraph_holderBall_le
    hc hQ hU hUc hR hUR hd hα hL hB hMB hLB
  let q : ℝ := (d : ℝ) / α
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one hα0).2 hdα
  let G := subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L)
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
theorem exists_l2BracketingIntegral_subgraph_holderBall_le_all
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure Q] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hQ : Q ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hdα : (d : ℝ) < α)
    (hL : 0 ≤ L) (hB : 0 < B) (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ δ : ℝ, 0 ≤ δ →
      l2BracketingIntegral Q δ
        (subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L)) ≤
          ENNReal.ofReal (a * δ + b * δ ^ (1 - (d : ℝ) / α)) := by
  obtain ⟨b, hb, hJ⟩ := exists_l2BracketingIntegral_subgraph_holderBall_le
    hc hQ hU hUc hR hUR hd hα hdα hL hB hMB hLB
  obtain ⟨C, _, hlog⟩ := exists_log_l2BracketingNumber_subgraph_holderBall_le
    hc hQ hU hUc hR hUR hd hα hL hB hMB hLB
  let G := subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L)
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

/-- **Non-vacuity of the smooth-boundary entropy integral**: Lebesgue input measure
on a bounded rectangle in `ℝ²`, with the full boundary ball `C²` on `(-1,1)`.
All density, smoothness and domain assumptions are discharged. The class contains
the boundaries `x ↦ x` and `x ↦ -x`, which give different subgraphs. -/
theorem exists_l2BracketingIntegral_smooth_boundary_model_le :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      l2BracketingIntegral
        ((volume.restrict (closedBall (0 : Fin 1 → ℝ) 1)).prod
          (volume.restrict (Icc (-1 : ℝ) 1))) δ
        (subgraphInd '' ((fun f => (ball (0 : Fin 1 → ℝ) 1).indicator f) ''
          holderBall (ball 0 1) 1 2 1 1)) ≤ ENNReal.ofReal (K * δ ^ (1 / 2 : ℝ)) := by
  let ν : Measure (Fin 1 → ℝ) := volume.restrict (closedBall 0 1)
  let τ : Measure ℝ := volume.restrict (Icc (-1) 1)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have : IsFiniteMeasure τ := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hQ : ν.prod τ ≤ (1 : ℝ≥0∞) • ν.prod volume := by
    simpa using Measure.prod_mono (le_refl ν) (Measure.restrict_le_self (μ := volume))
  have hUR : ∀ x ∈ ball (0 : Fin 1 → ℝ) 1, ∀ i, |x i - (0 : Fin 1 → ℝ) i| ≤ 1 := by
    intro x hx i
    simp only [Pi.zero_apply, sub_zero, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans (mem_ball_zero_iff.1 hx).le
  have h := exists_l2BracketingIntegral_subgraph_holderBall_le (c := 1) (by simp)
    hQ isOpen_ball (convex_ball (0 : Fin 1 → ℝ) 1) (by norm_num) hUR
    (m := 1) (α := 2) (M := 1) (L := 1) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [ν, τ] at h ⊢
  exact h

/-- The two smooth boundaries in the preceding model give distinct classifiers
at the interior point `(1/2,0)` of the input rectangle. -/
theorem smooth_boundary_model_distinct :
    (fun x : Fin 1 → ℝ => x 0) ∈ holderBall (ball 0 1) 1 2 1 1 ∧
    (fun x : Fin 1 → ℝ => -x 0) ∈ holderBall (ball 0 1) 1 2 1 1 ∧
    subgraphInd ((ball (0 : Fin 1 → ℝ) 1).indicator fun x => x 0)
        ((fun _ => 1 / 2), 0) = 1 ∧
    subgraphInd ((ball (0 : Fin 1 → ℝ) 1).indicator fun x => -x 0)
        ((fun _ => 1 / 2), 0) = 0 := by
  have hx : (fun _ : Fin 1 => (1 / 2 : ℝ)) ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro i
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using smul_coord_mem_holderBall (t := 1) (by norm_num)
  · simpa using smul_coord_mem_holderBall (t := -1) (by norm_num)
  · change (if 0 < (ball 0 1).indicator (fun x : Fin 1 → ℝ => x 0)
      (fun _ => 1 / 2) then 1 else 0) = 1
    rw [indicator_of_mem hx]
    norm_num
  · change (if 0 < (ball 0 1).indicator (fun x : Fin 1 → ℝ => -x 0)
      (fun _ => 1 / 2) then 1 else 0) = 0
    rw [indicator_of_mem hx]
    norm_num

open ProbabilityTheory MEstimators SupportVectorMachines

/-- The square-root excess-risk rate associated with an entropy integral of order
`t^r` and margin exponent `κ`. Squaring gives exponent `1/(2-κr/(κ+1))`. -/
noncomputable def powerClassificationRate (kap r : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-1 / (2 * (2 - kap / (kap + 1) * r)))

private theorem sqrt_mul_powerClassificationRate_sq {kap r : ℝ} {n : ℕ}
    (hden : 2 - kap / (kap + 1) * r ≠ 0) (hn : 1 ≤ n) :
    Real.sqrt n * powerClassificationRate kap r n ^ 2 =
      powerClassificationRate kap r n ^ (kap / (kap + 1) * r) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let q : ℝ := kap / (kap + 1) * r
  have hq : 2 - q ≠ 0 := hden
  change Real.sqrt n * ((n : ℝ) ^ (-1 / (2 * (2 - q)))) ^ 2 =
    ((n : ℝ) ^ (-1 / (2 * (2 - q)))) ^ q
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
    ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
  congr 1
  field_simp [hq]
  ring

/-- **Theorem 3.4.23 with a power entropy modulus** (p. 459). A classifier class
with `J_[](t) ≤ a t+b t^r`, `0<r<1`, has square-root excess risk of order
`n^[-1/(2(2-κr/(κ+1)))]` under the book's margin condition. The empirical
near-minimization error is normalized by the corresponding excess-risk rate. -/
theorem classification_rate_power_bracketing {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool) [IsMarkovKernel κ]
    {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (S : Set (X → Bool))
    (hSm : ∀ θ ∈ S, Measurable θ) (hθ0 : bayesClassifier κ ∈ S)
    (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S)
    {C kap r a b : ℝ} (hC : 0 < C) (hkap : 0 < kap) (hr : 0 < r) (hr1 : r < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : ∀ t : ℝ, 0 ≤ t → l2BracketingIntegral μ t (classifierIndicator '' S) ≤
      ENNReal.ofReal (a * t + b * t ^ r))
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          powerClassificationRate kap r n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
          powerClassificationRate kap r n := by
  let γ : ℝ := kap / (kap + 1)
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ < 1 := by dsimp [γ]; rw [div_lt_one (by linarith)]; linarith
  have hγr : γ * r < 1 := by nlinarith
  let cK : ℝ := 2 * (2 * (C / 2 ^ kap)) ^ (1 / kap)
  have hcK : 0 < cK := by dsimp [cK]; positivity
  let ρ : ℝ → ℝ := fun t => Real.sqrt (2 * (cK * t ^ 2) ^ γ)
  let r1 := ρ 1
  have hr1 : 0 < r1 := by dsimp [r1, ρ]; positivity
  have hρ : ∀ t : ℝ, 0 < t → ρ t = t ^ γ * r1 := by
    intro t ht
    simpa [ρ, r1] using (sqrt_two_mul_rpow_scale (γ := γ) (δ := 1) hcK.le ht)
  let δ := powerClassificationRate kap r
  let b' : ℝ := Real.sqrt 2 * b
  have hb' : 0 ≤ b' := by dsimp [b']; positivity
  have hδpos : ∀ n : ℕ, 1 ≤ n → 0 < δ n := fun n hn =>
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hδ1 : ∀ n : ℕ, 1 ≤ n → δ n ≤ 1 := fun n hn =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (by change 0 ≤ 2 * (2 - γ * r); nlinarith))
  refine classification_rate_l2Bracketing_bayes μ κ hZ hind hlaw S hSm hθ0 θh hθh
    hC hkap hT δ (fun _ t => a * ρ t + b' * (ρ t) ^ r)
    (fun _ t => by positivity) (β := γ) (C₀ := a * r1 + b' * r1 ^ r)
    (by linarith) (by linarith) (by positivity) ?_ ?_ ?_
    ((eventually_ge_atTop 1).mono hδpos) ((eventually_ge_atTop 1).mono hδ1) hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have hρ0 : 0 ≤ ρ t := Real.sqrt_nonneg _
    have hs : 1 ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hle : ρ t / Real.sqrt 2 ≤ ρ t := div_le_self hρ0 hs
    have hsub : classifierIndicator '' {θ | θ ∈ S ∧
        Real.sqrt (∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
          ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) < t} ⊆
        classifierIndicator '' S := image_mono fun _ h => h.1
    have hbr := (bracketingIntegral_mono_set (adm := L2Admissible μ)
      (size := l2BracketSize μ) (δ := ρ t / Real.sqrt 2) hsub).trans
      (hJ _ (by positivity))
    calc ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral μ (ρ t / Real.sqrt 2) _
        ≤ ENNReal.ofReal (Real.sqrt 2) *
          ENNReal.ofReal (a * (ρ t / Real.sqrt 2) + b * (ρ t / Real.sqrt 2) ^ r) := by
            gcongr
            exact hbr
      _ = ENNReal.ofReal (Real.sqrt 2 *
          (a * (ρ t / Real.sqrt 2) + b * (ρ t / Real.sqrt 2) ^ r)) :=
            (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal (a * ρ t + b' * (ρ t) ^ r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hp := Real.rpow_le_rpow (by positivity : 0 ≤ ρ t / Real.sqrt 2) hle hr.le
        have heq : Real.sqrt 2 * (a * (ρ t / Real.sqrt 2)) = a * ρ t := by field_simp
        dsimp [b']
        nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have hscale : ρ (t * δ n) = t ^ γ * ρ (δ n) :=
      sqrt_two_mul_rpow_scale hcK.le (by linarith)
    have hpow : (t ^ γ) ^ r ≤ t ^ γ := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ t)]
      exact Real.rpow_le_rpow_of_exponent_le ht.le (by nlinarith)
    rw [hscale, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hb' (Real.rpow_nonneg (Real.sqrt_nonneg (2 * (cK * δ n ^ 2) ^ γ)) r))
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hδ := hδpos n hn
    have hδle := hδ1 n hn
    have hp : δ n ^ γ ≤ δ n ^ (γ * r) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδle (by nlinarith)
    rw [mul_assoc (a * r1 + _), sqrt_mul_powerClassificationRate_sq (by linarith) hn, hρ _ hδ,
      Real.mul_rpow (Real.rpow_nonneg hδ.le γ) hr1.le, ← Real.rpow_mul hδ.le]
    have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg ha hr1.le)
    nlinarith

private theorem measurable_of_classifierIndicator {X : Type*} [MeasurableSpace X]
    {θ : X → Bool} (h : Measurable (classifierIndicator θ)) : Measurable θ := by
  apply measurable_to_bool
  have he : θ ⁻¹' {true} = classifierIndicator θ ⁻¹' {(1 : ℝ)} := by
    ext x
    cases hx : θ x <;> simp [classifierIndicator, hx]
  rw [he]
  exact h (measurableSet_singleton 1)

/-- **Example 3.4.25 for finite margin exponent** (p. 460). For Hölder boundaries
of order `α>d` in input dimension `d+1`, the excess risk has order
`n^[-(κ+1)/(κ+2+κd/α)]`. The statement uses its square root, normalized by
`powerClassificationRate κ (1-d/α)`. The model can be uncountable. -/
theorem classification_rate_smooth_subgraphs {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    (μ : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure μ] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hμ : μ ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hdα : (d : ℝ) < α)
    (hL : 0 ≤ L) (hB : 0 < B) (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B)
    (κ : Kernel ((Fin d → ℝ) × ℝ) Bool) [IsMarkovKernel κ]
    {Z : ℕ → Ω → ((Fin d → ℝ) × ℝ) × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ)
    (S : Set (((Fin d → ℝ) × ℝ) → Bool))
    (hS : classifierIndicator '' S ⊆
      subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L))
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
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_l2BracketingIntegral_subgraph_holderBall_le_all
    hc hμ hU hUc hR hUR hd hα hdα hL hB hMB hLB
  have hSm : ∀ θ ∈ S, Measurable θ := by
    intro θ hθ
    obtain ⟨_, ⟨f, hf, rfl⟩, heq⟩ := hS ⟨θ, hθ, rfl⟩
    apply measurable_of_classifierIndicator
    rw [← heq]
    exact measurable_subgraphInd (measurable_indicator_of_mem_holderBall hU hf)
  exact classification_rate_power_bracketing μ κ hZ hind hlaw S hSm hθ0 θh hθh hC hkap
    (sub_pos.2 ((div_lt_one hα0).2 hdα))
    (by
      have : 0 < (d : ℝ) / α := by positivity
      linarith) ha.le hb.le
    (fun t ht => (bracketingIntegral_mono_set hS).trans (hJ t ht)) hT hnear

/-- A smooth-boundary classifier on `ℝ²`, with boundary `t x` on the open unit
interval and zero outside it. -/
noncomputable def smoothBoundaryClassifier (t : ℝ) (z : (Fin 1 → ℝ) × ℝ) : Bool :=
  decide (z.2 < (ball (0 : Fin 1 → ℝ) 1).indicator (fun x => t * x 0) z.1)

private theorem measurable_smoothBoundaryClassifier (t : ℝ) :
    Measurable (smoothBoundaryClassifier t) := by
  have hlin : Measurable (fun x : Fin 1 → ℝ => t * x 0) :=
    measurable_const.mul (measurable_pi_apply (0 : Fin 1))
  have hcut : Measurable ((ball (0 : Fin 1 → ℝ) 1).indicator fun x => t * x 0) :=
    hlin.indicator isOpen_ball.measurableSet
  apply measurable_to_bool
  have he : smoothBoundaryClassifier t ⁻¹' {true} =
      {z | z.2 < (ball (0 : Fin 1 → ℝ) 1).indicator (fun x => t * x 0) z.1} := by
    ext z
    simp [smoothBoundaryClassifier]
  rw [he]
  exact measurableSet_lt measurable_snd (hcut.comp measurable_fst)

private theorem classifierIndicator_smoothBoundaryClassifier (t : ℝ) :
    classifierIndicator (smoothBoundaryClassifier t) =
      subgraphInd ((ball (0 : Fin 1 → ℝ) 1).indicator fun x => t * x 0) := by
  funext z
  simp [classifierIndicator, smoothBoundaryClassifier, subgraphInd, Set.indicator]

/-- The example's input law fixes the horizontal coordinate at `1/2` and takes
the vertical coordinate uniformly on `[0,1]`. -/
noncomputable def smoothBoundaryInputLaw : Measure ((Fin 1 → ℝ) × ℝ) :=
  (Measure.dirac (fun _ : Fin 1 => (1 / 2 : ℝ))).prod
    (volume.restrict (Icc (0 : ℝ) 1))

instance isProbabilityMeasure_smoothBoundaryInputLaw :
    IsProbabilityMeasure smoothBoundaryInputLaw := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold smoothBoundaryInputLaw
  infer_instance

/-- Labels in the example are noisy, with success probability `3/4` below the
boundary `x` and `1/4` above it. -/
noncomputable def smoothBoundaryLabelKernel : Kernel ((Fin 1 → ℝ) × ℝ) Bool :=
  coinLabelKernel.comap (smoothBoundaryClassifier 1) (measurable_smoothBoundaryClassifier 1)

instance isMarkovKernel_smoothBoundaryLabelKernel : IsMarkovKernel smoothBoundaryLabelKernel := by
  unfold smoothBoundaryLabelKernel
  infer_instance

private theorem condProb_smoothBoundaryLabelKernel (z : (Fin 1 → ℝ) × ℝ) :
    condProb smoothBoundaryLabelKernel z = if smoothBoundaryClassifier 1 z then 3 / 4 else 1 / 4 :=
  condProb_coinLabelKernel (smoothBoundaryClassifier 1 z)

private theorem bayesClassifier_smoothBoundaryLabelKernel :
    bayesClassifier smoothBoundaryLabelKernel = smoothBoundaryClassifier 1 := by
  funext z
  simp only [bayesClassifier, condProb_smoothBoundaryLabelKernel]
  cases smoothBoundaryClassifier 1 z <;> norm_num

private theorem smoothBoundary_margin (t : ℝ) (ht : 0 < t) :
    smoothBoundaryInputLaw.real {z | |condProb smoothBoundaryLabelKernel z - 1 / 2| < t} ≤
      4 * t ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have habs : ∀ z, |condProb smoothBoundaryLabelKernel z - 1 / 2| = 1 / 4 := by
    intro z
    rw [condProb_smoothBoundaryLabelKernel]
    cases smoothBoundaryClassifier 1 z <;> norm_num
  by_cases h : t ≤ 1 / 4
  · have he : {z | |condProb smoothBoundaryLabelKernel z - 1 / 2| < t} = ∅ := by
      ext z
      simp only [habs, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact h
    rw [he, measureReal_empty]
    positivity
  · exact measureReal_le_one.trans (by linarith)

/-- The two candidates in the smooth classification example. -/
noncomputable def smoothBoundaryModelClass : Finset (((Fin 1 → ℝ) × ℝ) → Bool) := by
  classical
  exact {smoothBoundaryClassifier 1, smoothBoundaryClassifier (-1)}

private theorem smoothBoundaryModelClass_nonempty : smoothBoundaryModelClass.Nonempty := by
  classical
  simp [smoothBoundaryModelClass]

private theorem smoothBoundaryModelClass_bayes_mem :
    bayesClassifier smoothBoundaryLabelKernel ∈ smoothBoundaryModelClass := by
  classical
  rw [bayesClassifier_smoothBoundaryLabelKernel]
  simp [smoothBoundaryModelClass]

private theorem smoothBoundaryModelClass_subset :
    classifierIndicator '' (smoothBoundaryModelClass : Set (((Fin 1 → ℝ) × ℝ) → Bool)) ⊆
      subgraphInd '' ((fun f => (ball (0 : Fin 1 → ℝ) 1).indicator f) ''
        holderBall (ball 0 1) 1 2 1 1) := by
  classical
  rintro _ ⟨θ, hθ, rfl⟩
  have hmem : θ = smoothBoundaryClassifier 1 ∨ θ = smoothBoundaryClassifier (-1) := by
    simpa [smoothBoundaryModelClass] using hθ
  rcases hmem with rfl | rfl
  · exact ⟨_, ⟨_, smul_coord_mem_holderBall (t := 1) (by norm_num), rfl⟩,
      (classifierIndicator_smoothBoundaryClassifier 1).symm⟩
  · exact ⟨_, ⟨_, smul_coord_mem_holderBall (t := -1) (by norm_num), rfl⟩,
      (classifierIndicator_smoothBoundaryClassifier (-1)).symm⟩

private theorem smoothBoundaryInputLaw_le :
    smoothBoundaryInputLaw ≤ (1 : ℝ≥0∞) •
      (Measure.dirac (fun _ : Fin 1 => (1 / 2 : ℝ))).prod volume := by
  simpa [smoothBoundaryInputLaw] using Measure.prod_mono
    (le_refl (Measure.dirac (fun _ : Fin 1 => (1 / 2 : ℝ))))
    (Measure.restrict_le_self (μ := volume))

private theorem smoothBoundaryDomain_box :
    ∀ x ∈ ball (0 : Fin 1 → ℝ) 1, ∀ i, |x i - (0 : Fin 1 → ℝ) i| ≤ 1 := by
  intro x hx i
  simp only [Pi.zero_apply, sub_zero, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans (mem_ball_zero_iff.1 hx).le

/-- **Non-vacuity of the classification rate for smooth boundaries**. The input
law has a continuous vertical coordinate, labels have error probability `1/4`,
and the estimator is the data-dependent empirical risk minimizer over the two
boundaries `x` and `-x`. Every hypothesis of `classification_rate_smooth_subgraphs`
is discharged. The product-density version allows the fixed horizontal coordinate.
For margin exponent one and smoothness two the excess-risk bound is `n^(-4/7)`. -/
theorem classification_rate_smooth_subgraphs_nonvacuous :
    BoundedOuterProb
      (fun _ => Measure.infinitePi fun _ : ℕ =>
        smoothBoundaryInputLaw ⊗ₘ smoothBoundaryLabelKernel)
      fun n (ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool) =>
        Real.sqrt (∫ z, zeroOneLoss (ermClassifier
            smoothBoundaryModelClass smoothBoundaryModelClass_nonempty (fun i : Fin n => ω i)) z
              ∂(smoothBoundaryInputLaw ⊗ₘ smoothBoundaryLabelKernel) -
          ∫ z, zeroOneLoss (bayesClassifier smoothBoundaryLabelKernel) z
            ∂(smoothBoundaryInputLaw ⊗ₘ smoothBoundaryLabelKernel)) /
          powerClassificationRate 1 (1 - (1 : ℝ) / 2) n := by
  classical
  let s := smoothBoundaryModelClass
  have hs : s.Nonempty := smoothBoundaryModelClass_nonempty
  have hθ0 : bayesClassifier smoothBoundaryLabelKernel ∈ s :=
    smoothBoundaryModelClass_bayes_mem
  let P := smoothBoundaryInputLaw ⊗ₘ smoothBoundaryLabelKernel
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
    s hs hθ0 (fun n => powerClassificationRate 1 (1 - (1 : ℝ) / 2) n ^ 2)
    (fun _ => sq_nonneg _)
  have h := classification_rate_smooth_subgraphs smoothBoundaryInputLaw (c := 1) (by simp)
    smoothBoundaryInputLaw_le isOpen_ball (convex_ball (0 : Fin 1 → ℝ) 1)
    (by norm_num) smoothBoundaryDomain_box
    (m := 1) (α := 2) (M := 1) (L := 1) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) smoothBoundaryLabelKernel hZ hind hlaw s
    smoothBoundaryModelClass_subset hθ0
    (fun n ω => ermClassifier s hs (fun i : Fin n => ω i))
    (fun _ _ => ermClassifier_mem s hs _) (C := 4) (kap := 1) (by norm_num) one_pos
    smoothBoundary_margin (by simpa only [Nat.cast_one] using hnear)
  simpa only [Nat.cast_one] using h

/-- The two candidate boundaries in the classification example disagree on input
probability `1/2`, so the model has a nonzero statistical distinction. -/
theorem smoothBoundaryInputLaw_disagreement :
    smoothBoundaryInputLaw {z | smoothBoundaryClassifier 1 z ≠ smoothBoundaryClassifier (-1) z} =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  let x₀ : Fin 1 → ℝ := fun _ => 1 / 2
  have hx : x₀ ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro i
    norm_num [x₀]
  have hp : (ball 0 1).indicator (fun x : Fin 1 → ℝ => (1 : ℝ) * x 0) x₀ = 1 / 2 := by
    rw [indicator_of_mem hx]
    norm_num [x₀]
  have hm : (ball 0 1).indicator (fun x : Fin 1 → ℝ => (-1 : ℝ) * x 0) x₀ = -(1 / 2) := by
    rw [indicator_of_mem hx]
    norm_num [x₀]
  have hset : Prod.mk x₀ ⁻¹'
      {z | smoothBoundaryClassifier 1 z ≠ smoothBoundaryClassifier (-1) z} ∩ Icc (0 : ℝ) 1 =
        Ico 0 (1 / 2) := by
    ext t
    change ((decide (t < (ball 0 1).indicator (fun x : Fin 1 → ℝ => 1 * x 0) x₀) ≠
      decide (t < (ball 0 1).indicator (fun x : Fin 1 → ℝ => -1 * x 0) x₀)) ∧
      0 ≤ t ∧ t ≤ 1) ↔ 0 ≤ t ∧ t < 1 / 2
    rw [hp, hm]
    norm_num only [one_div] at *
    by_cases ht : 0 ≤ t
    · have hminus : ¬ t < -(2⁻¹ : ℝ) := by linarith
      by_cases hplus : t < (2⁻¹ : ℝ)
      · simpa [hminus, ht, hplus] using (show t ≤ 1 by linarith)
      · simp [hminus, ht, hplus]
    · simp [ht]
  have hs : MeasurableSet {z | smoothBoundaryClassifier 1 z ≠ smoothBoundaryClassifier (-1) z} :=
    (measurableSet_eq_fun (measurable_smoothBoundaryClassifier 1)
      (measurable_smoothBoundaryClassifier (-1))).compl
  change (Measure.dirac x₀).prod (volume.restrict (Icc (0 : ℝ) 1)) _ = _
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hs,
    Measure.restrict_apply (hs.preimage measurable_prodMk_left), hset]
  simp

end EmpiricalProcess.RateApplications
