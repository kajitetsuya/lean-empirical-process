/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.BronsteinEntropy

/-!
# Bronštein's sharp Hausdorff entropy of convex sets, as an explicit hypothesis

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.7.4,
Lemma 2.7.12 and Corollary 2.7.13 (p. 243). Lemma 2.7.12 states Bronštein's bound
`log N(ε, 𝒞, h) ≍ ε^{−(d − 1)/2}` for the Hausdorff metric on the compact convex subsets of a
fixed bounded subset of `ℝ^d`, `d ≥ 2`, and refers to Bronštein (1976), Dudley (1984) and
Dudley (2014), Theorem 8.25, for the proof. The library proves the lower bound and the upper
bound up to a factor `log(1/ε)` (`le_log_card_of_hausdorffNet_convex`,
`exists_hausdorffNet_convex`). Here the sharp upper bound enters as the explicit hypothesis
`SharpHausdorffEntropyConvex n A`, and this file derives its consequences; the hypothesis is
proved for every `n ≥ 2` in `Bracketing/BronsteinDistance.lean`
(`sharpHausdorffEntropyConvex_bronsteinConst_pred`).

## Main results

* `SharpHausdorffEntropyConvex n A`: the sharp upper bound of Lemma 2.7.12 for the compact
  convex subsets of the closed unit ball of `ℝ^n`, with constant `A`, as a `Prop`. Bronštein's
  theorem says that it holds for some `A` whenever `n ≥ 2`.
* `SharpHausdorffEntropyConvex.exists_net`: the same bound in the ball of radius `R`,
  `log N(ε) ≤ A (R/ε)^{(n − 1)/2}` for `0 < ε ≤ R`, by scaling
  (`hausdorffEDist_smul_le`).
* `SharpHausdorffEntropyConvex.exists_convex_net`: a net of compact convex subsets of the ball,
  at the cost of the factor `2^{(n − 1)/2}`.
* `SharpHausdorffEntropyConvex.le_const`: the lower bound of Lemma 2.7.12 forces
  `A ≥ log 2 · (4n√n)^{−(n − 1)/2}` for `n ≥ 1`; in particular `A > 0`.
* `lpBracketingNumber_convexBodies_le_of_sharp`: **Corollary 2.7.13 without the logarithm**,
  `log N_[](η, 𝒞, L_p(Q)) ≤ A (2R/ε)^{(n − 1)/2}` for `η > (κ K₀ ε)^{1/p}`, every `n ≥ 1`
  (vacuous for `n = 1`, where the hypothesis fails; meaningful for `n ≥ 2`, as in the book),
  every `0 < p < ∞` and `Q ≤ κλ`; with `ε ≍ η^p` this is the book's
  `log N_[](η) ≲ η^{−(n − 1)p/2}`.

The consequences for convex functions (Corollary 2.7.15 of the book without the logarithm) are
in `Literature/ConvexRegressionSharp.lean`.

## The hypothesis

`SharpHausdorffEntropyConvex n A` is stated on the unit ball, for `0 < ε ≤ 1`, with net members
that are arbitrary sets; this is the weakest form that the arguments use, and the version on a
ball of radius `R` follows by scaling. It is true for some `A = A(n)` when `n ≥ 2`
(Bronštein (1976), E. M. Bronštein, *ε-entropy of convex sets and functions*, Siberian Math.
J. 17, 393–398; Dudley (2014), *Uniform Central Limit Theorems*, 2nd ed., Theorem 8.25; stated
in the book as Lemma 2.7.12, p. 243): for small `ε` this is Bronštein's theorem, and for `ε`
bounded below the covering numbers are bounded because the compact convex subsets of the ball
form a compact space for the Hausdorff metric. It is false for `n = 1`, where the compact
intervals of `[−1, 1]` need `≍ ε^{−2}` Hausdorff balls of radius `ε`, while the bound would be
the constant `A`; so every result here is meant for `n ≥ 2` (for functions on `ℝ^d`, `n = d + 1`
with `d ≥ 1`). The examples below show that the remaining hypotheses can hold; the
unconditional instances are in `Bracketing/BronsteinDistance.lean`.

## Book findings

None. The book's Corollary 2.7.13 is recovered with explicit constants; the area bound
`λ(C^ε ∖ εC) ≤ K₀ε` that the book uses without proof is the library's
`volume_thickening_diff_innerParallel_le`.
-/

namespace EmpiricalProcess

open Set Metric MeasureTheory
open scoped ENNReal NNReal Pointwise

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling by `c ≠ 0` multiplies Hausdorff distances by at most `‖c‖`. -/
theorem hausdorffEDist_smul_le {c : ℝ} (hc : c ≠ 0) (s t : Set E) :
    hausdorffEDist (c • s) (c • t) ≤ ‖c‖₊ • hausdorffEDist s t := by
  refine hausdorffEDist_le_of_infEDist ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [infEDist_smul₀ hc, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (infEDist_le_hausdorffEDist_of_mem hx) _
  · rintro _ ⟨x, hx, rfl⟩
    rw [infEDist_smul₀ hc, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      hausdorffEDist_comm]
    exact mul_le_mul_right (infEDist_le_hausdorffEDist_of_mem hx) _

end Scaling

section Sharp

variable {n : ℕ}

/-- **Bronštein's sharp Hausdorff entropy bound for convex sets, as a hypothesis** (van der Vaart
and Wellner (2023), Lemma 2.7.12, upper bound, p. 243; Bronštein (1976); Dudley (2014),
Theorem 8.25). For every `0 < ε ≤ 1` there is a finite family `S` of subsets of `ℝ^n` such that
every compact convex subset of the closed unit ball is within Hausdorff distance `< ε` of a
member of `S`, and `log #S ≤ A (1/ε)^{(n − 1)/2}` (written `√(1/ε)^{n − 1}`).

This is true for some `A = A(n)` when `n ≥ 2` (Bronštein's theorem for small `ε`, and
compactness of the space of compact convex subsets of the ball for `ε` bounded below), and false
for `n = 1`. It is proved for `n ≥ 2`, with an explicit constant, by
`sharpHausdorffEntropyConvex_bronsteinConst_pred`; the upper bound
`exists_hausdorffNet_convex` carries an extra factor `log(1/ε)`. -/
def SharpHausdorffEntropyConvex (n : ℕ) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ S : Finset (Set (EuclideanSpace ℝ (Fin n))),
    (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → Convex ℝ K → K ⊆ closedBall 0 1 →
      ∃ C ∈ S, hausdorffEDist K C < ENNReal.ofReal ε) ∧
    Real.log S.card ≤ A * Real.sqrt (1 / ε) ^ (n - 1)

/-- `log #s ≤ log #t` whenever `#s ≤ #t` (with `log 0 = 0`). -/
theorem log_card_le_log_card_of_card_le {α β : Type*} {s : Finset α} {t : Finset β}
    (h : s.card ≤ t.card) : Real.log s.card ≤ Real.log t.card := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h)

/-- **The sharp bound on a ball of radius `R`.** Under `SharpHausdorffEntropyConvex n A`, for
`0 < ε ≤ R` there is a finite family `S` of subsets of `ℝ^n` such that every compact convex
subset of `B(0, R)` is within Hausdorff distance `< ε` of a member of `S`, and
`log #S ≤ A (R/ε)^{(n − 1)/2}`: scale the unit-ball net by `R`. This is the upper bound of
van der Vaart and Wellner (2023), Lemma 2.7.12 (p. 243), for the bounded set `B(0, R)`; any
bounded set lies in such a ball. -/
theorem SharpHausdorffEntropyConvex.exists_net {A : ℝ} (hB : SharpHausdorffEntropyConvex n A)
    {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∃ S : Finset (Set (EuclideanSpace ℝ (Fin n))),
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → Convex ℝ K → K ⊆ closedBall 0 R →
        ∃ C ∈ S, hausdorffEDist K C < ENNReal.ofReal ε) ∧
      Real.log S.card ≤ A * Real.sqrt (R / ε) ^ (n - 1) := by
  classical
  have hR : 0 < R := hε.trans_le hεR
  obtain ⟨S, hS, hcard⟩ := hB (ε / R) (div_pos hε hR) ((div_le_one hR).2 hεR)
  refine ⟨S.image fun C => R • C, fun K hK hKc hKR => ?_, ?_⟩
  · have hR0 : R ≠ 0 := hR.ne'
    have hK' : R⁻¹ • K ⊆ closedBall 0 1 := by
      refine (Set.smul_set_mono hKR).trans_eq ?_
      rw [smul_closedBall' (inv_ne_zero hR0), smul_zero, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_cancel₀ hR0]
    obtain ⟨C, hC, hKC⟩ := hS _ (hK.smul _) (hKc.smul _) hK'
    refine ⟨R • C, Finset.mem_image_of_mem _ hC, ?_⟩
    have hKe : K = R • (R⁻¹ • K) := (smul_inv_smul₀ hR0 K).symm
    rw [hKe]
    refine (hausdorffEDist_smul_le hR0 _ _).trans_lt ?_
    rw [ENNReal.smul_def, smul_eq_mul]
    have hnn : ((‖R‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal R := by
      rw [ENNReal.ofReal]; congr 1; ext
      rw [coe_nnNorm, Real.norm_of_nonneg hR.le, Real.coe_toNNReal _ hR.le]
    rw [hnn]
    calc ENNReal.ofReal R * hausdorffEDist (R⁻¹ • K) C
        < ENNReal.ofReal R * ENNReal.ofReal (ε / R) :=
          (ENNReal.mul_lt_mul_iff_right (by simpa using hR) ENNReal.ofReal_ne_top).2 hKC
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hR.le, mul_div_cancel₀ _ hR0]
  · refine (log_card_le_log_card_of_card_le Finset.card_image_le).trans (hcard.trans_eq ?_)
    rw [one_div_div]

/-- **A net of convex bodies.** Under `SharpHausdorffEntropyConvex n A`, for `0 < ε ≤ R` there
is a finite family `S` of compact convex subsets of `B(0, R)` such that every compact convex
subset of `B(0, R)` is within Hausdorff distance `< ε` of a member of `S`, and
`log #S ≤ A (2R/ε)^{(n − 1)/2}`. Each member of an `ε/2`-net that is close to some compact
convex set is replaced by such a set. -/
theorem SharpHausdorffEntropyConvex.exists_convex_net {A : ℝ}
    (hB : SharpHausdorffEntropyConvex n A) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∃ S : Finset (Set (EuclideanSpace ℝ (Fin n))),
      (∀ C ∈ S, IsCompact C ∧ Convex ℝ C ∧ C ⊆ closedBall 0 R) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → Convex ℝ K → K ⊆ closedBall 0 R →
        ∃ C ∈ S, hausdorffEDist K C < ENNReal.ofReal ε) ∧
      Real.log S.card ≤ A * Real.sqrt (2 * R / ε) ^ (n - 1) := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hcov, hcard⟩ := hB.exists_net hε2 ((half_le_self hε.le).trans hεR)
  set P : Set (EuclideanSpace ℝ (Fin n)) → Prop :=
    fun K => IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R
  set N' := N.filter fun C => ∃ K, P K ∧ hausdorffEDist K C < ENNReal.ofReal (ε / 2)
  let φ : N' → Set (EuclideanSpace ℝ (Fin n)) := fun C => (Finset.mem_filter.1 C.2).2.choose
  have hφ : ∀ C : N', P (φ C) ∧ hausdorffEDist (φ C) C < ENNReal.ofReal (ε / 2) := fun C =>
    (Finset.mem_filter.1 C.2).2.choose_spec
  refine ⟨N'.attach.image φ, ?_, fun K hK hKc hKR => ?_, ?_⟩
  · intro C hC
    obtain ⟨C', -, rfl⟩ := Finset.mem_image.1 hC
    exact (hφ C').1
  · obtain ⟨C, hCN, hKC⟩ := hcov K hK hKc hKR
    have hCN' : C ∈ N' := Finset.mem_filter.2 ⟨hCN, K, ⟨hK, hKc, hKR⟩, hKC⟩
    refine ⟨φ ⟨C, hCN'⟩, Finset.mem_image.2 ⟨_, Finset.mem_attach _ _, rfl⟩, ?_⟩
    calc hausdorffEDist K (φ ⟨C, hCN'⟩)
        ≤ hausdorffEDist K C + hausdorffEDist C (φ ⟨C, hCN'⟩) := hausdorffEDist_triangle
      _ = hausdorffEDist K C + hausdorffEDist (φ ⟨C, hCN'⟩) C := by
          rw [hausdorffEDist_comm (s := C)]
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hKC (hφ ⟨C, hCN'⟩).2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
  · have hc1 : (N'.attach.image φ).card ≤ N.card :=
      Finset.card_image_le.trans ((Finset.card_attach).le.trans (Finset.card_filter_le _ _))
    refine (log_card_le_log_card_of_card_le hc1).trans (hcard.trans_eq ?_)
    rw [div_div_eq_mul_div, mul_comm R]

/-- **The hypothesis is consistent with the lower bound of Lemma 2.7.12** (p. 243). If
`SharpHausdorffEntropyConvex n A` holds with `n ≥ 1`, then
`A ≥ log 2 · (1/(4n√n))^{(n − 1)/2}`; in particular `A > 0`. -/
theorem SharpHausdorffEntropyConvex.le_const (hn : 0 < n) {A : ℝ}
    (hB : SharpHausdorffEntropyConvex n A) :
    Real.log 2 * Real.sqrt (1 / (4 * n * Real.sqrt n)) ^ (n - 1) ≤ A := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hnr
  set c : ℝ := 4 * n * Real.sqrt n with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ n * Real.sqrt n := one_le_mul_of_one_le_of_one_le hnr hsn
    rw [hc, mul_assoc]; linarith
  have hc0 : 0 < c := by linarith
  have hε : 0 < 1 / c := by positivity
  obtain ⟨S, hS, hcard⟩ := hB (1 / c) hε ((div_le_one hc0).2 hc1)
  have hlow := le_log_card_of_hausdorffNet_convex hn one_pos hε (le_of_eq (by rw [hc])) S hS
  rw [← hc, mul_one_div_cancel hc0.ne', div_one, Real.sqrt_one, one_pow, mul_one] at hlow
  rw [one_div_one_div] at hcard
  have hkey : Real.log 2 ≤ A * Real.sqrt c ^ (n - 1) := hlow.trans hcard
  have hpos : 0 < Real.sqrt c ^ (n - 1) := by positivity
  have hprod : Real.sqrt (1 / c) ^ (n - 1) * Real.sqrt c ^ (n - 1) = 1 := by
    rw [← mul_pow, ← Real.sqrt_mul hε.le, one_div_mul_cancel hc0.ne', Real.sqrt_one, one_pow]
  have : Real.log 2 * Real.sqrt (1 / c) ^ (n - 1) * Real.sqrt c ^ (n - 1) ≤
      A * Real.sqrt c ^ (n - 1) := by
    rw [mul_assoc, hprod, mul_one]; exact hkey
  exact le_of_mul_le_mul_right this hpos

/-- Under `SharpHausdorffEntropyConvex n A` with `n ≥ 1`, the constant is positive. -/
theorem SharpHausdorffEntropyConvex.pos (hn : 0 < n) {A : ℝ}
    (hB : SharpHausdorffEntropyConvex n A) : 0 < A :=
  lt_of_lt_of_le (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
    (hB.le_const hn)

end Sharp

section Corollary

variable {d : ℕ}

/-- **Corollary 2.7.13 without the logarithm** (van der Vaart and Wellner (2023), p. 243),
conditional on Bronštein's sharp bound `SharpHausdorffEntropyConvex d A`. It holds for every
`d ≥ 1` (vacuous for `d = 1`, where the hypothesis fails; meaningful for `d ≥ 2`, as in the
book). Let `0 < ε ≤ R`, `0 < p < ∞`, and let `Q` be a finite measure on `ℝ^d` with
`Q(s) ≤ κ λ(s)` for measurable `s`. Let `𝒞` be the class of indicators of the compact convex
subsets of the Euclidean ball of radius `R`. Then for every `η > (κ K₀ ε)^{1/p}`, with
`K₀ = 2d · 5^d (6√d R)^{d − 1} λ(B(0, 1))`, the bracketing number `N_[](η, 𝒞, L_p(Q))` is finite
and `log N_[](η, 𝒞, L_p(Q)) ≤ A (2R/ε)^{(d − 1)/2}`. Taking `ε ≍ η^p` gives the book's
`log N_[](η, 𝒞, L_p(Q)) ≲ η^{−(d − 1)p/2}`.

Deviations from the book: Lemma 2.7.12 (upper bound) enters as the hypothesis
`SharpHausdorffEntropyConvex d A` (Bronštein (1976); true for some `A` when `d ≥ 2`, false for
`d = 1`); the book's area bound is proved (`volume_thickening_diff_innerParallel_le`); `Q` need
only satisfy `Q ≤ κλ`; the constants are explicit. The unconditional form with an extra factor
`log(1/ε)` is `lpBracketingNumber_convexBodies_le`. -/
theorem lpBracketingNumber_convexBodies_le_of_sharp (hd : 0 < d) {A : ℝ}
    (hB : SharpHausdorffEntropyConvex d A) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure Q] {κ : ℝ≥0∞}
    (hQ : ∀ s, MeasurableSet s → Q s ≤ κ * volume s) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {η : ℝ≥0∞}
    (hη : (κ * (ENNReal.ofReal (2 * d * 5 ^ d * (6 * Real.sqrt d * R) ^ (d - 1) * ε) *
      volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ (1 / p.toReal) < η) :
    lpBracketingNumber Q p η ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ''
        {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R}) ≠ ⊤ ∧
      Real.log (lpBracketingNumber Q p η
        ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ''
          {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R})).toNat ≤
        A * Real.sqrt (2 * R / ε) ^ (d - 1) := by
  obtain ⟨S, hSC, hSnet, hSlog⟩ := hB.exists_convex_net hε hεR
  have hA : 0 ≤ A := (hB.pos hd).le
  have hb := lpBracketingNumber_convexSets_le
    (𝒞 := {K : Set (EuclideanSpace ℝ (Fin d)) | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R})
    (Q := Q) (fun D hD => ⟨hD.2.1, hD.1.isComplete⟩) S hε
    (fun D hD => by
      obtain ⟨C, hC, hDC⟩ := hSnet D hD.1 hD.2.1 hD.2.2
      exact ⟨C, hC, by rw [hausdorffEDist_comm]; exact hDC⟩) hp0 hptop (η := η) (fun C hC => ?_)
  · refine ⟨ne_top_of_le_ne_top (by simp) hb, ?_⟩
    have hnat := ENat.toNat_le_toNat hb (by simp)
    rw [ENat.toNat_natCast] at hnat
    rcases Nat.eq_zero_or_pos (lpBracketingNumber Q p η
        ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ''
          {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R})).toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · exact le_trans (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)) hSlog
  · obtain ⟨hCc, hCv, hCR⟩ := hSC C hC
    have hmeas : MeasurableSet (thickening ε C \ innerParallel ε C) :=
      isOpen_thickening.measurableSet.diff
        (measurableSet_lt measurable_const continuous_infEDist.measurable)
    have hvol := volume_thickening_diff_innerParallel_le hd hε hεR hCc hCv hCR
    refine lt_of_le_of_lt (ENNReal.rpow_le_rpow ((hQ _ hmeas).trans ?_) (by positivity)) hη
    exact mul_le_mul_right hvol κ

end Corollary

section Examples

/-- Non-vacuity of `lpBracketingNumber_convexBodies_le_of_sharp`: for Lebesgue measure on the
unit disc (`κ = 1`, `p = 1`, `ε = 1/10000`), every hypothesis other than Bronštein's bound
holds, and the conclusion is the finite bound `log N_[](1/2) ≤ A · √20000`.
The hypothesis holds with `A = bronsteinConst 1` by
`sharpHausdorffEntropyConvex_bronsteinConst`. -/
example {A : ℝ} (hB : SharpHausdorffEntropyConvex 2 A) :
    Real.log (lpBracketingNumber ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (closedBall 0 1)) 1 (ENNReal.ofReal (1 / 2))
      ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ''
        {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 1})).toNat ≤
      A * Real.sqrt (2 * 1 / (1 / 10000)) ^ (2 - 1) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (closedBall 0 1)) := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine (lpBracketingNumber_convexBodies_le_of_sharp (d := 2) two_pos hB (R := 1)
    (ε := 1 / 10000) (by norm_num) (by norm_num) (κ := 1)
    (fun s _ => by rw [one_mul]; exact Measure.restrict_le_self s) one_ne_zero
    ENNReal.one_ne_top ?_).2
  rw [EuclideanSpace.volume_closedBall_fin_two, one_mul, ENNReal.toReal_one, div_one,
    ENNReal.rpow_one, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
  have h2 : Real.sqrt (2 : ℕ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  push_cast at h2 ⊢
  nlinarith [Real.pi_le_four, Real.sqrt_nonneg 2]

/-- In the plane, the sharp hypothesis forces `A ≥ log 2 · (8√2)^{−1/2}`
(`SharpHausdorffEntropyConvex.le_const`). -/
example {A : ℝ} (hB : SharpHausdorffEntropyConvex 2 A) :
    Real.log 2 * Real.sqrt (1 / (4 * (2 : ℕ) * Real.sqrt (2 : ℕ))) ^ (2 - 1) ≤ A :=
  hB.le_const two_pos

/-- The hypothesis is satisfiable: in `ℝ^0`, a single point, the two sets `∅` and `univ` form
an exact net, so `SharpHausdorffEntropyConvex 0 (log 2)` holds. -/
example : SharpHausdorffEntropyConvex 0 (Real.log 2) := by
  classical
  intro ε hε _
  refine ⟨{∅, univ}, fun K _ _ _ => ?_, ?_⟩
  · have hK : K = ∅ ∨ K = univ := by
      rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · exact Or.inl h
      · exact Or.inr (eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
    refine ⟨K, by rcases hK with h | h <;> simp [h], ?_⟩
    rw [hausdorffEDist_self]
    exact ENNReal.ofReal_pos.2 hε
  · rw [Nat.zero_sub, pow_zero, mul_one]
    refine Real.log_le_log (by exact_mod_cast Finset.card_pos.2 ⟨∅, by simp⟩) ?_
    exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)

end Examples

end EmpiricalProcess
