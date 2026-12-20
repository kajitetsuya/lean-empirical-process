/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import EmpiricalProcess.Entropy.Packing

/-!
# Entropy of Sobolev-type classes (§2.7.2)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.7.2:
Theorem 2.7.4 (Besov spaces, p. 232) and Lemma 2.7.8 (Besov bodies, p. 236), in the Hilbert
case `p = q = r = 2`, proved through Fourier coefficients rather than wavelets.

## Main results

* `card_le_of_separated_ellipsoid`: a volume bound for separated points of an ellipsoid in
  `ℝ^ι`: at most `∏ᵢ √2 (2sᵢ + ε)/ε` points with pairwise distances `> ε`.
* `card_le_of_separated_coeffEllipsoid`: separated sets in a coefficient ellipsoid
  `∑ᵢ aᵢ² cᵢ(x)² ≤ 1`, for any extended distance dominated by the `ℓ₂` distance of the
  coefficients.
* `card_le_of_separated_coeffEllipsoid_rpow`: **the ellipsoid form of Lemma 2.7.8** (`p = r = 2`,
  with the `ℓ₂` sum over resolution levels in place of the supremum): if `aᵢ ≥ b (σ(i) + 1)^α`
  for an injection `σ` into `ℕ`, then `log D(ε) ≤ (α + log(2√2)) ((4/(bε))^{1/α} + 1)`, the
  order of Lemma 2.7.8 with no logarithmic factor (its sharpness, cited by the book, is not
  formalized). The exponent `α` here plays the role of the book's `α/d`: at level `j` the
  indices satisfy `σ ≍ 2^{jd}`, so `2^{jα_book} ≍ (σ + 1)^{α_book/d}`, and `(1/ε)^{1/α}` is the
  book's `(1/ε)^{d/α_book}`.
* `card_le_of_separated_periodicSobolevBall`, `lpPackingNumber_periodicSobolevBall_le`:
  **Theorem 2.7.4 for periodic Sobolev balls on `[0, 1]`** (`d = 1`, `p = q = 2`, in `L₂`,
  integer order `α = m ≥ 1`): `log D(ε, periodicSobolevBall m M, L₂[0, 1]) ≲ (M/ε)^{1/m}` with
  explicit constants.
* `periodicSobolevBall_infinite`, `const_mem_periodicSobolevBall`,
  `cos_mem_periodicSobolevBall`: non-vacuity.

## Deviations from the book

* The book's Theorem 2.7.4 covers all `1 ≤ p, q, τ ≤ ∞` and every `d` and bounded Lipschitz
  domain, through wavelet bases, the extension of Besov functions to `ℝ^d` and Lemma 2.7.8 for
  general `p`, `r`. Here: the Hilbert case only, `d = 1`, integer smoothness, and periodic
  functions on `[0, 1]` with classical derivatives (`periodicSobolevBall`: `D_j(0) = D_j(1)` for
  `j < m`, `D_{m−1}` differentiable at every point of `[0, 1]` with derivative `D_m ∈ L₂`).
* `periodicSobolevBall m M` bounds only `‖f‖₂` and `‖D_m f‖₂` (the book's norm bounds every
  `‖D_j f‖₂`, `j ≤ m`), so it contains the book's ball of such functions; conversely, by
  Parseval (`|D̂_j(n)| ≤ max(|f̂(n)|, |D̂_m(n)|)`) it is contained in the book's ball of radius
  `√2 M` (not formalized), so the order is the same.
* Lemma 2.7.8 is proved for ellipsoids `∑ᵢ aᵢ² θᵢ² ≤ 1`; the Besov body `B_2^α` of the book
  (supremum over levels `j` of `2^{jα} ‖θ_j‖₂`, with `K_j ≲ 2^{jd}` coefficients at level `j`)
  is the `q = ∞` case, which is not an ellipsoid; it is contained in a multiple of the
  ellipsoid with any smaller exponent, so the result here gives the entropy of `B_2^α` with
  exponent `d/α'` for every `α' < α` (not the book's `d/α`).
* The constants are explicit; covering numbers are bounded by packing numbers (p. 147).

## Not formalized

* Non-periodic Sobolev balls `W^{m,2}[0, 1]` with classical derivatives are treated in
  `Bracketing/SobolevEntropyNonperiodic.lean`, by subtracting the Bernoulli polynomials
  `B_{j+1}/(j + 1)!` that match the jumps `D_j(1) − D_j(0)`; there the jumps are bounded through
  the bounds on all `‖D_j f‖₂`. Bounding them through `‖f‖₂` and `‖D_m f‖₂` alone
  (interpolation), and the non-periodic ball with a weak top derivative (`D_{m−1}` absolutely
  continuous), are in `Bracketing/SobolevInterpolation.lean`.
* The periodic `W^{m,2}` balls with weak derivatives: they would follow from the classical
  balls by `L₂`-density, which is not formalized.
* Besov spaces, `p ≠ 2` or `τ ≠ 2`, `d > 1`, fractional smoothness, and bracketing numbers or
  uniform covering numbers of Sobolev classes (Corollaries 2.7.5 and following).
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-- `((u + v)/(s + r))² ≤ (u/s)² + (v/r)²` for `s, r > 0`: the left side is the square of a
convex combination of `u/s` and `v/r`. -/
theorem sq_add_div_add_le {u v s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ((u + v) / (s + r)) ^ 2 ≤ (u / s) ^ 2 + (v / r) ^ 2 := by
  have hsr : 0 < s + r := add_pos hs hr
  have key : (u + v) / (s + r) = s / (s + r) * (u / s) + r / (s + r) * (v / r) := by
    field_simp
  rw [key]
  set p := u / s
  set q := v / r
  set l := s / (s + r) with hl
  have hl0 : 0 ≤ l := by positivity
  have hm : r / (s + r) = 1 - l := by rw [hl]; field_simp; ring
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hsr]; linarith
  rw [hm]
  nlinarith [mul_nonneg hl0 (sub_nonneg.2 hl1), sq_nonneg (p - q), sq_nonneg p, sq_nonneg q,
    mul_nonneg (mul_nonneg hl0 (sub_nonneg.2 hl1)) (sq_nonneg (p - q))]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal linear map `θ ↦ (σᵢ θᵢ)ᵢ` on `EuclideanSpace ℝ ι`. -/
noncomputable def diagEuclidean (σ : ι → ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap ∘ₗ Matrix.toLin' (Matrix.diagonal σ) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

theorem diagEuclidean_apply (σ : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    diagEuclidean σ x i = σ i * x i := by
  simp [diagEuclidean, Matrix.mulVec_diagonal]

theorem det_diagEuclidean (σ : ι → ℝ) : LinearMap.det (diagEuclidean σ) = ∏ i, σ i := by
  have := LinearMap.det_conj (Matrix.toLin' (Matrix.diagonal σ))
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  rw [LinearEquiv.symm_symm] at this
  rw [diagEuclidean, this]
  change LinearMap.det (Matrix.mulVecLin (Matrix.diagonal σ)) = _
  rw [Matrix.det_mulVecLin, Matrix.det_diagonal]

/-- **Volume bound for separated points of an ellipsoid.** Let `s : ι → ℝ` be positive
semi-axes and `t` a finite set of points of the ellipsoid `∑ᵢ (θᵢ/sᵢ)² ≤ 1` in `ℝ^ι` (Euclidean
distance) with pairwise distances `> ε > 0`. Then `#t ≤ ∏ᵢ √2 (2sᵢ + ε)/ε`.

Proof: the balls of radius `ε/2` around the points of `t` are disjoint and contained in the
ellipsoid with semi-axes `√2 (sᵢ + ε/2)` (`sq_add_div_add_le`); compare Lebesgue volumes. -/
theorem card_le_of_separated_ellipsoid {s : ι → ℝ} (hs : ∀ i, 0 < s i) {ε : ℝ} (hε : 0 < ε)
    {t : Finset (EuclideanSpace ℝ ι)} (ht : ∀ y ∈ t, ∑ i, (y i / s i) ^ 2 ≤ 1)
    (hsep : (t : Set (EuclideanSpace ℝ ι)).Pairwise fun y z => ε < dist y z) :
    (t.card : ℝ) ≤ ∏ i, (√2 * (2 * s i + ε) / ε) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hsub : Subsingleton (EuclideanSpace ℝ ι) := inferInstance
    have : t.card ≤ 1 := Finset.card_le_one.2 fun a _ b _ => Subsingleton.elim a b
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact_mod_cast this
  set μ : Measure (EuclideanSpace ℝ ι) := volume
  set K := Fintype.card ι
  have hK : Module.finrank ℝ (EuclideanSpace ℝ ι) = K := finrank_euclideanSpace
  set r : ℝ := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  set σ : ι → ℝ := fun i => s i + r with hσ
  have hσ0 : ∀ i, 0 < σ i := fun i => add_pos (hs i) hr0
  set T := diagEuclidean σ
  -- the small balls lie in `T '' closedBall 0 √2`
  have hsub : ∀ y ∈ t, ball y r ⊆ T '' closedBall 0 (√2) := by
    intro y hy w hw
    refine ⟨WithLp.toLp 2 (fun i => w i / σ i), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have hwy : ∑ i, (w i - y i) ^ 2 < r ^ 2 := by
        have h := mem_ball.1 hw
        rw [EuclideanSpace.dist_eq] at h
        have h2 := (Real.sqrt_lt' hr0).1 h
        simpa [Real.dist_eq, sq_abs] using h2
      calc ∑ i, ‖(WithLp.toLp 2 (fun i => w i / σ i) : EuclideanSpace ℝ ι) i‖ ^ 2
          = ∑ i, ((y i + (w i - y i)) / (s i + r)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [σ, Real.norm_eq_abs, add_sub_cancel]
            rw [sq_abs]
        _ ≤ ∑ i, ((y i / s i) ^ 2 + ((w i - y i) / r) ^ 2) :=
            Finset.sum_le_sum fun i _ => sq_add_div_add_le (hs i) hr0
        _ = ∑ i, (y i / s i) ^ 2 + (∑ i, (w i - y i) ^ 2) / r ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_pow]
        _ ≤ 1 + 1 := by
            gcongr
            · exact ht y hy
            · rw [div_le_one (by positivity)]; exact hwy.le
        _ = 2 := by norm_num
    · ext i
      rw [diagEuclidean_apply]
      field_simp [(hσ0 i).ne']
  have hdisj : (t : Set (EuclideanSpace ℝ ι)).PairwiseDisjoint fun y => ball y r := by
    intro y hy z hz hyz
    refine Set.disjoint_left.2 fun w hwy hwz => ?_
    have h1 := hsep hy hz hyz
    have : dist y z < ε := by
      calc dist y z ≤ dist y w + dist w z := dist_triangle _ _ _
        _ < r + r := add_lt_add (by rw [dist_comm]; exact hwy) hwz
        _ = ε := by rw [hr]; ring
    exact absurd h1 (not_lt.2 this.le)
  have hmeas := measure_biUnion_finset (μ := μ) hdisj fun y _ => isOpen_ball.measurableSet
  have hle : ∑ y ∈ t, μ (ball y r) ≤ μ (T '' closedBall 0 (√2)) :=
    hmeas ▸ measure_mono (iUnion₂_subset hsub)
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_closedBall _ _ (Real.sqrt_nonneg 2)] at hle
  simp only [μ, Measure.addHaar_ball_of_pos _ _ hr0, Finset.sum_const, nsmul_eq_mul, hK] at hle
  set B := (volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1)
  have hB0 : B ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hBt : B ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc, ← mul_assoc] at hle
  have hle' := (ENNReal.mul_le_mul_iff_left hB0 hBt).1 hle
  rw [det_diagEuclidean, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle'
  have hprod : 0 < ∏ i, σ i := Finset.prod_pos fun i _ => hσ0 i
  rw [abs_of_pos hprod] at hle'
  have hpos : 0 < r ^ K := by positivity
  calc (t.card : ℝ) = t.card * r ^ K / r ^ K := by field_simp
    _ ≤ (∏ i, σ i) * √2 ^ K / r ^ K := by gcongr
    _ = ∏ i, (√2 * σ i / r) := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_const, Finset.card_univ]
        ring
    _ = ∏ i, (√2 * (2 * s i + ε) / ε) := Finset.prod_congr rfl fun i _ => by
        simp only [σ, hr]; field_simp

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- **Separated sets in a coefficient ellipsoid.** Let `T` be a set with a coefficient map
`c : T → ℝ^ι` and an extended distance `D` with `D(x, y) ≤ (∑ᵢ (cᵢ(x) − cᵢ(y))²)^{1/2}`, and
assume `∑ᵢ aᵢ² cᵢ(x)² ≤ 1` on `T`. If `s` is a finite set of indices with `aᵢ > 0` on `s` and
`aᵢ ≥ A > 0` off `s`, then every subset of `T` whose pairwise `D`-distances exceed
`ε > 2/A` has at most `∏_{i ∈ s} √2 (2/aᵢ + ε')/ε'` points, `ε' = ε − 2/A`.

Proof: the coefficient tails off `s` have `ℓ²`-norm at most `1/A`, so the projections to the
coordinates in `s` are `ε'`-separated points of the ellipsoid with semi-axes `1/aᵢ`
(`card_le_of_separated_ellipsoid`). -/
theorem card_le_of_separated_coeffEllipsoid {Y ι : Type*} {T : Set Y} (c : Y → ι → ℝ)
    (D : Y → Y → ℝ≥0∞) (a : ι → ℝ) (hsq : ∀ x ∈ T, Summable fun i => c x i ^ 2)
    (hsa : ∀ x ∈ T, Summable fun i => (a i * c x i) ^ 2)
    (hle : ∀ x ∈ T, ∑' i, (a i * c x i) ^ 2 ≤ 1)
    (hD : ∀ x ∈ T, ∀ y ∈ T, D x y ≤ ENNReal.ofReal √(∑' i, (c x i - c y i) ^ 2))
    (s : Finset ι) (hpos : ∀ i ∈ s, 0 < a i) {A : ℝ} (hA : 0 < A) (hAs : ∀ i ∉ s, A ≤ a i)
    {ε : ℝ} (hε : 2 / A < ε) {t : Finset Y} (htT : (t : Set Y) ⊆ T)
    (hsep : (t : Set Y).Pairwise fun x y => ENNReal.ofReal ε < D x y) :
    (t.card : ℝ) ≤ ∏ i ∈ s, (√2 * (2 / a i + (ε - 2 / A)) / (ε - 2 / A)) := by
  classical
  set ε' := ε - 2 / A with hε'
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  set π : Y → EuclideanSpace ℝ s := fun x => WithLp.toLp 2 (fun i : s => c x i) with hπ
  -- separation of the projections
  have hdist : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ε' < dist (π x) (π y) := by
    intro x hx y hy hxy
    have hxT := htT hx
    have hyT := htT hy
    set g : ι → ℝ := fun i => (c x i - c y i) ^ 2 with hg
    have hg0 : ∀ i, 0 ≤ g i := fun i => sq_nonneg _
    have hgle : ∀ i, g i ≤ 2 * c x i ^ 2 + 2 * c y i ^ 2 := fun i => by
      simp only [hg]; nlinarith [sq_nonneg (c x i + c y i)]
    have hgs : Summable g :=
      Summable.of_nonneg_of_le hg0 hgle (((hsq x hxT).mul_left 2).add ((hsq y hyT).mul_left 2))
    have h1 : ε < √(∑' i, g i) := by
      have := (hsep hx hy hxy).trans_le (hD x hxT y hyT)
      exact (ENNReal.ofReal_lt_ofReal_iff' .. |>.1 this).1
    have hsplit := hgs.sum_add_tsum_compl (s := s)
    set tail := ∑' i : ↑((s : Set ι)ᶜ), g i with htail
    have htail0 : 0 ≤ tail := tsum_nonneg fun i => hg0 _
    have htailA : tail ≤ (2 / A) ^ 2 := by
      set h : ι → ℝ := fun i => 2 / A ^ 2 * ((a i * c x i) ^ 2 + (a i * c y i) ^ 2) with hh
      have hhs : Summable h := ((hsa x hxT).add (hsa y hyT)).mul_left _
      have hpt : ∀ i : ↑((s : Set ι)ᶜ), g i ≤ h i := by
        rintro ⟨i, hi⟩
        have hai := hAs i hi
        have hx2 : A ^ 2 * c x i ^ 2 ≤ (a i * c x i) ^ 2 := by
          rw [mul_pow]; gcongr
        have hy2 : A ^ 2 * c y i ^ 2 ≤ (a i * c y i) ^ 2 := by
          rw [mul_pow]; gcongr
        refine (hgle i).trans ?_
        simp only [hh]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      calc tail ≤ ∑' i : ↑((s : Set ι)ᶜ), h i :=
            Summable.tsum_le_tsum hpt (hgs.subtype _) (hhs.subtype _)
        _ ≤ ∑' i, h i := Summable.tsum_subtype_le h _
            (fun i => by simp only [hh]; positivity) hhs
        _ = 2 / A ^ 2 * (∑' i, (a i * c x i) ^ 2 + ∑' i, (a i * c y i) ^ 2) := by
            rw [hh, tsum_mul_left, (hsa x hxT).tsum_add (hsa y hyT)]
        _ ≤ 2 / A ^ 2 * (1 + 1) := by
            gcongr
            · exact hle x hxT
            · exact hle y hyT
        _ = (2 / A) ^ 2 := by ring
    have hhead : dist (π x) (π y) = √(∑ i ∈ s, g i) := by
      rw [EuclideanSpace.dist_eq]
      congr 1
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hπ, hg, Real.dist_eq, sq_abs]
    have hhead0 : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg fun i _ => hg0 i
    have h2 : √(∑' i, g i) ≤ dist (π x) (π y) + 2 / A := by
      rw [← hsplit, hhead]
      refine (sqrt_add_le_sqrt_add_sqrt hhead0 htail0).trans ?_
      gcongr
      rw [Real.sqrt_le_left (by positivity)]
      exact htailA
    rw [hε']; linarith
  have hinj : Set.InjOn π t := by
    intro x hx y hy hxy
    by_contra hne
    have := hdist x hx y hy hne
    rw [hxy, dist_self] at this
    linarith
  have hsep' : ((t.image π : Finset _) : Set (EuclideanSpace ℝ s)).Pairwise
      fun u v => ε' < dist u v := by
    intro u hu v hv huv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact hdist x hx y hy fun h => huv (h ▸ rfl)
  have hell : ∀ u ∈ t.image π, ∑ i : s, (u i / (1 / a i)) ^ 2 ≤ 1 := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    calc ∑ i : s, ((π x) i / (1 / a i)) ^ 2 = ∑ i ∈ s, (a i * c x i) ^ 2 := by
          rw [← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hπ, PiLp.toLp_apply, one_div, div_inv_eq_mul]
          ring
      _ ≤ ∑' i, (a i * c x i) ^ 2 :=
          (hsa x (htT hx)).sum_le_tsum s fun i _ => sq_nonneg _
      _ ≤ 1 := hle x (htT hx)
  have hmain := card_le_of_separated_ellipsoid (s := fun i : s => 1 / a i)
    (fun i => one_div_pos.2 (hpos i i.2)) hε'0 hell hsep'
  rw [Finset.card_image_of_injOn hinj] at hmain
  refine hmain.trans (le_of_eq ?_)
  rw [← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_one_div]

/-- `∏_{k < K} (1 + u/(k + 1)^α) ≤ (2 e^α)^K` whenever `0 ≤ u ≤ K^α`, `α ≥ 0`: the
product behind the order `(1/ε)^{1/α}` with no logarithmic factor, through
`K^K/K! ≤ e^K`. -/
theorem prod_one_add_div_rpow_le {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) {K : ℕ}
    (huK : u ≤ (K : ℝ) ^ α) :
    ∏ k ∈ Finset.range K, (1 + u / ((k : ℝ) + 1) ^ α) ≤ (2 * Real.exp α) ^ K := by
  have hfac : ∏ k ∈ Finset.range K, ((K : ℝ) / ((k : ℝ) + 1)) = (K : ℝ) ^ K / K.factorial := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    exact_mod_cast Finset.prod_range_add_one_eq_factorial K
  have hstep : ∀ k ∈ Finset.range K,
      1 + u / ((k : ℝ) + 1) ^ α ≤ 2 * ((K : ℝ) / ((k : ℝ) + 1)) ^ α := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ K := by
      have := Finset.mem_range.1 hk; exact_mod_cast this
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow : 0 < ((k : ℝ) + 1) ^ α := Real.rpow_pos_of_pos hk0 _
    have h1 : 1 ≤ ((K : ℝ) / ((k : ℝ) + 1)) ^ α :=
      Real.one_le_rpow (by rw [le_div_iff₀ hk0]; linarith) hα
    have h2 : u / ((k : ℝ) + 1) ^ α ≤ ((K : ℝ) / ((k : ℝ) + 1)) ^ α := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hk0.le]
      exact div_le_div_of_nonneg_right huK hpow.le
    linarith
  calc ∏ k ∈ Finset.range K, (1 + u / ((k : ℝ) + 1) ^ α)
      ≤ ∏ k ∈ Finset.range K, (2 * ((K : ℝ) / ((k : ℝ) + 1)) ^ α) :=
        Finset.prod_le_prod₀ (fun k _ => by positivity) hstep
    _ = 2 ^ K * (∏ k ∈ Finset.range K, ((K : ℝ) / ((k : ℝ) + 1))) ^ α := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          Real.finsetProd_rpow _ _ (fun k _ => by positivity)]
    _ ≤ 2 ^ K * (Real.exp K) ^ α := by
        rw [hfac]
        gcongr
        exact Real.pow_div_factorial_le_exp (K : ℝ) (Nat.cast_nonneg K) K
    _ = (2 * Real.exp α) ^ K := by
        rw [mul_pow, ← Real.exp_mul, ← Real.exp_natCast_mul, mul_comm]

/-- **Entropy of a coefficient ellipsoid with polynomial weights** (the ellipsoid form of
Lemma 2.7.8, van der Vaart and Wellner 2023, p. 236, for `p = r = 2`). In the setting of
`card_le_of_separated_coeffEllipsoid`, assume `aᵢ ≥ b (σ(i) + 1)^α` for an injective
`σ : ι → ℕ` and constants `b, α > 0`. Then for every `ε > 0`, every subset of `T` whose
pairwise `D`-distances exceed `ε` has at most `(2√2 e^α)^K` points, `K = ⌈(4/(bε))^{1/α}⌉`.
Thus `log D(ε, T) ≤ (α + log(2√2)) ((4/(bε))^{1/α} + 1)`, the order `(1/ε)^{1/α}` of
Lemma 2.7.8 with no logarithmic factor (its sharpness, cited by the book, is not formalized).
The exponent `α` plays the role of the book's `α/d` (level-`j` indices satisfy `σ ≍ 2^{jd}`, so
`2^{jα_book} ≍ (σ + 1)^{α_book/d}`); `(1/ε)^{1/α}` is the book's `(1/ε)^{d/α_book}`.

Proof: `card_le_of_separated_coeffEllipsoid` with `A = 4/ε` and `s = σ⁻¹{0, …, K − 1}`;
each factor is `√2 (1 + A/aᵢ) ≤ √2 (1 + u/(σ(i) + 1)^α)` with `u = 4/(bε) ≤ K^α`, and
`prod_one_add_div_rpow_le`. -/
theorem card_le_of_separated_coeffEllipsoid_rpow {Y ι : Type*} {T : Set Y} (c : Y → ι → ℝ)
    (D : Y → Y → ℝ≥0∞) (a : ι → ℝ) (hsq : ∀ x ∈ T, Summable fun i => c x i ^ 2)
    (hsa : ∀ x ∈ T, Summable fun i => (a i * c x i) ^ 2)
    (hle : ∀ x ∈ T, ∑' i, (a i * c x i) ^ 2 ≤ 1)
    (hD : ∀ x ∈ T, ∀ y ∈ T, D x y ≤ ENNReal.ofReal √(∑' i, (c x i - c y i) ^ 2))
    {σ : ι → ℕ} (hσ : Function.Injective σ) {b α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (ha : ∀ i, b * ((σ i : ℝ) + 1) ^ α ≤ a i) {ε : ℝ} (hε : 0 < ε) {t : Finset Y}
    (htT : (t : Set Y) ⊆ T) (hsep : (t : Set Y).Pairwise fun x y => ENNReal.ofReal ε < D x y) :
    (t.card : ℝ) ≤ (2 * √2 * Real.exp α) ^ ⌈(4 / (b * ε)) ^ (1 / α)⌉₊ := by
  classical
  set u : ℝ := 4 / (b * ε) with hudef
  have hu0 : 0 ≤ u := by positivity
  set K : ℕ := ⌈u ^ (1 / α)⌉₊ with hK
  have huK : u ≤ (K : ℝ) ^ α := by
    calc u = (u ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul hu0, one_div_mul_cancel hα.ne', Real.rpow_one]
      _ ≤ (K : ℝ) ^ α := by
          gcongr
          exact Nat.le_ceil _
  set A : ℝ := 4 / ε with hA
  have hA0 : 0 < A := by positivity
  have hapos : ∀ i, 0 < a i := fun i =>
    lt_of_lt_of_le (mul_pos hb (Real.rpow_pos_of_pos (by positivity) _)) (ha i)
  set s : Finset ι := (Finset.range K).preimage σ hσ.injOn with hs
  have hmem : ∀ i, i ∈ s ↔ σ i < K := fun i => by simp [hs]
  have hAs : ∀ i ∉ s, A ≤ a i := by
    intro i hi
    rw [hmem, not_lt] at hi
    have hKi : (K : ℝ) ≤ (σ i : ℝ) + 1 := by
      have : (K : ℝ) ≤ σ i := by exact_mod_cast hi
      linarith
    calc A = b * u := by rw [hA, hudef]; field_simp
      _ ≤ b * (K : ℝ) ^ α := by gcongr
      _ ≤ b * ((σ i : ℝ) + 1) ^ α := by gcongr
      _ ≤ a i := ha i
  have h2A : 2 / A = ε / 2 := by rw [hA]; field_simp; ring
  have hmain := card_le_of_separated_coeffEllipsoid c D a hsq hsa hle hD s
    (fun i _ => hapos i) hA0 hAs (by rw [h2A]; linarith) htT hsep
  rw [h2A, show ε - ε / 2 = ε / 2 by ring] at hmain
  refine hmain.trans ?_
  have hfac : ∀ i ∈ s, √2 * (2 / a i + ε / 2) / (ε / 2) ≤
      √2 * (1 + u / ((σ i : ℝ) + 1) ^ α) := by
    intro i _
    have hp : 0 < ((σ i : ℝ) + 1) ^ α := Real.rpow_pos_of_pos (by positivity) _
    have heq : √2 * (2 / a i + ε / 2) / (ε / 2) = √2 * (1 + u * b / a i) := by
      rw [hudef]; field_simp; ring
    rw [heq]
    have hq : u * b / a i ≤ u / ((σ i : ℝ) + 1) ^ α := by
      rw [div_le_div_iff₀ (hapos i) hp]
      nlinarith [ha i, hu0]
    have := Real.sqrt_nonneg 2
    nlinarith
  calc ∏ i ∈ s, (√2 * (2 / a i + ε / 2) / (ε / 2))
      ≤ ∏ i ∈ s, (√2 * (1 + u / ((σ i : ℝ) + 1) ^ α)) :=
        Finset.prod_le_prod₀ (fun i _ => by have := hapos i; positivity) hfac
    _ = ∏ k ∈ s.image σ, (√2 * (1 + u / ((k : ℝ) + 1) ^ α)) := by
        rw [Finset.prod_image fun x _ y _ h => hσ h]
    _ ≤ ∏ k ∈ Finset.range K, (√2 * (1 + u / ((k : ℝ) + 1) ^ α)) := by
        have hsub : s.image σ ⊆ Finset.range K := by
          intro k hk
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
          exact Finset.mem_range.2 ((hmem i).1 hi)
        have h1 : ∀ k : ℕ, (1 : ℝ) ≤ √2 * (1 + u / ((k : ℝ) + 1) ^ α) := by
          intro k
          have h1 : (1 : ℝ) ≤ √2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have h2 : (0 : ℝ) ≤ u / ((k : ℝ) + 1) ^ α := by positivity
          nlinarith
        rw [← Finset.prod_sdiff hsub]
        have hone : (1 : ℝ) ≤ ∏ k ∈ Finset.range K \ s.image σ,
            (√2 * (1 + u / ((k : ℝ) + 1) ^ α)) := by
          calc (1 : ℝ) = ∏ _k ∈ Finset.range K \ s.image σ, (1 : ℝ) := by simp
            _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun k _ => h1 k
        have hnn : (0 : ℝ) ≤ ∏ k ∈ s.image σ, (√2 * (1 + u / ((k : ℝ) + 1) ^ α)) :=
          Finset.prod_nonneg fun k _ => (zero_le_one.trans (h1 k))
        nlinarith
    _ = √2 ^ K * ∏ k ∈ Finset.range K, (1 + u / ((k : ℝ) + 1) ^ α) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ √2 ^ K * (2 * Real.exp α) ^ K := by
        gcongr
        exact prod_one_add_div_rpow_le hα.le hu0 huK
    _ = (2 * √2 * Real.exp α) ^ K := by rw [← mul_pow]; ring_nf

/-! ### Fourier coefficients of real functions on `[0, 1]` -/

/-- The complex Fourier coefficients `û(n) = ∫₀¹ e^{−2πinx} u(x) dx` of a real function `u`
on `[0, 1]`. -/
noncomputable def unitFourierCoeff (u : ℝ → ℝ) (n : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn zero_lt_one (fun x => (u x : ℂ)) n

/-- The real coefficient vector of `z : ℤ → ℂ`: real parts on `inl`, imaginary parts on `inr`. -/
def reImCoeff (z : ℤ → ℂ) : ℤ ⊕ ℤ → ℝ :=
  Sum.elim (fun n => (z n).re) (fun n => (z n).im)

theorem reImCoeff_sub (z z' : ℤ → ℂ) (i : ℤ ⊕ ℤ) :
    reImCoeff z i - reImCoeff z' i = reImCoeff (z - z') i := by
  cases i <;> simp [reImCoeff]

/-- Weighted sums of squares of `reImCoeff z` are the weighted sums of `‖z n‖²`. -/
theorem summable_tsum_reImCoeff (z : ℤ → ℂ) (w : ℤ → ℝ)
    (h : Summable fun n => w n ^ 2 * ‖z n‖ ^ 2) :
    Summable (fun i => (Sum.elim w w i * reImCoeff z i) ^ 2) ∧
      ∑' i, (Sum.elim w w i * reImCoeff z i) ^ 2 = ∑' n, w n ^ 2 * ‖z n‖ ^ 2 := by
  have hn : ∀ n, ‖z n‖ ^ 2 = (z n).re ^ 2 + (z n).im ^ 2 := fun n => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : Summable fun n => (w n * (z n).re) ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
      rw [mul_pow, hn n]
      nlinarith [mul_nonneg (sq_nonneg (w n)) (sq_nonneg (z n).im)]) h
  have h2 : Summable fun n => (w n * (z n).im) ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
      rw [mul_pow, hn n]
      nlinarith [mul_nonneg (sq_nonneg (w n)) (sq_nonneg (z n).re)]) h
  have hl : Summable ((fun i => (Sum.elim w w i * reImCoeff z i) ^ 2) ∘ Sum.inl) := by
    simpa [Function.comp_def, reImCoeff] using h1
  have hr : Summable ((fun i => (Sum.elim w w i * reImCoeff z i) ^ 2) ∘ Sum.inr) := by
    simpa [Function.comp_def, reImCoeff] using h2
  refine ⟨Summable.sum _ hl hr, ?_⟩
  rw [Summable.tsum_sum hl hr]
  simp only [Sum.elim_inl, Sum.elim_inr, reImCoeff]
  rw [← h1.tsum_add h2]
  refine tsum_congr fun n => ?_
  rw [hn n]; ring

/-- `L₂[0, 1]` norm of a square-integrable real function through its integral. -/
theorem eLpNorm_restrict_Icc_eq {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    eLpNorm u 2 (volume.restrict (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal √(∫ x in (0 : ℝ)..1, u x ^ 2) := by
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [Real.sqrt_eq_rpow, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  simp only [ENNReal.toReal_ofNat, one_div, Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- **Parseval's identity on `[0, 1]`** for a square-integrable real function. -/
theorem hasSum_sq_unitFourierCoeff {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    HasSum (fun n => ‖unitFourierCoeff u n‖ ^ 2) (∫ x in (0 : ℝ)..1, u x ^ 2) := by
  have h := AddCircle.hasSum_sq_fourierCoeffOn zero_lt_one (f := fun x => (u x : ℂ))
    ((hu.ofReal (K := ℂ)).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  simpa [unitFourierCoeff, Complex.norm_real, sq_abs] using h

/-- Fourier coefficients on `[0, 1]` are linear in integrable functions. -/
theorem unitFourierCoeff_sub {u v : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1)
    (hv : IntervalIntegrable v volume 0 1) (n : ℤ) :
    unitFourierCoeff (u - v) n = unitFourierCoeff u n - unitFourierCoeff v n := by
  have key : ∀ w : ℝ → ℝ, IntervalIntegrable w volume 0 1 →
      IntervalIntegrable (fun x : ℝ => AddCircle.fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) •
        ((w x : ℝ) : ℂ)) volume 0 1 := by
    intro w hw
    have hw' : IntervalIntegrable (fun x => (w x : ℂ)) volume 0 1 := by
      rw [intervalIntegrable_iff] at hw ⊢; exact hw.ofReal
    simp only [smul_eq_mul]
    exact hw'.continuousOn_mul
      ((map_continuous _).comp (AddCircle.continuous_mk' _)).continuousOn
  simp only [unitFourierCoeff, AddCircle.fourierCoeffOn_eq_integral, Pi.sub_apply, Complex.ofReal_sub,
    smul_sub]
  rw [intervalIntegral.integral_sub (key u hu) (key v hv), smul_sub]

/-- **Fourier coefficients of a derivative**: if `u` has derivative `u'` on `[0, 1]`, `u'` is
integrable and `u(0) = u(1)`, then `û'(n) = 2πin û(n)` for `n ≠ 0` (integration by parts). -/
theorem unitFourierCoeff_deriv {u u' : ℝ → ℝ} (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hi : IntervalIntegrable u' volume 0 1) (hp : u 0 = u 1) {n : ℤ} (hn : n ≠ 0) :
    unitFourierCoeff u' n = 2 * Real.pi * Complex.I * n * unitFourierCoeff u n := by
  have hi' : IntervalIntegrable (fun x => (u' x : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff] at hi ⊢; exact hi.ofReal
  have h := AddCircle.fourierCoeffOn_of_hasDerivAt (a := 0) (b := 1) zero_lt_one
    (f := fun x => (u x : ℂ)) (f' := fun x => (u' x : ℂ)) hn
    (fun x hx => (hd x (by rwa [uIcc_of_le zero_le_one] at hx)).ofReal_comp) hi'
  simp only [unitFourierCoeff]
  rw [h, hp, sub_self, mul_zero, zero_sub]
  push_cast
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

theorem norm_two_pi_I_mul (n : ℤ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * n‖ = 2 * Real.pi * |(n : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_intCast,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num

/-! ### Periodic Sobolev balls on `[0, 1]` -/

/-- The periodic Sobolev ball of integer order `m` and radius `M` on `[0, 1]`: functions
`f : ℝ → ℝ` with derivatives `D₀ = f, D₁, …, D_m` on `[0, 1]` (each `D_j`, `j < m`,
differentiable at every point of `[0, 1]` with derivative `D_{j+1}`), periodic boundary values
`D_j(0) = D_j(1)` for `j < m`, `D_m ∈ L₂[0, 1]`, and `‖f‖_{L₂[0,1]} ≤ M`,
`‖D_m‖_{L₂[0,1]} ≤ M`. Only `f` and its top derivative are bounded (the Sobolev norm of
van der Vaart and Wellner 2023, p. 228, bounds every `‖D_j f‖₂`), so this ball contains the
book's ball of periodic functions with classical derivatives. -/
def periodicSobolevBall (m : ℕ) (M : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ D : ℕ → ℝ → ℝ, D 0 = f ∧
    (∀ j < m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x) ∧
    (∀ j < m, D j 0 = D j 1) ∧
    MemLp (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    eLpNorm f 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M ∧
    eLpNorm (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M}

theorem intervalIntegrable_of_memLp_Icc {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1))) : IntervalIntegrable u volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 (hu.integrable one_le_two)

theorem memLp_of_mem_periodicSobolevBall {m : ℕ} {M : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ periodicSobolevBall m M) : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  obtain ⟨D, rfl, -, -, -, hf0, -⟩ := hf
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 <|
        lt_of_le_of_lt hf0 ENNReal.ofReal_lt_top

/-- The `m`-th derivative of a member of the periodic Sobolev ball multiplies its Fourier
coefficients by `(2πin)^m`: `‖D̂_m(n)‖ = (2π|n|)^m ‖f̂(n)‖` for `n ≠ 0`. -/
theorem exists_norm_unitFourierCoeff_eq {m : ℕ} {M : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ periodicSobolevBall m M) :
    ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
      eLpNorm g 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M ∧
      ∀ n : ℤ, n ≠ 0 →
        ‖unitFourierCoeff g n‖ = (2 * Real.pi * |(n : ℝ)|) ^ m * ‖unitFourierCoeff f n‖ := by
  obtain ⟨D, rfl, hd, hp, hm2, -, hmM⟩ := hf
  refine ⟨D m, hm2, hmM, fun n hn => ?_⟩
  have key : ∀ j ≤ m, ‖unitFourierCoeff (D j) n‖ =
      (2 * Real.pi * |(n : ℝ)|) ^ j * ‖unitFourierCoeff (D 0) n‖ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjm : j < m := by omega
      have hint : IntervalIntegrable (D (j + 1)) volume 0 1 := by
        rcases Nat.lt_or_ge (j + 1) m with h | h
        · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun x hx => ?_
          exact (hd (j + 1) h x hx).continuousAt.continuousWithinAt
        · rw [show j + 1 = m by omega]
          exact intervalIntegrable_of_memLp_Icc hm2
      rw [unitFourierCoeff_deriv (hd j hjm) hint (hp j hjm) hn, norm_mul, norm_two_pi_I_mul,
        ih (by omega), pow_succ]
      ring
  exact key m le_rfl

theorem one_add_pow_le_two_pow_mul {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    (1 + y) ^ m ≤ 2 ^ m * (1 + y ^ m) := by
  rcases le_total 1 y with h | h
  · calc (1 + y) ^ m ≤ (2 * y) ^ m := by gcongr; linarith
      _ = 2 ^ m * y ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + y ^ m) := by gcongr; linarith
  · calc (1 + y) ^ m ≤ (2 : ℝ) ^ m := by gcongr; linarith
      _ ≤ 2 ^ m * (1 + y ^ m) := by
          have : (0 : ℝ) ≤ y ^ m := pow_nonneg hy m
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]

/-- An injection `ℤ ⊕ ℤ → ℕ` with `σ(i) + 1 ≤ 4(|n| + 1)` on the `n`-th coordinates. -/
def intSumIndex : ℤ ⊕ ℤ → ℕ :=
  Sum.elim (fun n => 2 * (2 * n.natAbs + if n < 0 then 1 else 0))
    (fun n => 2 * (2 * n.natAbs + if n < 0 then 1 else 0) + 1)

theorem intSumIndex_injective : Function.Injective intSumIndex := by
  have hz : ∀ n n' : ℤ, 2 * n.natAbs + (if n < 0 then 1 else 0) =
      2 * n'.natAbs + (if n' < 0 then 1 else 0) → n = n' := by
    intro n n' h
    split_ifs at h with h1 h2 h2 <;> omega
  rintro (n | n) (n' | n') h <;> simp only [intSumIndex, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (hz n n' (by omega))
  · omega
  · omega
  · exact congrArg _ (hz n n' (by omega))

theorem intSumIndex_add_one_le (i : ℤ ⊕ ℤ) :
    (intSumIndex i : ℝ) + 1 ≤ 4 * (|((Sum.elim id id i : ℤ) : ℝ)| + 1) := by
  have h : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := fun n => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rcases i with n | n <;> simp only [intSumIndex, Sum.elim_inl, Sum.elim_inr, id] <;>
    split_ifs <;> push_cast <;> rw [h n] <;> linarith [abs_nonneg (n : ℝ)]

/-- **Separated sets in the periodic Sobolev ball** (Theorem 2.7.4 of van der Vaart and Wellner
2023, p. 232, for `d = 1`, `p = q = 2`, the `L₂`-norm and integer smoothness `m ≥ 1`, on
periodic functions). For `M > 0` and `ε > 0`, every subset of `periodicSobolevBall m M` whose
pairwise `L₂[0, 1]` distances exceed `ε` has at most `(2√2 e^m)^K` members,
`K = ⌈(2^{3m+3} M/ε)^{1/m}⌉`; thus `log D(ε) ≤ (m + log(2√2)) ((2^{3m+3} M/ε)^{1/m} + 1)`,
the book's order `(1/ε)^{1/m}` (`d/α` with `d = 1`, `α = m`).

Proof: the real and imaginary parts of the Fourier coefficients on `[0, 1]` lie in the
ellipsoid `∑ₙ wₙ² |f̂(n)|² ≤ 1`, `wₙ = (1 + (2π|n|)^m)/(2M)`, by Parseval's identity and
`D̂_m(n) = (2πin)^m f̂(n)`; Parseval also gives the `L₂` distance. Conclude by
`card_le_of_separated_coeffEllipsoid_rpow` with `σ = intSumIndex`, `b = 1/(2^{3m+1} M)`. -/
theorem card_le_of_separated_periodicSobolevBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) {t : Finset (ℝ → ℝ)} (ht : (t : Set (ℝ → ℝ)) ⊆ periodicSobolevBall m M)
    (hsep : (t : Set (ℝ → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal ε < eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (t.card : ℝ) ≤ (2 * √2 * Real.exp m) ^ ⌈(2 ^ (3 * m + 3) * M / ε) ^ (1 / (m : ℝ))⌉₊ := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  set T := periodicSobolevBall m M
  set w : ℤ → ℝ := fun n => (1 + (2 * Real.pi * |(n : ℝ)|) ^ m) / (2 * M) with hw
  set c : (ℝ → ℝ) → ℤ ⊕ ℤ → ℝ := fun f => reImCoeff (unitFourierCoeff f) with hc
  have hint2' : ∀ g : ℝ → ℝ, MemLp g 2 μ → eLpNorm g 2 μ ≤ ENNReal.ofReal M →
      (∫ x in (0 : ℝ)..1, g x ^ 2) ≤ M ^ 2 := by
    intro g hg hgM
    rw [eLpNorm_restrict_Icc_eq hg, ENNReal.ofReal_le_ofReal_iff hM.le] at hgM
    have hI0 : 0 ≤ ∫ x in (0 : ℝ)..1, g x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
    nlinarith [Real.sq_sqrt hI0, Real.sqrt_nonneg (∫ x in (0 : ℝ)..1, g x ^ 2)]
  have hint2 : ∀ f ∈ T, (∫ x in (0 : ℝ)..1, f x ^ 2) ≤ M ^ 2 := by
    intro f hf
    have hmem := memLp_of_mem_periodicSobolevBall hf
    obtain ⟨D, rfl, -, -, -, hf0, -⟩ := hf
    exact hint2' _ hmem hf0
  have hone : ∀ (z : ℤ → ℂ), Summable (fun n => ‖z n‖ ^ 2) →
      Summable (fun i => reImCoeff z i ^ 2) ∧
        ∑' i, reImCoeff z i ^ 2 = ∑' n, ‖z n‖ ^ 2 := by
    intro z hz
    obtain ⟨h1, h2⟩ := summable_tsum_reImCoeff z (fun _ => 1) (by simpa using hz)
    have he : ∀ i, (Sum.elim (fun _ : ℤ => (1 : ℝ)) (fun _ => 1) i * reImCoeff z i) ^ 2 =
        reImCoeff z i ^ 2 := by rintro (n | n) <;> simp
    simp only [he] at h1 h2
    exact ⟨h1, by simpa using h2⟩
  have hsq : ∀ f ∈ T, Summable fun i => c f i ^ 2 := fun f hf =>
    (hone _ (hasSum_sq_unitFourierCoeff (memLp_of_mem_periodicSobolevBall hf)).summable).1
  -- the weighted sums
  have hW : ∀ f ∈ T, Summable (fun n => w n ^ 2 * ‖unitFourierCoeff f n‖ ^ 2) ∧
      ∑' n, w n ^ 2 * ‖unitFourierCoeff f n‖ ^ 2 ≤ 1 := by
    intro f hf
    obtain ⟨g, hg, hgM, hfg⟩ := exists_norm_unitFourierCoeff_eq hf
    have hF := hasSum_sq_unitFourierCoeff (memLp_of_mem_periodicSobolevBall hf)
    have hG := hasSum_sq_unitFourierCoeff hg
    have hpt : ∀ n, w n ^ 2 * ‖unitFourierCoeff f n‖ ^ 2 ≤
        (‖unitFourierCoeff f n‖ ^ 2 + ‖unitFourierCoeff g n‖ ^ 2) / (2 * M ^ 2) := by
      intro n
      set x := (2 * Real.pi * |(n : ℝ)|) ^ m with hx
      have hx0 : 0 ≤ x := by positivity
      have hxg : x ^ 2 * ‖unitFourierCoeff f n‖ ^ 2 ≤ ‖unitFourierCoeff g n‖ ^ 2 := by
        rcases eq_or_ne n 0 with rfl | hn
        · have : x = 0 := by simp [hx, zero_pow hm.ne']
          rw [this]; simp
        · rw [hfg n hn, mul_pow]
      have hwn : w n ^ 2 = (1 + x) ^ 2 / (4 * M ^ 2) := by
        rw [hw]; simp only; rw [div_pow]; ring
      rw [hwn, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hF0 := sq_nonneg ‖unitFourierCoeff f n‖
      have hM2 : 0 < M ^ 2 := by positivity
      nlinarith [mul_nonneg (sq_nonneg (x - 1)) hF0, mul_le_mul_of_nonneg_right hxg hM2.le,
        mul_nonneg (mul_nonneg (sq_nonneg (x - 1)) hF0) hM2.le]
    have hS : Summable fun n =>
        (‖unitFourierCoeff f n‖ ^ 2 + ‖unitFourierCoeff g n‖ ^ 2) / (2 * M ^ 2) :=
      (hF.summable.add hG.summable).div_const _
    have hs : Summable (fun n => w n ^ 2 * ‖unitFourierCoeff f n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hpt hS
    refine ⟨hs, ?_⟩
    calc ∑' n, w n ^ 2 * ‖unitFourierCoeff f n‖ ^ 2
        ≤ ∑' n, (‖unitFourierCoeff f n‖ ^ 2 + ‖unitFourierCoeff g n‖ ^ 2) / (2 * M ^ 2) :=
          Summable.tsum_le_tsum hpt hs hS
      _ = ((∫ x in (0 : ℝ)..1, f x ^ 2) + ∫ x in (0 : ℝ)..1, g x ^ 2) / (2 * M ^ 2) := by
          rw [tsum_div_const, (hF.add hG).tsum_eq]
      _ ≤ (M ^ 2 + M ^ 2) / (2 * M ^ 2) := by
          gcongr
          · exact hint2 f hf
          · exact hint2' g hg hgM
      _ = 1 := by field_simp; ring
  have hsa : ∀ f ∈ T, Summable fun i => (Sum.elim w w i * c f i) ^ 2 := fun f hf =>
    (summable_tsum_reImCoeff _ w (hW f hf).1).1
  have hle : ∀ f ∈ T, ∑' i, (Sum.elim w w i * c f i) ^ 2 ≤ 1 := fun f hf => by
    rw [(summable_tsum_reImCoeff _ w (hW f hf).1).2]; exact (hW f hf).2
  have hD : ∀ f ∈ T, ∀ g ∈ T, eLpNorm (f - g) 2 μ ≤
      ENNReal.ofReal √(∑' i, (c f i - c g i) ^ 2) := by
    intro f hf g hg
    have hfm := memLp_of_mem_periodicSobolevBall hf
    have hgm := memLp_of_mem_periodicSobolevBall hg
    have hcoef : unitFourierCoeff f - unitFourierCoeff g = unitFourierCoeff (f - g) := by
      funext n
      exact (unitFourierCoeff_sub (intervalIntegrable_of_memLp_Icc hfm)
        (intervalIntegrable_of_memLp_Icc hgm) n).symm
    have hP := hasSum_sq_unitFourierCoeff (hfm.sub hgm)
    have heq : ∑' i, (c f i - c g i) ^ 2 = ∫ x in (0 : ℝ)..1, (f - g) x ^ 2 := by
      simp only [hc, reImCoeff_sub, hcoef]
      rw [(hone _ hP.summable).2, hP.tsum_eq]
    rw [heq, eLpNorm_restrict_Icc_eq (hfm.sub hgm)]
  -- the polynomial lower bound on the weights
  set b : ℝ := 1 / (2 ^ (3 * m + 1) * M) with hb
  have hb0 : 0 < b := by positivity
  have ha : ∀ i, b * ((intSumIndex i : ℝ) + 1) ^ (m : ℝ) ≤ Sum.elim w w i := by
    intro i
    set n : ℤ := Sum.elim id id i with hn
    have hwi : Sum.elim w w i = w n := by rcases i with n | n <;> rfl
    rw [hwi, Real.rpow_natCast]
    have h1 := intSumIndex_add_one_le i
    rw [← hn] at h1
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h2 : |(n : ℝ)| + 1 ≤ 1 + 2 * Real.pi * |(n : ℝ)| := by
      nlinarith [abs_nonneg (n : ℝ)]
    have h3 : ((intSumIndex i : ℝ) + 1) ^ m ≤ 8 ^ m * (1 + (2 * Real.pi * |(n : ℝ)|) ^ m) := by
      calc ((intSumIndex i : ℝ) + 1) ^ m ≤ (4 * (1 + 2 * Real.pi * |(n : ℝ)|)) ^ m := by
            gcongr; linarith
        _ = 4 ^ m * (1 + 2 * Real.pi * |(n : ℝ)|) ^ m := mul_pow _ _ _
        _ ≤ 4 ^ m * (2 ^ m * (1 + (2 * Real.pi * |(n : ℝ)|) ^ m)) := by
            gcongr; exact one_add_pow_le_two_pow_mul (by positivity) m
        _ = 8 ^ m * (1 + (2 * Real.pi * |(n : ℝ)|) ^ m) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    have h8 : (2 : ℝ) ^ (3 * m + 1) = 2 * 8 ^ m := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [hb, hw, h8]
    simp only
    rw [one_div, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h3, hM]
  have hmain := card_le_of_separated_coeffEllipsoid_rpow c (fun f g => eLpNorm (f - g) 2 μ)
    (Sum.elim w w) hsq hsa hle hD intSumIndex_injective hb0 (Nat.cast_pos.2 hm) ha hε ht hsep
  have hu : 4 / (b * ε) = 2 ^ (3 * m + 3) * M / ε := by
    rw [hb]; field_simp; ring
  rw [hu] at hmain
  exact hmain

/-- `log((2√2 e^α)^⌈v⌉) ≤ (α + log(2√2)) (v + 1)` for `α, v ≥ 0`: the entropy form of the
bounds `card_le_of_separated_coeffEllipsoid_rpow` and `card_le_of_separated_periodicSobolevBall`. -/
theorem log_two_sqrt_two_mul_exp_pow_ceil_le {α v : ℝ} (hα : 0 ≤ α) (hv : 0 ≤ v) :
    Real.log ((2 * √2 * Real.exp α) ^ ⌈v⌉₊) ≤ (α + Real.log (2 * √2)) * (v + 1) := by
  have h2 : (1 : ℝ) ≤ 2 * √2 := by
    have : (1 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos α).ne', Real.log_exp]
  have hl : 0 ≤ Real.log (2 * √2) + α := add_nonneg (Real.log_nonneg h2) hα
  have hK : (⌈v⌉₊ : ℝ) ≤ v + 1 := (Nat.ceil_lt_add_one hv).le
  nlinarith

/-- **Theorem 2.7.4 for periodic Sobolev balls** (van der Vaart and Wellner 2023, p. 232; `d = 1`,
`p = q = 2`, in `L₂`, integer `α = m ≥ 1`), packing-number form: for `M, ε > 0`,
`D(ε, periodicSobolevBall m M, L₂[0, 1]) ≤ (2√2 e^m)^K`, `K = ⌈(2^{3m+3} M/ε)^{1/m}⌉`, so that
`log D(ε) ≤ (m + log(2√2)) ((2^{3m+3} M/ε)^{1/m} + 1)`
(`log_two_sqrt_two_mul_exp_pow_ceil_le`), of the order `(M/ε)^{1/m}`. Covering numbers are
smaller (p. 147). -/
theorem lpPackingNumber_periodicSobolevBall_le {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) :
    lpPackingNumber 2 (volume.restrict (Icc (0 : ℝ) 1)) (ENNReal.ofReal ε)
        (periodicSobolevBall m M) ≤
      (⌊(2 * √2 * Real.exp m) ^ ⌈(2 ^ (3 * m + 3) * M / ε) ^ (1 / (m : ℝ))⌉₊⌋₊ : ℕ) := by
  refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
  exact Nat.le_floor (card_le_of_separated_periodicSobolevBall hm hM hε hS hsep)

/-- **Non-vacuity of the periodic Sobolev ball**: the constants `t` with `|t| ≤ M` belong to
`periodicSobolevBall m M` for every `m` (all derivatives of order `≥ 1` vanish). -/
theorem const_mem_periodicSobolevBall (m : ℕ) {M t : ℝ} (ht : |t| ≤ M) :
    (fun _ : ℝ => t) ∈ periodicSobolevBall m M := by
  have hvol : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hconst : ∀ u : ℝ, |u| ≤ M →
      eLpNorm (fun _ : ℝ => u) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M := by
    intro u hu
    have hne : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := by
      intro h; rw [h] at hvol; simp at hvol
    rw [eLpNorm_const _ two_ne_zero hne, hvol, ENNReal.one_rpow, mul_one,
      ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hu
  have hM : 0 ≤ M := (abs_nonneg t).trans ht
  refine ⟨fun j => if j = 0 then fun _ => t else fun _ => 0, by simp, ?_, ?_, ?_, hconst t ht, ?_⟩
  · intro j _ x _
    by_cases hj : j = 0
    · subst hj; simpa using hasDerivAt_const x t
    · simpa [hj] using hasDerivAt_const x (0 : ℝ)
  · intro j _
    by_cases hj : j = 0 <;> simp [hj]
  · by_cases hm : m = 0
    · simp only [hm, ite_true]
      exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 <|
        lt_of_le_of_lt (hconst t ht) ENNReal.ofReal_lt_top
    · simp only [hm, ite_false]
      exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 <|
        lt_of_le_of_lt (hconst 0 (by simpa using hM)) ENNReal.ofReal_lt_top
  · by_cases hm : m = 0
    · simpa [hm] using hconst t ht
    · simp [hm]

private lemma hasDerivAt_cos_shift (a c : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a * c ^ j * Real.cos (c * y + j * (Real.pi / 2)))
      (a * c ^ (j + 1) * Real.cos (c * x + ((j + 1 : ℕ) : ℝ) * (Real.pi / 2))) x := by
  have h1 : HasDerivAt (fun y : ℝ => c * y + j * (Real.pi / 2)) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).add_const (j * (Real.pi / 2))
  have h := h1.cos.const_mul (a * c ^ j)
  refine h.congr_deriv ?_
  push_cast
  rw [show c * x + (j + 1) * (Real.pi / 2) = c * x + j * (Real.pi / 2) + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two]
  ring

/-- **Non-vacuity with nonconstant members**: for `k, m : ℕ`, the function
`x ↦ a cos(2πkx)` belongs to `periodicSobolevBall m M` whenever `|a| ≤ M` and
`|a| (2πk)^m ≤ M`, with derivatives `D_j(x) = a (2πk)^j cos(2πkx + jπ/2)`. -/
theorem cos_mem_periodicSobolevBall (m k : ℕ) {M a : ℝ} (ha : |a| ≤ M)
    (hak : |a| * (2 * Real.pi * k) ^ m ≤ M) :
    (fun x => a * Real.cos (2 * Real.pi * k * x)) ∈ periodicSobolevBall m M := by
  set c : ℝ := 2 * Real.pi * k with hc
  have hc0 : 0 ≤ c := by positivity
  have hvol : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  set D : ℕ → ℝ → ℝ := fun j x => a * c ^ j * Real.cos (c * x + j * (Real.pi / 2)) with hD
  have hcont : ∀ j, Continuous (D j) := fun j => by
    simp only [hD]; fun_prop
  have hbd : ∀ j, eLpNorm (D j) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal (|a| * c ^ j) := by
    intro j
    refine (eLpNorm_le_of_ae_bound (C := |a| * c ^ j) (hcont j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
    · simp only [hD, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hc0]
      have := Real.abs_cos_le_one (c * x + j * (Real.pi / 2))
      have : 0 ≤ |a| * c ^ j := by positivity
      nlinarith
    · rw [hvol, ENNReal.one_rpow, one_mul]
  refine ⟨D, ?_, ?_, ?_, (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((hbd m).trans_lt ENNReal.ofReal_lt_top), ?_, ?_⟩
  · funext x; simp [hD, hc]
  · intro j _ x _
    exact hasDerivAt_cos_shift a c j x
  · intro j _
    simp only [hD, mul_zero, zero_add, mul_one]
    rw [show c + j * (Real.pi / 2) = j * (Real.pi / 2) + (k : ℕ) * (2 * Real.pi) by
      rw [hc]; ring, Real.cos_add_nat_mul_two_pi]
  · have h0 : D 0 = fun x => a * Real.cos (2 * Real.pi * k * x) := by funext x; simp [hD, hc]
    rw [← h0]
    exact (hbd 0).trans (ENNReal.ofReal_le_ofReal (by simpa using ha))
  · exact (hbd m).trans (ENNReal.ofReal_le_ofReal hak)

/-- **Non-vacuity**: for `M > 0` the periodic Sobolev ball is infinite, so the finite bound of
`lpPackingNumber_periodicSobolevBall_le` is not trivial. -/
theorem periodicSobolevBall_infinite (m : ℕ) {M : ℝ} (hM : 0 < M) :
    (periodicSobolevBall m M).Infinite := by
  have : Infinite (Icc (-M) M) := (Set.Icc_infinite (by linarith)).to_subtype
  refine Set.infinite_of_injective_forall_mem (f := fun t : Icc (-M) M => fun _ : ℝ => (t : ℝ))
    (fun t s h => Subtype.ext (congrFun h 0)) (fun t => ?_)
  exact const_mem_periodicSobolevBall m (abs_le.2 ⟨t.2.1, t.2.2⟩)

/-- **Non-vacuity of the packing bound**: for `m = 1`, `M = 1`, `ε = 1`,
`D(1, periodicSobolevBall 1 1, L₂[0, 1]) ≤ ⌊(2√2 e)^{64}⌋`. -/
example : lpPackingNumber 2 (volume.restrict (Icc (0 : ℝ) 1)) 1 (periodicSobolevBall 1 1) ≤
      (⌊(2 * √2 * Real.exp 1) ^ 64⌋₊ : ℕ) := by
  have h := lpPackingNumber_periodicSobolevBall_le (m := 1) Nat.one_pos one_pos one_pos
  norm_num at h
  exact h

end EmpiricalProcess
