/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SievedMEstimators

/-!
# Applications of the rate theorems: Lasso and classification

van der Vaart and Wellner (2023), §3.4.10 "Lasso" (pp. 454–457) and §3.4.11 "Classification"
(pp. 457–460), derived from the general rate theorems of
`EmpiricalProcess/Statistics/SievedMEstimators.lean` (Theorems 3.4.1 and 3.4.6).

## Main results

* `lasso_rate_event`, `lasso_rate`: **the Lasso** (§3.4.10) as a corollary of Theorem 3.4.6
  (`penalized_rate`) with the shifted modulus on the event `‖ℙₙ(ex)‖_∞ ≤ d̃λₙ²`: prediction rate
  `‖Xₙ(θ̂ₙ − θ₀)‖₂/√n = O*_P(δₙ)` and `ℓ₁` rate `‖θ̂ₙ − θ₀‖₁ = O*_P(κₙδₙ + δₙ²/λₙ²)` for any
  `δₙ ≥ λₙ²κₙ`, `κₙ` a compatibility constant. Deterministic pieces: `lassoCrit_basic` (the basic
  inequality), `lasso_modulus_core` (the modulus bound), `lasso_l1_core`.
* `margin_setIntegral_ge`, `tsybakov_setIntegral_ge`, `tsybakov_measureReal_le`:
  **Lemma 3.4.22** (Tsybakov's margin condition), for a general nonnegative `g` on a general
  finite measure space.
* `boundedOuterProb_sieve_rate_bracketing_radius`: Theorem 3.4.1 under a Bernstein bracketing
  bound with a nonlinear radius `ρₙ(δ)` (`ρₙ(tδₙ) ≥ t^γ ρₙ(δₙ)`), generalizing
  `boundedOuterProb_sieve_rate_bracketing` (linear radius); this is what the proof of
  Theorem 3.4.23 needs (radius `δ^{κ/(κ+1)}`).
* `classification_rate`, `classification_disagreement_rate`: **Theorem 3.4.23** (bracketing
  version): excess risk `O*_P(δₙ²)` and `Q(θ̂ₙ ≠ θ₀) = O*_P(δₙ^{2κ/(κ+1)})`.

## Generality relative to the book

* Lasso: the errors are arbitrary (no normality, independence or identical distribution); the
  only probabilistic input is `P*(‖ℙₙ(ex)‖_∞ > d̃λₙ²) → 0`. The dimension may grow (active
  coordinates `Iₙ`), the truth may depend on `n`, `T` is any set containing the support, `θ̂ₙ`
  need only nearly beat `θ₀` in the Lasso criterion, and the rate `δₙ` is any `δₙ ≥ λₙ²κₙ`.
* Lemma 3.4.22 is stated for an arbitrary `g ≥ 0` (the book: `g = |2η − 1|`), so no conditional
  distributions are needed; Theorem 3.4.23 takes the excess-risk identity
  `P(m_θ − m_θ₀) = ∫_{θ ≠ θ₀} g dQ` as a hypothesis. `δₙ → 0` is weakened to `δₙ ≤ 1`.

## Corrections to the book

* p. 456: the constant `d = (c − 1/L)/(2 + 1/L)` does not make the second term of the display
  vanish; `(2d + 1)/L + 2d ≤ c` (e.g. `d = (c − 1/L)/(2 + 2/L)`) does (`lasso_modulus_core`).
* Lemma 3.4.22: the constant `C^{−1/κ}` is not valid for `κ < 1`; `(2C)^{−1/κ}` is
  (`tsybakov_setIntegral_ge`, with an example in its docstring).

## Encodings and constants (the library's own)

* Coordinates are a finite set `Iₙ` in an index type `ι`; the book's `S₀` is `Tₙ ⊆ Iₙ`; the
  compatibility condition is stated with a constant `κₙ` (the book's
  `√(n|S₀|)/(‖Xₙ‖ψ(S₀))`). The penalty of Theorem 3.4.6 is `J(θ) = ‖θ_{I∖T}‖₁^{1/2}`.
* Class labels `{−1, 1}` are `Bool`; `zeroOneLoss θ (x, y) = 1_{y ≠ θ(x)}`.
* Constants: the modulus `√n (2d̃ + 1)λₙ²κₙδ` and `C = 2d̃ + 1` for the Lasso, the `ℓ₁` constant
  `R + (1 + 1/L)R²`; `(2K)^{−1/κ}/2` in Lemma 3.4.22; the radius
  `ρ(δ) = (2(2(2K)^{1/κ}δ²)^{κ/(κ+1)})^{1/2}`, the scaling exponent `max(β, 2β − 2γ)` and the rate
  constant `80 C₀(1 + C₁)` in the bracketing theorems.

## Not formalized

* §3.4.10: here the event hypothesis `hE` is an assumption; it is discharged for sub-Gaussian
  and Gaussian errors in `LassoSubGaussian.lean` (`lasso_rate_of_hasSubgaussianMGF`,
  `lasso_rate_gaussian`) by a tail bound and a union bound (Lemma 2.2.2 itself is not needed).
* §3.4.11: the conversion of `L₂(P)` brackets of the classifiers into Bernstein brackets of the
  loss differences is in `ClassificationBrackets.lean` (`classification_rate_l2Bracketing`);
  the uniform-entropy version (Theorem 2.14.2) is `classification_rate_uniformEntropy`; the
  version with the Bayes classifier and `g = |2η − 1|`, which discharges `hexcess`, is
  `classification_rate_bayes`, and the `κ = ∞` case of Lemma 3.4.22 is
  `zeroOneExcess_ge_of_boundedAway`. Example 3.4.24 for infinite VC classes is
  `classification_rate_vc` and Example 3.4.26 is `classification_rate_convex` in the plane.
  Example 3.4.25 in positive boundary dimension is `classification_rate_smooth_subgraphs`
  for finite margin exponents and `classification_rate_smooth_subgraphs_boundedAway` for
  a positive margin gap. Fixed finite intersections are
  `classification_rate_finiteMin_smooth_subgraphs` and
  `classification_rate_finiteMin_smooth_subgraphs_boundedAway`. Input dimension one is
  `classification_rate_realThreshold` and `classification_rate_realThreshold_boundedAway`,
  including nonempty finite intersections. Example 3.4.26 for `d ≥ 3` remains open.
* §3.4.8 (least absolute deviation), §3.4.9 (penalized least squares with Sobolev penalty) and
  §3.4.12 (support vector machines) are in `LeastAbsoluteDeviation.lean` (with the entropy
  modulus in `LeastAbsoluteDeviationEntropy.lean`), `PenalizedLeastSquares.lean` and the
  `SupportVectorMachine*.lean` files.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MEstimators (BoundedOuterProb)
open SievedMEstimators

/-! ### §3.4.10: the Lasso -/

section Lasso

variable {ι : Type*} {n : ℕ}

/-- The `ℓ₁` seminorm `‖v_A‖₁ = ∑_{j ∈ A} |vⱼ|` of the coordinates in a finite index set `A`
(§3.4.10, p. 454: `‖θ_S‖₁` for `S ⊂ {1, …, p}`). -/
noncomputable def lassoL1 (A : Finset ι) (v : ι → ℝ) : ℝ := ∑ j ∈ A, |v j|

/-- The linear predictor `vᵗx = ∑_{j ∈ A} vⱼ xⱼ` over the active coordinates `A`. -/
noncomputable def lassoLin (A : Finset ι) (v x : ι → ℝ) : ℝ := ∑ j ∈ A, v j * x j

/-- The squared empirical prediction norm `ℙₙ(vᵗx)² = n⁻¹ ‖Xₙ v‖₂²` (p. 455). -/
noncomputable def lassoPredSq (A : Finset ι) (x : Fin n → ι → ℝ) (v : ι → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, lassoLin A v (x i) ^ 2

/-- The cross term `ℙₙ(e vᵗx) = n⁻¹ ∑ᵢ eᵢ vᵗxᵢ` (p. 454). -/
noncomputable def lassoCross (A : Finset ι) (x : Fin n → ι → ℝ) (e : Fin n → ℝ) (v : ι → ℝ) :
    ℝ :=
  (n : ℝ)⁻¹ * ∑ i, e i * lassoLin A v (x i)

/-- The `j`-th coordinate of the random vector `ℙₙ(ex) = n⁻¹ ∑ᵢ eᵢ xᵢ` (p. 455); its maximum
norm over the active coordinates is the book's `Zₙ`. -/
noncomputable def lassoCorr (x : Fin n → ι → ℝ) (e : Fin n → ℝ) (j : ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, e i * x i j

/-- The Lasso criterion `θ ↦ ℙₙ(Y − θᵗx)² + λ² ‖θ‖₁` (p. 454), all sums over the active
coordinates `A`. -/
noncomputable def lassoCrit (A : Finset ι) (x : Fin n → ι → ℝ) (Y : Fin n → ℝ) (lam : ℝ)
    (θ : ι → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (Y i - lassoLin A θ (x i)) ^ 2 + lam ^ 2 * lassoL1 A θ

theorem lassoL1_nonneg (A : Finset ι) (v : ι → ℝ) : 0 ≤ lassoL1 A v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lassoPredSq_nonneg (A : Finset ι) (x : Fin n → ι → ℝ) (v : ι → ℝ) :
    0 ≤ lassoPredSq A x v :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] theorem lassoL1_zero (A : Finset ι) : lassoL1 A 0 = 0 := by simp [lassoL1]

@[simp] theorem lassoLin_zero (A : Finset ι) (x : ι → ℝ) : lassoLin A 0 x = 0 := by
  simp [lassoLin]

@[simp] theorem lassoPredSq_zero (A : Finset ι) (x : Fin n → ι → ℝ) : lassoPredSq A x 0 = 0 := by
  simp [lassoPredSq]

@[simp] theorem lassoCross_zero (A : Finset ι) (x : Fin n → ι → ℝ) (e : Fin n → ℝ) :
    lassoCross A x e 0 = 0 := by
  simp [lassoCross]

theorem lassoLin_sub (A : Finset ι) (u v x : ι → ℝ) :
    lassoLin A (u - v) x = lassoLin A u x - lassoLin A v x := by
  simp only [lassoLin, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The triangle inequality for `lassoL1`. -/
theorem lassoL1_le_add (A : Finset ι) (u v : ι → ℝ) :
    lassoL1 A u ≤ lassoL1 A v + lassoL1 A (u - v) := by
  unfold lassoL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := abs_add_le (v j) (u j - v j)
  simp only [Pi.sub_apply]
  rwa [add_sub_cancel] at this

/-- Interchanging the sums: `ℙₙ(e vᵗx) = vᵗ ℙₙ(ex)`. -/
theorem lassoCross_eq (A : Finset ι) (x : Fin n → ι → ℝ) (e : Fin n → ℝ) (v : ι → ℝ) :
    lassoCross A x e v = ∑ j ∈ A, v j * lassoCorr x e j := by
  unfold lassoCross lassoCorr lassoLin
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The bound `|(θ − θ₀)ᵗ ℙₙ(ex)| ≤ ‖θ − θ₀‖₁ ‖ℙₙ(ex)‖_∞` (p. 455). -/
theorem abs_lassoCross_le {A : Finset ι} (x : Fin n → ι → ℝ) (e : Fin n → ℝ) (v : ι → ℝ)
    {D : ℝ} (hD : ∀ j ∈ A, |lassoCorr x e j| ≤ D) :
    |lassoCross A x e v| ≤ D * lassoL1 A v := by
  rw [lassoCross_eq, lassoL1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul, mul_comm D]
  exact mul_le_mul_of_nonneg_left (hD j hj) (abs_nonneg _)

variable [DecidableEq ι]

/-- `‖v‖₁` over `I` splits into the parts on `T ⊆ I` and on `I \ T`. -/
theorem lassoL1_split {I T : Finset ι} (hTI : T ⊆ I) (v : ι → ℝ) :
    lassoL1 I v = lassoL1 T v + lassoL1 (I \ T) v := by
  unfold lassoL1
  rw [← Finset.sum_sdiff hTI, add_comm]

/-- The basic inequality of the Lasso (p. 455): with `Yᵢ = θ₀ᵗxᵢ + eᵢ` and `θ₀` vanishing on
`I \ T`, `T ⊆ I`, the centered criterion
`Mₙ(θ) = 2ℙₙ(e(θ − θ₀)ᵗx) − ℙₙ((θ − θ₀)ᵗx)² + λ²‖(θ − θ₀)_T‖₁` satisfies
`Mₙ(θ) − λ²‖θ_{I∖T}‖₁ ≥ crit(θ₀) − crit(θ)`. In particular `crit(θ) ≤ crit(θ₀)` gives
the book's `Mₙ(θ̂ₙ) − λₙ²J²(θ̂ₙ) ≥ 0 = Mₙ(θ₀) − λₙ²J²(θ₀)`. -/
theorem lassoCrit_basic {I T : Finset ι} (hTI : T ⊆ I) (x : Fin n → ι → ℝ) (e : Fin n → ℝ)
    (lam : ℝ) (θ0 θ : ι → ℝ) (hθ0 : ∀ j ∈ I \ T, θ0 j = 0) :
    lassoCrit I x (fun i => lassoLin I θ0 (x i) + e i) lam θ0 -
        lassoCrit I x (fun i => lassoLin I θ0 (x i) + e i) lam θ ≤
      2 * lassoCross I x e (θ - θ0) - lassoPredSq I x (θ - θ0) +
        lam ^ 2 * lassoL1 T (θ - θ0) - lam ^ 2 * lassoL1 (I \ T) θ := by
  have hoff : lassoL1 (I \ T) θ0 = 0 := by
    unfold lassoL1
    exact Finset.sum_eq_zero fun j hj => by rw [hθ0 j hj, abs_zero]
  have hcrit : lassoCrit I x (fun i => lassoLin I θ0 (x i) + e i) lam θ0 -
      lassoCrit I x (fun i => lassoLin I θ0 (x i) + e i) lam θ =
      2 * lassoCross I x e (θ - θ0) - lassoPredSq I x (θ - θ0) +
        lam ^ 2 * (lassoL1 I θ0 - lassoL1 I θ) := by
    unfold lassoCrit lassoCross lassoPredSq
    simp_rw [lassoLin_sub]
    have : ∀ i, (lassoLin I θ0 (x i) + e i - lassoLin I θ0 (x i)) ^ 2 -
        (lassoLin I θ0 (x i) + e i - lassoLin I θ (x i)) ^ 2 =
        2 * (e i * (lassoLin I θ (x i) - lassoLin I θ0 (x i))) -
          (lassoLin I θ (x i) - lassoLin I θ0 (x i)) ^ 2 := fun i => by ring
    have hs : ∑ i, (lassoLin I θ0 (x i) + e i - lassoLin I θ0 (x i)) ^ 2 -
        ∑ i, (lassoLin I θ0 (x i) + e i - lassoLin I θ (x i)) ^ 2 =
        2 * ∑ i, e i * (lassoLin I θ (x i) - lassoLin I θ0 (x i)) -
          ∑ i, (lassoLin I θ (x i) - lassoLin I θ0 (x i)) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => this i
    linear_combination (n : ℝ)⁻¹ * hs
  rw [hcrit, lassoL1_split hTI θ0, lassoL1_split hTI θ, hoff]
  have htri := lassoL1_le_add T θ0 θ
  have hneg : lassoL1 T (θ0 - θ) = lassoL1 T (θ - θ0) := by
    unfold lassoL1
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; exact abs_sub_comm _ _
  rw [hneg] at htri
  have hl : 0 ≤ lam ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left htri hl]

/-- The compatibility step of p. 455: if `‖v_{I∖T}‖₁ ≤ L‖v_T‖₁` implies `‖v_T‖₁ ≤ κ q`, then
always `‖v_T‖₁ ≤ κ q + ‖v_{I∖T}‖₁/L`. -/
theorem le_compat_add {a b κ q L : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hq : 0 ≤ q) (hL : 0 < L)
    (hcomp : b ≤ L * a → a ≤ κ * q) : a ≤ κ * q + b / L := by
  have hbL : 0 ≤ b / L := div_nonneg hb hL.le
  by_cases h : b ≤ L * a
  · linarith [hcomp h]
  · push Not at h
    have : a < b / L := by rw [lt_div_iff₀ hL]; linarith
    nlinarith [mul_nonneg hκ hq]

/-- The deterministic core of the Lasso modulus (pp. 455–456). Write `a = ‖(θ − θ₀)_T‖₁`,
`b = ‖(θ − θ₀)_{I∖T}‖₁`, `q = dₙ(θ, θ₀)`, `G = (θ − θ₀)ᵗℙₙ(ex)`. If `|G| ≤ d̃λ²(a + b)`
(true on the event `‖ℙₙ(ex)‖_∞ ≤ d̃λₙ²`), the compatibility implication, `q < δ` and
`λ²b ≤ δ²` (the penalty restriction `J(θ) < δ/λ`), then for `(2d̃ + 1)/L + 2d̃ ≤ c`
`2G + λ²a − cδ² ≤ (2d̃ + 1) λ² κ δ`.

The book's choice `d̃ = (c − 1/L)/(2 + 1/L)` (p. 456) does not make the second term of the
display on p. 456 vanish; `d̃ = (c − 1/L)/(2 + 2/L)` does, and it is what the condition here
gives. -/
theorem lasso_modulus_core {G a b q lam2 κ L c dd δ : ℝ} (hG : |G| ≤ dd * lam2 * (a + b))
    (hb : 0 ≤ b) (hlam2 : 0 ≤ lam2) (hκ : 0 ≤ κ) (hL : 0 < L) (hdd : 0 ≤ dd)
    (hc : (2 * dd + 1) / L + 2 * dd ≤ c) (hcomp : b ≤ L * a → a ≤ κ * q) (hq0 : 0 ≤ q)
    (hq : q < δ) (hpen : lam2 * b ≤ δ ^ 2) :
    2 * G + lam2 * a - c * δ ^ 2 ≤ (2 * dd + 1) * lam2 * κ * δ := by
  have hfrac : 0 ≤ (2 * dd + 1) / L := by positivity
  have hc0 : 0 ≤ c := by linarith
  have hab := le_compat_add hb hκ hq0 hL hcomp
  set A := (2 * dd + 1) * lam2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hG' : 2 * G ≤ 2 * (dd * lam2 * (a + b)) := by linarith [le_abs_self G]
  have h1 : 2 * G + lam2 * a ≤ A * a + 2 * dd * lam2 * b := by rw [hA]; nlinarith
  have h2 : A * a ≤ A * (κ * q + b / L) := mul_le_mul_of_nonneg_left hab hA0
  have h3 : A * (κ * q) ≤ A * (κ * δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq.le hκ) hA0
  have h4 : A * (b / L) + 2 * dd * lam2 * b = lam2 * b * ((2 * dd + 1) / L + 2 * dd) := by
    rw [hA]; field_simp
  have h5 : lam2 * b * ((2 * dd + 1) / L + 2 * dd) ≤ lam2 * b * c :=
    mul_le_mul_of_nonneg_left hc (mul_nonneg hlam2 hb)
  have h6 : lam2 * b * c ≤ δ ^ 2 * c := mul_le_mul_of_nonneg_right hpen hc0
  nlinarith

/-- Off the set `T`, `θ − θ₀` and `θ` agree when `θ₀` vanishes on `I \ T`. -/
theorem lassoL1_sdiff_sub {I T : Finset ι} (θ0 θ : ι → ℝ) (hθ0 : ∀ j ∈ I \ T, θ0 j = 0) :
    lassoL1 (I \ T) (θ - θ0) = lassoL1 (I \ T) θ := by
  unfold lassoL1
  exact Finset.sum_congr rfl fun j hj => by simp only [Pi.sub_apply, hθ0 j hj, sub_zero]

/-- The event `‖ℙₙ(ex)‖_∞ ≤ d̃λₙ²` over the active coordinates (the book's `Ωₙ`, p. 456). -/
def lassoEvent {Ω : Type*} (I : Finset ι) (x : Fin n → ι → ℝ) (e : Ω → Fin n → ℝ)
    (dd lam : ℝ) : Set Ω :=
  {ω | ∀ j ∈ I, |lassoCorr x (e ω) j| ≤ dd * lam ^ 2}

/-- **Lasso: rate of convergence, event form** (§3.4.10, pp. 454–456), as a corollary of
Theorem 3.4.6 (`penalized_rate`) with the shifted modulus of Addendum 3.4.3.

Setting (for each `n`): coordinates in a finite set `Iₙ ⊆ ι` (the book's `{1, …, p}`, `p = pₙ`
may grow), fixed design `xₙ,ᵢ ∈ ℝ^ι`, `Yₙ,ᵢ = θₙ,₀ᵗxₙ,ᵢ + eₙ,ᵢ`, a set `Tₙ ⊆ Iₙ` off which
`θₙ,₀` vanishes (the book's support `S₀`), `θ̂ₙ` arbitrary with Lasso criterion
`ℙₙ(Y − θ̂ₙᵗx)² + λₙ²‖θ̂ₙ‖₁ ≤ ℙₙ(Y − θₙ,₀ᵗx)² + λₙ²‖θₙ,₀‖₁ + O*_P(δₙ²)`. Assume, for some `L > 0`,
`d̃ ≥ 0`, `c < 1` with `(2d̃ + 1)/L + 2d̃ ≤ c`:
* compatibility (p. 455): `‖v_{I∖T}‖₁ ≤ L‖v_T‖₁ ⇒ ‖v_T‖₁ ≤ κₙ ‖Xₙv‖₂/√n`, for large `n`;
* `P*(‖ℙₙ(eₙx)‖_∞ > d̃λₙ²) → 0`;
* `0 < δₙ` and `λₙ²κₙ ≤ δₙ`, for large `n`.
Then `max(‖Xₙ(θ̂ₙ − θₙ,₀)‖₂/√n, λₙ‖θ̂ₙ,_{I∖T}‖₁^{1/2}) = O*_P(δₙ)`, in the event form.

Specialization: the book's compatibility number gives `κₙ = √(n|S₀|)/(‖Xₙ‖ψ(S₀))`, so
`δₙ = λₙ²κₙ`; for Gaussian errors and `λₙ²` a large multiple of `√(log p) ‖Xₙ‖/n` the event has
probability tending to one (p. 456; here it enters as the hypothesis `hE`, which is discharged
in `LassoSubGaussian.lasso_rate_gaussian` by a Gaussian tail bound and a union bound), and the
rate is the book's
`‖Xₙ(θ̂ₙ − θ₀)‖₂ = O_P(√(log p) √|S₀|/ψ(S₀))`.

Generality relative to the book: no assumption on the errors (no normality, independence or
identical distribution) except `hE`; `T` is any set containing the support (an oracle set), the
truth may depend on `n`, `θ̂ₙ` need only nearly beat `θₙ,₀`, and the constant `L` need only be
positive (the condition on `c` forces `L > 1`). The book's `d̃ = (c − 1/L)/(2 + 1/L)` is replaced
by the condition `(2d̃ + 1)/L + 2d̃ ≤ c` (see `lasso_modulus_core`). The penalty is
`J(θ) = ‖θ_{I∖T}‖₁^{1/2}` and the library's `λₙ²J²` is the book's `λₙ²‖θ_{S₀ᶜ}‖₁`; the
modulus `φₙ(δ) = √n (2d̃ + 1) λₙ² κₙ δ` (the book's `φ̃ₙ`), with `α = 1`, `C = 2d̃ + 1`. -/
theorem lasso_rate_event {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (I T : ℕ → Finset ι) (hTI : ∀ n, T n ⊆ I n)
    (x : ∀ n, Fin n → ι → ℝ) (e : ∀ n, Ω n → Fin n → ℝ) (θ0 : ℕ → ι → ℝ)
    (hθ0 : ∀ n, ∀ j ∈ I n \ T n, θ0 n j = 0) (θh : ∀ n, Ω n → ι → ℝ) (lam κ δ : ℕ → ℝ)
    {L c dd : ℝ} (hL : 0 < L) (hdd : 0 ≤ dd) (hc : (2 * dd + 1) / L + 2 * dd ≤ c) (hc1 : c < 1)
    (hlam : ∀ n, 0 ≤ lam n) (hκ : ∀ᶠ n in atTop, 0 ≤ κ n)
    (hcomp : ∀ᶠ n in atTop, ∀ v : ι → ℝ, lassoL1 (I n \ T n) v ≤ L * lassoL1 (T n) v →
      lassoL1 (T n) v ≤ κ n * Real.sqrt (lassoPredSq (I n) (x n) v))
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδκ : ∀ᶠ n in atTop, lam n ^ 2 * κ n ≤ δ n)
    (hE : Tendsto (fun n => μ n (lassoEvent (I n) (x n) (e n) dd (lam n))ᶜ) atTop (𝓝 0))
    (hmin : BoundedOuterProb μ fun n ω => max 0
      ((lassoCrit (I n) (x n) (fun i => lassoLin (I n) (θ0 n) (x n i) + e n ω i) (lam n)
          (θh n ω) -
        lassoCrit (I n) (x n) (fun i => lassoLin (I n) (θ0 n) (x n i) + e n ω i) (lam n)
          (θ0 n)) / δ n ^ 2)) :
    ∀ ε, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      μ n {ω | R * δ n < max (Real.sqrt (lassoPredSq (I n) (x n) (θh n ω - θ0 n)))
        (lam n * Real.sqrt (lassoL1 (I n \ T n) (θh n ω)))} ≤ ENNReal.ofReal ε := by
  have hc0 : 0 ≤ c := by
    have : 0 ≤ (2 * dd + 1) / L := by positivity
    linarith
  set Mn : ∀ n, Ω n → (ι → ℝ) → ℝ := fun n ω θ =>
    2 * lassoCross (I n) (x n) (e n ω) (θ - θ0 n) - lassoPredSq (I n) (x n) (θ - θ0 n) +
      lam n ^ 2 * lassoL1 (T n) (θ - θ0 n) with hMn
  set Mbar : ∀ n, Ω n → (ι → ℝ) → ℝ := fun n _ θ => -lassoPredSq (I n) (x n) (θ - θ0 n)
    with hMbar
  set d : ∀ n, Ω n → (ι → ℝ) → ℝ := fun n _ θ => Real.sqrt (lassoPredSq (I n) (x n) (θ - θ0 n))
    with hd
  set J : ∀ n, Ω n → (ι → ℝ) → ℝ := fun n _ θ => Real.sqrt (lassoL1 (I n \ T n) θ) with hJ
  have hJ0 : ∀ n ω, J n ω (θ0 n) = 0 := fun n ω => by
    simp only [hJ]
    rw [← lassoL1_sdiff_sub (θ0 n) (θ0 n) (hθ0 n), sub_self, lassoL1_zero, Real.sqrt_zero]
  have key := penalized_rate μ (fun _ => univ) θ0 θ0 θh (fun _ _ => mem_univ _) Mn Mbar d J
    (fun _ _ _ => Real.sqrt_nonneg _) lam hlam (fun n _ => lam n)
    (fun n => lassoEvent (I n) (x n) (e n) dd (lam n)) (fun _ => -1) δ (fun n => Real.sqrt n)
    (fun n δ' => Real.sqrt n * ((2 * dd + 1) * lam n ^ 2 * κ n * δ')) hc0 hc1
    (α := 1) (C := 2 * dd + 1) (by norm_num) (by positivity) hδ ?hs ?hdrift ?hdisc hE ?hmod ?hφ
    ?hrate ?hnear
  case hs =>
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  case hdrift =>
    refine Eventually.of_forall fun n ω θ _ _ => le_of_eq ?_
    simp only [hMbar, hd, sub_self, lassoPredSq_zero, neg_zero, sub_zero]
    rw [Real.sq_sqrt (lassoPredSq_nonneg _ _ _)]
  case hdisc =>
    exact hδ.mono fun n _ ω => by simp only [sub_self]; positivity
  case hmod =>
    filter_upwards [hκ, hcomp, hδ] with n hκn hcn hδn
    intro δ' hδ'
    refine outerLIntegral_le_ofReal_of_le (μ n) fun ω => ?_
    by_cases hω : ω ∈ lassoEvent (I n) (x n) (e n) dd (lam n)
    · rw [indicator_of_mem hω]
      refine iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      obtain ⟨-, hθd, hθJ⟩ := hθ
      set v := θ - θ0 n with hv
      have hW : (Mn n ω θ - Mbar n ω θ) - (Mn n ω (θ0 n) - Mbar n ω (θ0 n)) =
          2 * lassoCross (I n) (x n) (e n ω) v + lam n ^ 2 * lassoL1 (T n) v := by
        simp only [hMn, hMbar, sub_self, lassoCross_zero, lassoPredSq_zero, lassoL1_zero]
        ring
      rw [hW]
      have hb0 := lassoL1_nonneg (I n \ T n) v
      have hG : |lassoCross (I n) (x n) (e n ω) v| ≤
          dd * lam n ^ 2 * (lassoL1 (T n) v + lassoL1 (I n \ T n) v) := by
        rw [← lassoL1_split (hTI n)]
        exact abs_lassoCross_le (x n) (e n ω) v hω
      have hpen : lam n ^ 2 * lassoL1 (I n \ T n) v ≤ δ' ^ 2 := by
        rw [hv, lassoL1_sdiff_sub (θ0 n) θ (hθ0 n)]
        have h0 : 0 ≤ lam n * Real.sqrt (lassoL1 (I n \ T n) θ) :=
          mul_nonneg (hlam n) (Real.sqrt_nonneg _)
        have := pow_le_pow_left₀ h0 hθJ.le 2
        rwa [mul_pow, Real.sq_sqrt (lassoL1_nonneg _ _)] at this
      exact lasso_modulus_core hG hb0 (sq_nonneg _) hκn hL hdd hc (hcn v) (Real.sqrt_nonneg _)
        hθd hpen
    · rw [indicator_of_notMem hω]
      exact zero_le

  case hφ =>
    refine Eventually.of_forall fun n t _ => le_of_eq ?_
    rw [Real.rpow_one]
    ring
  case hrate =>
    filter_upwards [hδκ, hδ] with n hn hδn
    have h2 : 0 ≤ (2 * dd + 1) * Real.sqrt n * δ n := by positivity
    have := mul_le_mul_of_nonneg_left hn h2
    nlinarith
  case hnear =>
    refine hmin.of_abs_le_mul zero_le_one fun n ω => ?_
    rw [one_mul, abs_of_nonneg (le_max_left _ _), abs_of_nonneg (le_max_left _ _)]
    refine max_le_max le_rfl (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hb := lassoCrit_basic (hTI n) (x n) (e n ω) (lam n) (θ0 n) (θh n ω) (hθ0 n)
    have hoff0 : lassoL1 (I n \ T n) (θ0 n) = 0 := by
      rw [← lassoL1_sdiff_sub (θ0 n) (θ0 n) (hθ0 n), sub_self, lassoL1_zero]
    simp only [hMn, hJ, sub_self, lassoCross_zero, lassoPredSq_zero, lassoL1_zero]
    rw [Real.sq_sqrt (lassoL1_nonneg _ (θh n ω)), Real.sq_sqrt (lassoL1_nonneg _ (θ0 n)), hoff0]
    linarith
  intro ε hε
  obtain ⟨R, hR⟩ := key ε hε
  refine ⟨R, hR.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  refine ⟨le_rfl, lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _), ?_⟩
  simp only [hJ0, mul_zero, add_zero]
  exact hω

/-- From the event form `P*(Rδₙ < max(Aₙ, Bₙ)) ≤ ε` to `Aₙ/δₙ = O*_P(1)` for `Aₙ ≥ 0`. -/
theorem boundedOuterProb_div_of_max_event {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {A B : ∀ n, Ω n → ℝ} (hA : ∀ n ω, 0 ≤ A n ω) {δ : ℕ → ℝ}
    (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (h : ∀ ε, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      μ n {ω | R * δ n < max (A n ω) (B n ω)} ≤ ENNReal.ofReal ε) :
    BoundedOuterProb μ fun n ω => A n ω / δ n := by
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨max R 0, (hR.and hδ).mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn.1⟩
  have hω' : max R 0 < A n ω / δ n := by
    simpa only [mem_ofPred_eq, abs_of_nonneg (div_nonneg (hA n ω) hn.2.le)] using hω
  rw [lt_div_iff₀ hn.2] at hω'
  show R * δ n < max (A n ω) (B n ω)
  have : R * δ n ≤ max R 0 * δ n := mul_le_mul_of_nonneg_right (le_max_left _ _) hn.2.le
  linarith [le_max_left (A n ω) (B n ω)]

/-- The `ℓ₁` step of p. 456: if `a ≤ κq + b/L`, `q ≤ Rδ` and `λ√b ≤ Rδ` (`λ, δ > 0`, `R ≥ 0`),
then `a + b ≤ (R + (1 + 1/L)R²)(κδ + δ²/λ²)`. -/
theorem lasso_l1_core {a b q κ L R δ lam : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hL : 0 < L)
    (hR : 0 ≤ R) (hδ : 0 < δ) (hlam : 0 < lam) (hab : a ≤ κ * q + b / L) (hq : q ≤ R * δ)
    (hpen : lam * Real.sqrt b ≤ R * δ) :
    a + b ≤ (R + (1 + 1 / L) * R ^ 2) * (κ * δ + δ ^ 2 / lam ^ 2) := by
  have hb' : b ≤ R ^ 2 * (δ ^ 2 / lam ^ 2) := by
    have h0 : 0 ≤ lam * Real.sqrt b := mul_nonneg hlam.le (Real.sqrt_nonneg _)
    have := pow_le_pow_left₀ h0 hpen 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hb] at this
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hL1 : 0 ≤ 1 / L := by positivity
  have h1 : κ * q ≤ R * (κ * δ) := by nlinarith
  have h2 : a + b ≤ R * (κ * δ) + (1 + 1 / L) * b := by
    have : b / L = 1 / L * b := by ring
    linarith
  have h3 : (1 + 1 / L) * b ≤ (1 + 1 / L) * R ^ 2 * (δ ^ 2 / lam ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb' (by positivity)
  have h4 : 0 ≤ κ * δ := by positivity
  have h5 : 0 ≤ δ ^ 2 / lam ^ 2 := by positivity
  have h6 : 0 ≤ (1 + 1 / L) * R ^ 2 := by positivity
  nlinarith [mul_nonneg h6 h4, mul_nonneg hR h5]

/-- **Lasso: prediction and `ℓ₁` rates** (§3.4.10, pp. 455–456). Under the hypotheses of
`lasso_rate_event` (see there for the setting and the generality relative to the book), and
`λₙ > 0` for large `n`:
* `‖Xₙ(θ̂ₙ − θₙ,₀)‖₂/√n = O*_P(δₙ)` (the book's prediction bound);
* `‖θ̂ₙ − θₙ,₀‖₁ = O*_P(κₙδₙ + δₙ²/λₙ²)` (the book's `ℓ₁` bound; with `δₙ = λₙ²κₙ` it is
  `O*_P(λₙ²κₙ²)`, and with the book's `κₙ` and `λₙ²` it is
  `O_P(√(log p) |S₀|/(ψ²(S₀)‖Xₙ‖))`).
The constant in the `ℓ₁` bound, `R + (1 + 1/L)R²`, is the library's own. -/
theorem lasso_rate {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (I T : ℕ → Finset ι) (hTI : ∀ n, T n ⊆ I n)
    (x : ∀ n, Fin n → ι → ℝ) (e : ∀ n, Ω n → Fin n → ℝ) (θ0 : ℕ → ι → ℝ)
    (hθ0 : ∀ n, ∀ j ∈ I n \ T n, θ0 n j = 0) (θh : ∀ n, Ω n → ι → ℝ) (lam κ δ : ℕ → ℝ)
    {L c dd : ℝ} (hL : 0 < L) (hdd : 0 ≤ dd) (hc : (2 * dd + 1) / L + 2 * dd ≤ c) (hc1 : c < 1)
    (hlam : ∀ n, 0 ≤ lam n) (hlampos : ∀ᶠ n in atTop, 0 < lam n) (hκ : ∀ᶠ n in atTop, 0 ≤ κ n)
    (hcomp : ∀ᶠ n in atTop, ∀ v : ι → ℝ, lassoL1 (I n \ T n) v ≤ L * lassoL1 (T n) v →
      lassoL1 (T n) v ≤ κ n * Real.sqrt (lassoPredSq (I n) (x n) v))
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδκ : ∀ᶠ n in atTop, lam n ^ 2 * κ n ≤ δ n)
    (hE : Tendsto (fun n => μ n (lassoEvent (I n) (x n) (e n) dd (lam n))ᶜ) atTop (𝓝 0))
    (hmin : BoundedOuterProb μ fun n ω => max 0
      ((lassoCrit (I n) (x n) (fun i => lassoLin (I n) (θ0 n) (x n i) + e n ω i) (lam n)
          (θh n ω) -
        lassoCrit (I n) (x n) (fun i => lassoLin (I n) (θ0 n) (x n i) + e n ω i) (lam n)
          (θ0 n)) / δ n ^ 2)) :
    BoundedOuterProb μ (fun n ω => Real.sqrt (lassoPredSq (I n) (x n) (θh n ω - θ0 n)) / δ n) ∧
      BoundedOuterProb μ (fun n ω => lassoL1 (I n) (θh n ω - θ0 n) /
        (κ n * δ n + δ n ^ 2 / lam n ^ 2)) := by
  have hev := lasso_rate_event μ I T hTI x e θ0 hθ0 θh lam κ δ hL hdd hc hc1 hlam hκ hcomp hδ
    hδκ hE hmin
  refine ⟨boundedOuterProb_div_of_max_event (fun _ _ => Real.sqrt_nonneg _) hδ hev, ?_⟩
  intro ε hε
  obtain ⟨R, hR⟩ := hev ε hε
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  refine ⟨R' + (1 + 1 / L) * R' ^ 2, (hR.and (hδ.and (hlampos.and (hκ.and hcomp)))).mono
    fun n hn => le_trans (measure_mono fun ω hω => ?_) hn.1⟩
  obtain ⟨-, hδn, hlamn, hκn, hcn⟩ := hn
  show R * δ n < max _ _
  by_contra hle
  push Not at hle
  set v := θh n ω - θ0 n with hv
  have hle' : max (Real.sqrt (lassoPredSq (I n) (x n) v))
      (lam n * Real.sqrt (lassoL1 (I n \ T n) (θh n ω))) ≤ R' * δ n :=
    hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδn.le)
  have hoff : lassoL1 (I n \ T n) v = lassoL1 (I n \ T n) (θh n ω) :=
    lassoL1_sdiff_sub (θ0 n) (θh n ω) (hθ0 n)
  have hab := le_compat_add (lassoL1_nonneg _ v) hκn (Real.sqrt_nonneg _) hL (hcn v)
  have hcore := lasso_l1_core (lassoL1_nonneg _ v) hκn hL hR'0 hδn hlamn hab
    ((le_max_left _ _).trans hle') (by rw [hoff]; exact (le_max_right _ _).trans hle')
  have hden : 0 < κ n * δ n + δ n ^ 2 / lam n ^ 2 := by
    have : 0 < δ n ^ 2 / lam n ^ 2 := by positivity
    nlinarith [mul_nonneg hκn hδn.le]
  have hX : lassoL1 (I n) v / (κ n * δ n + δ n ^ 2 / lam n ^ 2) ≤
      R' + (1 + 1 / L) * R' ^ 2 := by
    rw [div_le_iff₀ hden, lassoL1_split (hTI n)]
    exact hcore
  have hω' := hω
  simp only [mem_ofPred_eq] at hω'
  rw [abs_of_nonneg (div_nonneg (lassoL1_nonneg _ _) hden.le)] at hω'
  linarith

end Lasso

/-! ### §3.4.11: Tsybakov's margin condition -/

section Margin

variable {X : Type*} [MeasurableSpace X]

/-- The elementary step of the proof of Lemma 3.4.22 (p. 458): for `g ≥ 0` and `t ≥ 0`,
`∫_A g dQ ≥ t (Q(A) − Q(g < t))`. In classification `g = |2η − 1|`, `A = {θ ≠ θ₀}`, and
`∫_A g dQ = P(m_θ − m_θ₀)`. -/
theorem margin_setIntegral_ge (Q : Measure X) [IsFiniteMeasure Q] {g : X → ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {A : Set X} (hA : MeasurableSet A)
    (hint : IntegrableOn g A Q) {t : ℝ} (ht : 0 ≤ t) :
    t * (Q.real A - Q.real {x | g x < t}) ≤ ∫ x in A, g x ∂Q := by
  have hmeas : MeasurableSet (A ∩ {x | t ≤ g x}) := hA.inter (measurableSet_le measurable_const hg)
  have hsub : A ⊆ (A ∩ {x | t ≤ g x}) ∪ {x | g x < t} := by
    intro x hx
    by_cases h : t ≤ g x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (not_le.1 h)
  have h1 : Q.real A ≤ Q.real (A ∩ {x | t ≤ g x}) + Q.real {x | g x < t} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h2 : t * Q.real (A ∩ {x | t ≤ g x}) ≤ ∫ x in A ∩ {x | t ≤ g x}, g x ∂Q :=
    setIntegral_ge_of_const_le_real hmeas (measure_ne_top _ _) (fun x hx => hx.2)
      (hint.mono_set inter_subset_left)
  have h3 : ∫ x in A ∩ {x | t ≤ g x}, g x ∂Q ≤ ∫ x in A, g x ∂Q :=
    setIntegral_mono_set hint (Eventually.of_forall fun x => hg0 x)
      (Eventually.of_forall inter_subset_left)
  nlinarith

/-- **Lemma 3.4.22** (Tsybakov's condition; p. 458), in the form used for rates. Let `g ≥ 0`
be measurable with `Q(g < t) ≤ K t^κ` for all `t > 0` (`K, κ > 0`). Then for every measurable
`A` (with `g` integrable on `A`)
`(Q(A)/(2K))^{1/κ} Q(A)/2 ≤ ∫_A g dQ`, that is `∫_A g dQ ≥ (2K)^{−1/κ} Q(A)^{1+1/κ}/2`.

Specialization: in classification `g = |2η − 1|`, `A = {θ ≠ θ₀}`, `Q` the law of `X`; then
`∫_A g dQ = P(m_θ − m_θ₀)` and `Q(A) = ‖m_θ − m_θ₀‖_{P,1}` (proof on p. 458), and the book's
`P(|η − 1/2| < t) ≤ C t^κ` is `Q(g < t) ≤ K t^κ` with `K = C 2^{−κ}`, which gives
`P(m_θ − m_θ₀) ≥ (2C)^{−1/κ} ‖m_θ − m_θ₀‖_{P,1}^{1+1/κ}`. The book states the constant
`C^{−1/κ}`; for `κ < 1` that constant can fail: with `κ = 1/2`, `C = √2` and `g = U²`, `U`
uniform on `[0, 1]` under `Q` (so `Q(|η − 1/2| < t) = min(√(2t), 1) ≤ √2 t^{1/2}`), the set
`A = {g < s₀}` has `∫_A g dQ = Q(A)³/3 < Q(A)³/2 = C^{−1/κ} Q(A)^{1+1/κ}` (a computation not
formalized here). The sharp constant is `(2κ/(κ+1)) C^{−1/κ}`, so the book's constant holds
exactly when `κ ≥ 1`. The book's proof yields a constant of the same form, not `C^{−1/κ}`. The
constant here is the library's own (any constant suffices for Theorem 3.4.23). The condition is
stated directly on `g`, so no conditional probabilities are needed. -/
theorem tsybakov_setIntegral_ge (Q : Measure X) [IsFiniteMeasure Q] {g : X → ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hT : ∀ t, 0 < t → Q.real {x | g x < t} ≤ K * t ^ κ) {A : Set X} (hA : MeasurableSet A)
    (hint : IntegrableOn g A Q) :
    (Q.real A / (2 * K)) ^ (1 / κ) * Q.real A / 2 ≤ ∫ x in A, g x ∂Q := by
  set q := Q.real A with hq
  have hq0 : 0 ≤ q := measureReal_nonneg
  rcases hq0.lt_or_eq with hqpos | hq0'
  · set t := (q / (2 * K)) ^ (1 / κ) with ht
    have htpos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have htκ : t ^ κ = q / (2 * K) := by
      rw [ht, ← Real.rpow_mul (by positivity), one_div_mul_cancel hκ.ne', Real.rpow_one]
    have hmar := margin_setIntegral_ge Q hg hg0 hA hint htpos.le
    have hTt := hT t htpos
    rw [htκ] at hTt
    have : K * (q / (2 * K)) = q / 2 := by field_simp
    rw [this] at hTt
    have h2 : t * (q / 2) ≤ t * (q - Q.real {x | g x < t}) :=
      mul_le_mul_of_nonneg_left (by linarith) htpos.le
    calc t * q / 2 = t * (q / 2) := by ring
      _ ≤ _ := h2.trans hmar
  · rw [← hq0']
    simp only [zero_div, mul_zero]
    exact setIntegral_nonneg hA fun x _ => hg0 x

/-- Lemma 3.4.22 inverted (the step "`d(θ, θ₀) ≤ δ` implies `‖m_θ − m_θ₀‖_{P,2} ≤ δ^{κ/(κ+1)}`"
in the proof of Theorem 3.4.23, p. 459): under Tsybakov's condition,
`Q(A) ≤ (2 (2K)^{1/κ} ∫_A g dQ)^{κ/(κ+1)}`. -/
theorem tsybakov_measureReal_le (Q : Measure X) [IsFiniteMeasure Q] {g : X → ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hT : ∀ t, 0 < t → Q.real {x | g x < t} ≤ K * t ^ κ) {A : Set X} (hA : MeasurableSet A)
    (hint : IntegrableOn g A Q) :
    Q.real A ≤ (2 * (2 * K) ^ (1 / κ) * ∫ x in A, g x ∂Q) ^ (κ / (κ + 1)) := by
  have h := tsybakov_setIntegral_ge Q hg hg0 hK hκ hT hA hint
  set q := Q.real A with hq
  have hq0 : 0 ≤ q := measureReal_nonneg
  have h2K : 0 < (2 * K) ^ (1 / κ) := Real.rpow_pos_of_pos (by positivity) _
  -- `2 (2K)^{1/κ} · (q/(2K))^{1/κ} q / 2 = q^{1/κ} q = q^{(κ+1)/κ}`
  have hid : 2 * (2 * K) ^ (1 / κ) * ((q / (2 * K)) ^ (1 / κ) * q / 2) =
      q ^ ((κ + 1) / κ) := by
    rw [Real.div_rpow hq0 (by positivity)]
    have : (κ + 1) / κ = 1 / κ + 1 := by field_simp; ring
    rw [this, Real.rpow_add' hq0 (by positivity), Real.rpow_one]
    field_simp
  have hmono : q ^ ((κ + 1) / κ) ≤ 2 * (2 * K) ^ (1 / κ) * ∫ x in A, g x ∂Q := by
    rw [← hid]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hexp : 0 ≤ κ / (κ + 1) := by positivity
  calc q = (q ^ ((κ + 1) / κ)) ^ (κ / (κ + 1)) := by
        rw [← Real.rpow_mul hq0]
        have : (κ + 1) / κ * (κ / (κ + 1)) = 1 := by field_simp
        rw [this, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hmono hexp

end Margin

/-! ### Theorem 3.4.1 under bracketing with a nonlinear radius -/

section Radius

variable {Θ : Type*}

/-- The scaling step for the bracketing modulus `φ(δ) = 80 ψ(δ)(1 + ψ(δ)/(ρ(δ)²√n))` when
`ψ(tδ) ≤ t^β ψ(δ)` and `ρ(tδ) ≥ t^γ ρ(δ)`: `φ(tδ) ≤ t^{max(β, 2β − 2γ)} φ(δ)`. -/
theorem bracketing_modulus_scaling {p p' r r' s t β γ : ℝ} (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (hr : 0 < r) (hs : 0 < s) (ht : 1 < t) (hpp : p' ≤ t ^ β * p) (hrr : t ^ γ * r ≤ r') :
    80 * p' * (1 + p' / (r' ^ 2 * s)) ≤
      t ^ max β (2 * β - 2 * γ) * (80 * p * (1 + p / (r ^ 2 * s))) := by
  have ht0 : 0 < t := by linarith
  set α := max β (2 * β - 2 * γ)
  set T := t ^ β with hT
  have hTpos : 0 < T := Real.rpow_pos_of_pos ht0 _
  have hγpos : 0 < t ^ γ := Real.rpow_pos_of_pos ht0 _
  have hTα : T ≤ t ^ α := Real.rpow_le_rpow_of_exponent_le ht.le (le_max_left _ _)
  have hT2 : T ^ 2 / (t ^ γ) ^ 2 ≤ t ^ α := by
    have : T ^ 2 / (t ^ γ) ^ 2 = t ^ (2 * β - 2 * γ) := by
      rw [hT, ← div_pow, ← Real.rpow_sub ht0, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1; push_cast; ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le ht.le (le_max_right _ _)
  have hD : 0 < r ^ 2 * s := by positivity
  have hr' : 0 < r' := lt_of_lt_of_le (mul_pos hγpos hr) hrr
  have hD' : (t ^ γ) ^ 2 * (r ^ 2 * s) ≤ r' ^ 2 * s := by
    have : (t ^ γ * r) ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ (by positivity) hrr 2
    nlinarith
  have hsq : p' ^ 2 ≤ T ^ 2 * p ^ 2 := by
    have := mul_le_mul hpp hpp hp' (by positivity); nlinarith
  have key : p' ^ 2 / (r' ^ 2 * s) ≤ t ^ α * (p ^ 2 / (r ^ 2 * s)) := by
    calc p' ^ 2 / (r' ^ 2 * s) ≤ T ^ 2 * p ^ 2 / ((t ^ γ) ^ 2 * (r ^ 2 * s)) :=
          div_le_div₀ (by positivity) hsq (by positivity) hD'
      _ = T ^ 2 / (t ^ γ) ^ 2 * (p ^ 2 / (r ^ 2 * s)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hT2 (by positivity)
  have e1 : 80 * p' * (1 + p' / (r' ^ 2 * s)) = 80 * p' + 80 * (p' ^ 2 / (r' ^ 2 * s)) := by
    ring
  have e2 : t ^ α * (80 * p * (1 + p / (r ^ 2 * s))) =
      80 * (t ^ α * p) + 80 * (t ^ α * (p ^ 2 / (r ^ 2 * s))) := by ring
  rw [e1, e2]
  have : p' ≤ t ^ α * p := hpp.trans (mul_le_mul_of_nonneg_right hTα hp)
  linarith

/-- **Theorem 3.4.1 under a bracketing entropy bound, with a nonlinear radius** (§3.4.2,
pp. 432–433, in the form used in the proof of Theorem 3.4.23, p. 459). This generalizes
`boundedOuterProb_sieve_rate_bracketing`, whose radius is linear (`K_B δ`): here
`dₙ(θ) < δ` (`δ > δₙ`) need only imply `‖m_{n,θ} − m_{n,θₙ,₀}‖_{P,B} ≤ ρₙ(δ)` for a radius `ρₙ`
with `ρₙ(tδₙ) ≥ t^γ ρₙ(δₙ)` (`t > 1`, any real `γ`). If
`J̃_[](ρₙ(δ), 𝓜ₙ,δ, ‖·‖_{P,B}) ≤ ψₙ(δ)` for `δ > δₙ`, `ψₙ(tδₙ) ≤ t^β ψₙ(δₙ)` with `β < 2` and
`β < 1 + γ`, `ψₙ(δₙ) ≤ C₀√n δₙ²` and `ψₙ(δₙ) ≤ C₁ ρₙ(δₙ)²√n`, together with the drift,
discrepancy and near-maximization conditions of Theorem 3.4.1, then `dₙ(θ̂ₙ, θₙ,₀) = O*_P(δₙ)`.

The modulus is `φₙ(δ) = 80 ψₙ(δ)(1 + ψₙ(δ)/(ρₙ(δ)²√n))` (the package's Theorem 2.14.18′), the
scaling exponent `α = max(β, 2β − 2γ) < 2` and the rate constant `80 C₀ (1 + C₁)`; these
constants are the library's own. With `ρₙ(δ) = K_B δ` (`γ = 1`) and `C₁ = C₀/K_B²` this is
`boundedOuterProb_sieve_rate_bracketing`. -/
theorem boundedOuterProb_sieve_rate_bracketing_radius {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hind : ProbabilityTheory.iIndepFun X Pr) (hlaw : ∀ i, Pr.map (X i) = P)
    (m : ℕ → Θ → 𝒳 → ℝ) (S : ℕ → Set Θ) (θ0 θ1 : ℕ → Θ)
    (hint : ∀ᶠ n in atTop, (∀ θ ∈ S n, Integrable (m n θ) P) ∧ Integrable (m n (θ0 n)) P)
    (θh : ℕ → Ω → Θ) (hθh : ∀ n ω, θh n ω ∈ S n) (d : ℕ → Θ → ℝ)
    (hd : ∀ n θ, 0 ≤ d n θ) (δbar δ : ℕ → ℝ) (ψ ρ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ')
    {β γ C₀ C₁ : ℝ} (hβ : β < 2) (hβγ : β < 1 + γ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hρ : ∀ᶠ n in atTop, ∀ δ', δ n ≤ δ' → 0 < ρ n δ')
    (hB : ∀ᶠ n in atTop, ∀ θ ∈ S n, Measurable (fun z => m n θ z - m n (θ0 n) z) ∧
      ∀ δ', δ n < δ' → d n θ < δ' →
        bernsteinFun P (fun z => m n θ z - m n (θ0 n) z) ≤ ENNReal.ofReal (ρ n δ'))
    (hbr : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → bBracketingIntegral P (ρ n δ')
      ((fun θ z => m n θ z - m n (θ0 n) z) '' {θ | θ ∈ S n ∧ d n θ < δ'}) ≤
        ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hρs : ∀ᶠ n in atTop, ∀ t, 1 < t → t ^ γ * ρ n (δ n) ≤ ρ n (t * δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hrate' : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₁ * ρ n (δ n) ^ 2 * Real.sqrt n)
    (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hδbar : ∀ᶠ n in atTop, δbar n ≤ δ n)
    (hdrift : ∀ᶠ n in atTop, ∀ θ ∈ S n, δbar n < d n θ →
      ∫ z, m n θ z ∂P - ∫ z, m n (θ0 n) z ∂P ≤ -d n θ ^ 2)
    (hdisc : ∀ᶠ n in atTop, ∫ z, m n (θ0 n) z ∂P - ∫ z, m n (θ1 n) z ∂P ≤ δ n ^ 2)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, m n (θ1 n) (X i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, m n (θh n ω) (X i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω => d n (θh n ω) / δ n := by
  refine boundedOuterProb_sieve_rate (fun _ => Pr) S θ0 θ1 θh hθh
    (fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω)) (fun n _ θ => ∫ z, m n θ z ∂P)
    (fun n ω θ => d n θ) (fun n _ θ => hd n θ) δbar δ (fun n => Real.sqrt n)
    (fun n δ' => 80 * ψ n δ' * (1 + ψ n δ' / (ρ n δ' ^ 2 * Real.sqrt n)))
    (α := max β (2 * β - 2 * γ)) (max_lt hβ (by linarith))
    (C := 80 * C₀ * (1 + C₁)) (by positivity) h1 hδ ?_ hδbar (hdrift.mono fun n h _ => h)
    (hdisc.mono fun n h _ => h) ?_ ?_ ?_ hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [hbr, hδ, hB, hint, hρ, eventually_ge_atTop 1] with n hbn hδn hBn hin hρn hn
    intro δ' hδ'
    have hn0 : 0 < n := hn
    have hρ' : 0 < ρ n δ' := hρn δ' hδ'.le
    set F := (fun θ z => m n θ z - m n (θ0 n) z) '' {θ | θ ∈ S n ∧ d n θ < δ'} with hF
    have hset : {θ | θ ∈ S n ∧ d n θ < δ' ∧ (0 : ℝ) * (fun _ : Θ => (0 : ℝ)) θ < δ'} =
        {θ | θ ∈ S n ∧ d n θ < δ'} := by
      ext θ; simp [hδn.trans hδ']
    have hFB : ∀ f ∈ F, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal (ρ n δ') := by
      rintro f ⟨θ, ⟨hθS, hθd⟩, rfl⟩
      exact ⟨(hBn θ hθS).1, (hBn θ hθS).2 δ' hδ' hθd⟩
    calc outerLIntegral Pr (fun ω => ENNReal.ofReal (Real.sqrt n) *
          penLocSup (S n) (d n) (fun _ => 0) 0
          (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω) - ∫ z, m n θ z ∂P) (θ0 n) δ')
        ≤ outerLIntegral Pr (fun ω => empProcSup P F fun i : Fin n => X i ω) := by
          refine outerLIntegral_mono fun ω => ?_
          have := ofReal_sqrt_mul_penLocSup_le P (m n) (S n) hin.1 (d n) (fun _ => 0) 0 (θ0 n)
            hin.2 (fun i : Fin n => X i ω) δ'
          rwa [hset] at this
      _ ≤ ((80 : NNReal) : ℝ≥0∞) * bBracketingIntegral P (ρ n δ') F *
            (1 + bBracketingIntegral P (ρ n δ') F /
              ENNReal.ofReal (ρ n δ' ^ 2 * Real.sqrt n)) :=
          outerLIntegral_sample_empProcSup_le hX hind hlaw F hn0 hρ' hFB
      _ ≤ _ := bracketing_bound_le_ofReal (hψ0 n δ')
            (by have := Real.sqrt_pos.2 (show (0 : ℝ) < n by exact_mod_cast hn0); positivity)
            (hbn δ' hδ')
  · filter_upwards [hψ, hρs, hρ, hδ, eventually_ge_atTop 1] with n hψn hρsn hρn hδn hn
    intro t ht
    exact bracketing_modulus_scaling (hψ0 n _) (hψ0 n _) (hρn _ le_rfl)
      (Real.sqrt_pos.2 (by exact_mod_cast hn)) ht (hψn t ht) (hρsn t ht)
  · filter_upwards [hrate, hrate', hρ, eventually_ge_atTop 1] with n hrn hrn' hρn hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hD : 0 < ρ n (δ n) ^ 2 * Real.sqrt n := by
      have := hρn (δ n) le_rfl; positivity
    have hp := hψ0 n (δ n)
    have h1 : ψ n (δ n) / (ρ n (δ n) ^ 2 * Real.sqrt n) ≤ C₁ := by
      rw [div_le_iff₀ hD]; linarith
    have h2 : 80 * ψ n (δ n) * (1 + ψ n (δ n) / (ρ n (δ n) ^ 2 * Real.sqrt n)) ≤
        80 * ψ n (δ n) * (1 + C₁) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 80 * ψ n (δ n) * (1 + C₁) ≤ 80 * (C₀ * Real.sqrt n * δ n ^ 2) * (1 + C₁) := by
      gcongr
    nlinarith

end Radius

/-! ### §3.4.11: classification, Theorem 3.4.23 -/

section Classification

variable {X : Type*} [MeasurableSpace X]

/-- The zero-one loss `m_θ(x, y) = 1_{y ≠ θ(x)}` of a classifier `θ : X → {−1, 1}` (p. 457); the
labels `{−1, 1}` are encoded as `Bool` (`true` for `1`), the library's own encoding. -/
noncomputable def zeroOneLoss (θ : X → Bool) (z : X × Bool) : ℝ := if z.2 = θ z.1 then 0 else 1

theorem measurable_zeroOneLoss {θ : X → Bool} (hθ : Measurable θ) :
    Measurable (zeroOneLoss θ) :=
  Measurable.ite (measurableSet_eq_fun measurable_snd (hθ.comp measurable_fst))
    measurable_const measurable_const

omit [MeasurableSpace X] in
theorem abs_zeroOneLoss_le (θ : X → Bool) (z : X × Bool) : |zeroOneLoss θ z| ≤ 1 := by
  unfold zeroOneLoss; split_ifs <;> norm_num

omit [MeasurableSpace X] in
/-- `|m_θ − m_θ₀| = 1_{θ ≠ θ₀}` (p. 458). -/
theorem abs_zeroOneLoss_sub (θ θ0 : X → Bool) (z : X × Bool) :
    |zeroOneLoss θ z - zeroOneLoss θ0 z| = if θ z.1 = θ0 z.1 then 0 else 1 := by
  unfold zeroOneLoss
  rcases z with ⟨x, y⟩
  simp only
  cases y <;> cases θ x <;> cases θ0 x <;> norm_num

/-- The Bernstein "norm" of `m_θ − m_θ₀` is at most `(2 Q(θ ≠ θ₀))^{1/2}`, `Q` the law of `X`
(the library's constant: `2(e − 2) ≤ 2`). -/
theorem bernsteinFun_zeroOneLoss_le (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    {θ θ0 : X → Bool} (hθ : Measurable θ) (hθ0 : Measurable θ0) :
    bernsteinFun P (fun z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) ≤
      ENNReal.ofReal (Real.sqrt (2 * (P.map Prod.fst).real {x | θ x ≠ θ0 x})) := by
  set A := {x | θ x ≠ θ0 x} with hA
  have hAm : MeasurableSet A := (measurableSet_eq_fun hθ hθ0).compl
  rw [bernsteinFun_le_ofReal_iff _ _ (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  have hpt : ∀ z : X × Bool, ENNReal.ofReal (bernsteinKernel 1
      (-zeroOneLoss θ z - -zeroOneLoss θ0 z)) ≤
      (Prod.fst ⁻¹' A).indicator (fun _ => ENNReal.ofReal 2) z := by
    intro z
    have habs : |1 * (-zeroOneLoss θ z - -zeroOneLoss θ0 z)| =
        if θ z.1 = θ0 z.1 then 0 else 1 := by
      rw [one_mul, show -zeroOneLoss θ z - -zeroOneLoss θ0 z =
        -(zeroOneLoss θ z - zeroOneLoss θ0 z) by ring, abs_neg, abs_zeroOneLoss_sub]
    unfold bernsteinKernel
    rw [habs]
    by_cases h : θ z.1 = θ0 z.1
    · simp only [h, ite_true]
      rw [indicator_of_notMem (by simpa [hA] using h)]
      simp
    · simp only [h, ite_false]
      rw [indicator_of_mem (by simpa [hA] using h)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
  calc bernsteinFunSq P (fun z => -zeroOneLoss θ z - -zeroOneLoss θ0 z)
      ≤ ∫⁻ z, (Prod.fst ⁻¹' A).indicator (fun _ => ENNReal.ofReal 2) z ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal 2 * P (Prod.fst ⁻¹' A) :=
        lintegral_indicator_const (measurable_fst hAm) _
    _ = ENNReal.ofReal (2 * (P.map Prod.fst).real A) := by
        rw [ENNReal.ofReal_mul (by norm_num), ofReal_measureReal,
          Measure.map_apply measurable_fst hAm]

/-- **Theorem 3.4.23** (rate of convergence, classification; p. 459), bracketing version, as a
corollary of Theorem 3.4.1 through `boundedOuterProb_sieve_rate_bracketing_radius` and
Lemma 3.4.22 (`tsybakov_measureReal_le`).

Setting: i.i.d. `(Xᵢ, Yᵢ)` with law `P` on `X × {−1, 1}`, `Q` the law of `X`; a model `S` of
measurable classifiers containing `θ₀`; `θ̂ₙ ∈ S` nearly minimizing the empirical risk,
`ℙₙ m_{θ̂ₙ} ≤ ℙₙ m_{θ₀} + O*_P(δₙ²)`. The margin enters through a measurable `g ≥ 0` (in the
book `g = |2η − 1|`, `η(x) = P(Y = 1 | X = x)`) with
* `P(m_θ − m_θ₀) = ∫_{θ ≠ θ₀} g dQ` for `θ ∈ S` (`hexcess`; this is the identity in the proof
  of Lemma 3.4.22 when `θ₀` is the Bayes classifier, taken here as a hypothesis so that no
  conditional distributions are needed), and
* Tsybakov's condition `Q(g < t) ≤ K t^κ`, `t > 0` (the book's `P(|η − 1/2| ≤ t) ≤ C t^κ`
  gives it with `K = C 2^{−κ}`).
With `γ = κ/(κ + 1)` and `ρ(δ) = (2 (c_K δ²)^γ)^{1/2}`, `c_K = 2 (2K)^{1/κ}`, suppose that
for `δ > δₙ` the Bernstein bracketing integral `J̃_[](ρ(δ), 𝓜_δ, ‖·‖_{P,B}) ≤ ψₙ(δ)`, where
`𝓜_δ = {m_θ₀ − m_θ : θ ∈ S, P(m_θ − m_θ₀) < δ²}`, that `ψₙ(tδₙ) ≤ t^β ψₙ(δₙ)` (`t > 1`,
`β < 2`, `β < 1 + γ`), `ψₙ(δₙ) ≤ C₀ √n δₙ²` and `0 < δₙ ≤ 1`, for large `n`. Then the excess
risk satisfies `P(m_θ̂ₙ − m_θ₀)^{1/2} = O*_P(δₙ)`, i.e. `P(m_θ̂ₙ − m_θ₀) = O*_P(δₙ²)`.

Relation to the book: the book's rate condition `J(δₙ^{κ/(κ+1)}) ≲ √n δₙ²` is
`ψₙ(δₙ) ≤ C₀ √n δₙ²` with `ψₙ(δ)` a bound for the bracketing integral at radius `≍ δ^γ`;
the bound `ψₙ` is a hypothesis here; the version with `L₂(P)` brackets of the classifiers is
`classification_rate_l2Bracketing` (`ClassificationBrackets.lean`), and the uniform-entropy
version (Theorem 2.14.2) is `classification_rate_uniformEntropy`. The book's `δₙ → 0` is
weakened to `δₙ ≤ 1`, and `θ̂ₙ` need only nearly minimize the empirical risk. The second
assertion `‖θ̂ − θ₀‖_{P,1} = O_P(δₙ^{2κ/(1+κ)})` is
`classification_disagreement_rate`. -/
theorem classification_rate {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {P : Measure (X × Bool)} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i)) (hind : ProbabilityTheory.iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = P) (S : Set (X → Bool)) (hSm : ∀ θ ∈ S, Measurable θ)
    (θ0 : X → Bool) (hθ0 : θ0 ∈ S) (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S)
    (g : X → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g (P.map Prod.fst))
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hT : ∀ t, 0 < t → (P.map Prod.fst).real {x | g x < t} ≤ K * t ^ κ)
    (hexcess : ∀ θ ∈ S, ∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P =
      ∫ x in {x | θ x ≠ θ0 x}, g x ∂(P.map Prod.fst))
    (δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ') {β C₀ : ℝ} (hβ : β < 2)
    (hβγ : β < 1 + κ / (κ + 1)) (hC₀ : 0 ≤ C₀)
    (hbr : ∀ᶠ n in atTop, ∀ δ', δ n < δ' →
      bBracketingIntegral P (Real.sqrt (2 * (2 * (2 * K) ^ (1 / κ) * δ' ^ 2) ^ (κ / (κ + 1))))
        ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) ''
          {θ | θ ∈ S ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P) < δ'}) ≤
        ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ1 : ∀ᶠ n in atTop, δ n ≤ 1)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss θ0 (Z i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂P - ∫ z, zeroOneLoss θ0 z ∂P) / δ n := by
  set Q := P.map Prod.fst with hQ
  set γ := κ / (κ + 1) with hγ
  set cK := 2 * (2 * K) ^ (1 / κ) with hcK
  have hcK0 : 0 < cK := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := by rw [hγ, div_le_one (by linarith)]; linarith
  set ρ : ℕ → ℝ → ℝ := fun _ δ' => Real.sqrt (2 * (cK * δ' ^ 2) ^ γ) with hρ
  set E : (X → Bool) → ℝ := fun θ => ∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P
    with hE
  have hE0 : ∀ θ ∈ S, 0 ≤ E θ := fun θ hθ => by
    simp only [hE]; rw [hexcess θ hθ]; exact setIntegral_nonneg
      (measurableSet_eq_fun (hSm θ hθ) (hSm θ0 hθ0)).compl fun x _ => hg0 x
  have hint : ∀ θ ∈ S, Integrable (fun z => -zeroOneLoss θ z) P := fun θ hθ =>
    (Integrable.of_bound (measurable_zeroOneLoss (hSm θ hθ)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_zeroOneLoss_le θ z)).neg
  refine boundedOuterProb_sieve_rate_bracketing_radius hZ hind hlaw
    (fun _ θ z => -zeroOneLoss θ z) (fun _ => S) (fun _ => θ0) (fun _ => θ0)
    (Eventually.of_forall fun _ => ⟨hint, hint θ0 hθ0⟩) θh hθh (fun _ θ => Real.sqrt (E θ))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ => -1) δ ψ ρ hψ0 (γ := γ)
    (C₁ := C₀ / (2 * cK ^ γ)) hβ hβγ hC₀ (by positivity) ?hρ ?hB hbr hψ ?hρs hrate ?hrate'
    (Eventually.of_forall fun _ => hθ0) hδ ?hδbar ?hdrift ?hdisc ?hnear
  case hρ =>
    filter_upwards [hδ] with n hδn δ' hδ'
    have : 0 < δ' := hδn.trans_le hδ'
    exact Real.sqrt_pos.2 (by positivity)
  case hB =>
    refine Eventually.of_forall fun n θ hθ => ⟨?_, fun δ' _ hd => ?_⟩
    · exact ((measurable_zeroOneLoss (hSm θ hθ)).neg).sub
        (measurable_zeroOneLoss (hSm θ0 hθ0)).neg
    · refine (bernsteinFun_zeroOneLoss_le P (hSm θ hθ) (hSm θ0 hθ0)).trans
        (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
      have hEθ := hE0 θ hθ
      have hEd : E θ ≤ δ' ^ 2 := by
        have h0 : 0 ≤ Real.sqrt (E θ) := Real.sqrt_nonneg _
        have := pow_le_pow_left₀ h0 hd.le 2
        rwa [Real.sq_sqrt hEθ] at this
      have hmeas := tsybakov_measureReal_le Q hg hg0 hK hκ hT (A := {x | θ x ≠ θ0 x})
        (measurableSet_eq_fun (hSm θ hθ) (hSm θ0 hθ0)).compl hgi.integrableOn
      have hEq : E θ = ∫ x in {x | θ x ≠ θ0 x}, g x ∂Q := hexcess θ hθ
      rw [← hEq] at hmeas
      have : (cK * E θ) ^ γ ≤ (cK * δ' ^ 2) ^ γ :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hEd hcK0.le) hγ0
      linarith
  case hρs =>
    refine Eventually.of_forall fun n t ht => le_of_eq ?_
    have ht0 : 0 < t := by linarith
    simp only [hρ]
    have h1 : cK * (t * δ n) ^ 2 = t ^ 2 * (cK * δ n ^ 2) := by ring
    rw [h1, Real.mul_rpow (x := t ^ 2) (by positivity) (by positivity)]
    have h2 : (t ^ 2) ^ γ = (t ^ γ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
        ← Real.rpow_mul ht0.le, mul_comm]
    rw [h2, show 2 * ((t ^ γ) ^ 2 * (cK * δ n ^ 2) ^ γ) = (t ^ γ) ^ 2 * (2 * (cK * δ n ^ 2) ^ γ)
      by ring, Real.sqrt_mul (x := (t ^ γ) ^ 2) (by positivity), Real.sqrt_sq (by positivity)]
  case hrate' =>
    filter_upwards [hrate, hδ, hδ1] with n hrn hδn hδ1n
    simp only [hρ]
    rw [Real.sq_sqrt (by positivity), Real.mul_rpow hcK0.le (by positivity)]
    have hδ2 : δ n ^ 2 ≤ (δ n ^ 2) ^ γ := by
      have h := Real.rpow_le_rpow_of_exponent_ge (x := δ n ^ 2) (by positivity)
        (by nlinarith) hγ1
      rwa [Real.rpow_one] at h
    have hcγ : 0 < cK ^ γ := Real.rpow_pos_of_pos hcK0 _
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have : C₀ / (2 * cK ^ γ) * (2 * (cK ^ γ * (δ n ^ 2) ^ γ)) * Real.sqrt n =
        C₀ * Real.sqrt n * (δ n ^ 2) ^ γ := by
      field_simp
    rw [this]
    calc ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2 := hrn
      _ ≤ _ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
  case hδbar =>
    filter_upwards [hδ] with n hn
    linarith
  case hdrift =>
    refine Eventually.of_forall fun n θ hθ _ => le_of_eq ?_
    rw [Real.sq_sqrt (hE0 θ hθ), integral_neg, integral_neg]
    simp only [hE]
    ring
  case hdisc =>
    exact hδ.mono fun n _ => by simp only [sub_self]; positivity
  case hnear =>
    refine hnear.of_abs_le_mul zero_le_one fun n ω => le_of_eq ?_
    rw [one_mul]
    congr 3
    simp only [Finset.sum_neg_distrib]
    ring

/-- **Theorem 3.4.23, second assertion** (p. 459): from the excess-risk rate
`P(m_θ̂ₙ − m_θ₀)^{1/2} = O*_P(δₙ)` (`classification_rate`) and Tsybakov's condition,
`‖θ̂ₙ − θ₀‖_{P,1}/2 = Q(θ̂ₙ ≠ θ₀) = O*_P(δₙ^{2κ/(κ+1)})`, in the form
`Q(θ̂ₙ ≠ θ₀)/(δₙ²)^{κ/(κ+1)} = O*_P(1)`. Only the excess-risk identity, Tsybakov's condition
and the rate are used (no independence or entropy condition). -/
theorem classification_disagreement_rate {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] (S : Set (X → Bool))
    (hSm : ∀ θ ∈ S, Measurable θ) (θ0 : X → Bool) (hθ0 : θ0 ∈ S) (θh : ℕ → Ω → X → Bool)
    (hθh : ∀ n ω, θh n ω ∈ S) (g : X → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (P.map Prod.fst)) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hT : ∀ t, 0 < t → (P.map Prod.fst).real {x | g x < t} ≤ K * t ^ κ)
    (hexcess : ∀ θ ∈ S, ∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P =
      ∫ x in {x | θ x ≠ θ0 x}, g x ∂(P.map Prod.fst))
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hrate : BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂P - ∫ z, zeroOneLoss θ0 z ∂P) / δ n) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      (P.map Prod.fst).real {x | θh n ω x ≠ θ0 x} / (δ n ^ 2) ^ (κ / (κ + 1)) := by
  set Q := P.map Prod.fst with hQ
  set γ := κ / (κ + 1) with hγ
  set cK := 2 * (2 * K) ^ (1 / κ) with hcK
  have hcK0 : 0 < cK := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  intro ε hε
  obtain ⟨R0, hR0⟩ := hrate ε hε
  set R := max R0 0 with hR
  refine ⟨(cK * R ^ 2) ^ γ, (hR0.and hδ).mono fun n hn => le_trans (measure_mono fun ω hω => ?_)
    hn.1⟩
  obtain ⟨-, hδn⟩ := hn
  set θ := θh n ω
  have hθ := hθh n ω
  have hAm : MeasurableSet {x | θ x ≠ θ0 x} :=
    (measurableSet_eq_fun (hSm θ hθ) (hSm θ0 hθ0)).compl
  set E := ∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P with hE
  have hE0 : 0 ≤ E := by rw [hE, hexcess θ hθ]; exact setIntegral_nonneg hAm fun x _ => hg0 x
  have hmeas := tsybakov_measureReal_le Q hg hg0 hK hκ hT hAm hgi.integrableOn
  rw [← hexcess θ hθ, ← hE] at hmeas
  have hpow : 0 < (δ n ^ 2) ^ γ := Real.rpow_pos_of_pos (by positivity) _
  show R0 < |Real.sqrt E / δ n|
  rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hδn.le)]
  by_contra hle
  push Not at hle
  have hle' : Real.sqrt E ≤ R * δ n := by
    rw [div_le_iff₀ hδn] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδn.le)
  have hE2 : E ≤ R ^ 2 * δ n ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle' 2
    rwa [Real.sq_sqrt hE0, mul_pow] at this
  have h1 : (cK * E) ^ γ ≤ (cK * R ^ 2) ^ γ * (δ n ^ 2) ^ γ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) hγ0
  have hω' : (cK * R ^ 2) ^ γ < |Q.real {x | θ x ≠ θ0 x} / (δ n ^ 2) ^ γ| := hω
  rw [abs_of_nonneg (div_nonneg measureReal_nonneg hpow.le), lt_div_iff₀ hpow] at hω'
  linarith

end Classification

end EmpiricalProcess.RateApplications
