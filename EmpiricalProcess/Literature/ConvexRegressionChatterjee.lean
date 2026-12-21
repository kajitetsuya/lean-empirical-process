/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegression

/-!
# Kur, Gao, Guntuboyina and Sen (2024): the deterministic core of Chatterjee's theorem

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. All their LSE rate results
(Theorems 3.1 and 3.3–3.6) start from Chatterjee's theorem (their Theorem 4.1, p. 2802): with
`G_f(t, 𝓕) = E sup {⟨ξ, g − f⟩ₙ : g ∈ 𝓕, ℓ_{Pₙ}(f, g) ≤ t}` (display (36), p. 2804, and (44),
p. 2807) and `H_f(t, 𝓕) = G_f(t, 𝓕) − t²/2`, the function `H_f(·, 𝓕)` is concave on `[0, ∞)`
for convex `𝓕`, its maximizer `t_f(𝓕)` is unique, and `ℓ_{Pₙ}(f̂ₙ(𝓕), f)` concentrates around
`t_f(𝓕)`; upper bounds come from (28) and lower bounds from (29) (p. 2803).

This file proves the deterministic statements behind Theorem 4.1, for one realization of the
errors, on an arbitrary design and an arbitrary class. Write `M_ξ(t)` for the localized
supremum `sup {⟨ξ, g − f₀⟩ₙ : g ∈ 𝓕, ℓ_{Pₙ}(g, f₀) ≤ t}` (`localSupReal`, a real number).

## Main results

* `localSupReal_nonneg`, `localSupReal_le_mul`, `localSupReal_mono`, `localSupReal_zero`:
  `0 ≤ M_ξ(t) ≤ ‖ξ‖ₙ t`, `M_ξ` is nondecreasing and `M_ξ(0) = 0` (for `f₀ ∈ 𝓕`).
* `concaveOn_localSupReal`: for convex `𝓕 ∋ f₀`, `t ↦ M_ξ(t)` is concave on `[0, ∞)` (the
  pathwise form of the concavity claim of Theorem 4.1).
* `lipschitzWith_localSupReal`: `ξ ↦ M_ξ(t)` is `t`-Lipschitz for the sup norm; so it is
  continuous and measurable in `ξ`.
* `isMaxOn_localSupReal_sub`: for **any** class `𝓕 ∋ f₀` and any least squares estimator `f̂`,
  `ℓ_{Pₙ}(f̂, f₀)` maximizes `t ↦ M_ξ(t) − t²/2` on `[0, ∞)`, and
  `M_ξ(ℓ_{Pₙ}(f̂, f₀)) = ⟨ξ, f̂ − f₀⟩ₙ` (`localSupReal_empNorm_eq`).
* `eq_empNorm_of_isMaxOn`, `empNorm_eq_of_isLSE`: for convex `𝓕`, that maximizer is unique,
  so `ℓ_{Pₙ}(f̂, f₀)` is the same for every least squares estimator.
* `lt_empNorm_of_localSupReal_lt`: the pathwise form of (29): if `0 ≤ t₀` and
  `M_ξ(t₁) < M_ξ(t₀) − t₀²/2` then `t₁ < ℓ_{Pₙ}(f̂, f₀)`, for any class `𝓕 ∋ f₀`.
* `mul_le_mul_of_concaveOn_Ici`: for concave `g` on `[0, ∞)` with `g(0) ≥ 0`,
  `s g(t) ≤ t g(s)` for `0 ≤ s ≤ t` (the step from one radius to all radii in the proof of
  Lemma 4.9, Supplement, Section C.5, p. 28).

The pathwise upper bound (the deterministic content of (28)) is
`ConvexRegression.empNorm_le_of_forall_empInner_le`. The probabilistic consequences (Gaussian
concentration of `M_ξ(t)` and the resulting risk bounds) are in the module
`EmpiricalProcess.Literature.ConvexRegressionRisk`. Non-vacuity examples (saturated model on one
design point) close the file.

## Deviations

* The paper states Theorem 4.1 for expectations `G_f` and convex classes. Here `M_ξ` is the
  realized supremum, so the maximizer identity holds for every `ξ`; convexity of `𝓕` is used only
  for concavity and uniqueness. The maximization identity and the pathwise (29) need only
  `f₀ ∈ 𝓕` (no convexity, no star shape).
* `M_ξ(t)` is the real `sSup` of a set that is bounded above by Cauchy–Schwarz and nonempty for
  `t ≥ 0` when `f₀ ∈ 𝓕`; the statements carry these hypotheses.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Real

section Seminorm

variable {𝒳 : Type*} {n : ℕ}

/-- The vector `(g(xᵢ) − f₀(xᵢ))ᵢ` in Euclidean `ℝⁿ`. -/
noncomputable def diffVec (x : Fin n → 𝒳) (g f₀ : 𝒳 → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => g (x i) - f₀ (x i)

/-- The empirical norm of the errors, `‖ξ‖ₙ = (n⁻¹ ∑ᵢ ξᵢ²)^{1/2}`. -/
noncomputable def noiseNorm (ξ : Fin n → ℝ) : ℝ := √((n : ℝ)⁻¹ * ∑ i, ξ i ^ 2)

theorem noiseNorm_nonneg (ξ : Fin n → ℝ) : 0 ≤ noiseNorm ξ := Real.sqrt_nonneg _

theorem empNorm_eq_norm_diffVec (x : Fin n → 𝒳) (g f₀ : 𝒳 → ℝ) :
    empNorm x g f₀ = √((n : ℝ)⁻¹) * ‖diffVec x g f₀‖ := by
  rw [empNorm, empSq, Real.sqrt_mul (inv_nonneg.2 (Nat.cast_nonneg _)), EuclideanSpace.norm_eq]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [diffVec, Real.norm_eq_abs, sq_abs]

theorem noiseNorm_eq (ξ : Fin n → ℝ) :
    noiseNorm ξ = √((n : ℝ)⁻¹) * ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n))‖ := by
  rw [noiseNorm, Real.sqrt_mul (inv_nonneg.2 (Nat.cast_nonneg _)), EuclideanSpace.norm_eq]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- `‖ξ‖ₙ` is at most the sup norm of `ξ`. -/
theorem noiseNorm_le_norm (ξ : Fin n → ℝ) : noiseNorm ξ ≤ ‖ξ‖ := by
  rw [noiseNorm, ← Real.sqrt_sq (norm_nonneg ξ)]
  refine Real.sqrt_le_sqrt ?_
  have hsum : ∑ i, ξ i ^ 2 ≤ n * ‖ξ‖ ^ 2 := by
    calc ∑ i, ξ i ^ 2 ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm ξ i) 2
      _ = n * ‖ξ‖ ^ 2 := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    calc (n : ℝ)⁻¹ * ∑ i, ξ i ^ 2 ≤ (n : ℝ)⁻¹ * (n * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn'.le)
      _ = ‖ξ‖ ^ 2 := by rw [inv_mul_cancel_left₀ hn'.ne']

theorem empInner_eq_inner (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (g f₀ : 𝒳 → ℝ) :
    empInner x ξ (fun z => g z - f₀ z) =
      (n : ℝ)⁻¹ * inner ℝ (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n)) (diffVec x g f₀) := by
  simp only [empInner, diffVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Cauchy–Schwarz** for the empirical inner product: `⟨ξ, g − f₀⟩ₙ ≤ ‖ξ‖ₙ ℓ_{Pₙ}(g, f₀)`. -/
theorem empInner_le_noiseNorm_mul (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (g f₀ : 𝒳 → ℝ) :
    empInner x ξ (fun z => g z - f₀ z) ≤ noiseNorm ξ * empNorm x g f₀ := by
  rw [empInner_eq_inner, noiseNorm_eq, empNorm_eq_norm_diffVec]
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h1 := real_inner_le_norm (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n)) (diffVec x g f₀)
  calc (n : ℝ)⁻¹ * inner ℝ (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n)) (diffVec x g f₀)
      ≤ (n : ℝ)⁻¹ * (‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n))‖ * ‖diffVec x g f₀‖) :=
        mul_le_mul_of_nonneg_left h1 hn
    _ = _ := by
        conv_lhs => rw [← Real.mul_self_sqrt hn]
        ring

theorem empNorm_self (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ) : empNorm x f₀ f₀ = 0 := by
  simp [empNorm, empSq]

theorem empNorm_nonneg (x : Fin n → 𝒳) (g f₀ : 𝒳 → ℝ) : 0 ≤ empNorm x g f₀ :=
  Real.sqrt_nonneg _

theorem empInner_sub_self_eq_zero (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (f₀ : 𝒳 → ℝ) :
    empInner x ξ (fun z => f₀ z - f₀ z) = 0 := by
  simp [empInner]

/-- The empirical distance to `f₀` is convex along convex combinations. -/
theorem empNorm_add_smul_le (x : Fin n → 𝒳) {g₁ g₂ f₀ : 𝒳 → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    empNorm x (a • g₁ + b • g₂) f₀ ≤ a * empNorm x g₁ f₀ + b * empNorm x g₂ f₀ := by
  have hv : diffVec x (a • g₁ + b • g₂) f₀ = a • diffVec x g₁ f₀ + b • diffVec x g₂ f₀ := by
    obtain rfl : b = 1 - a := by linarith
    ext i
    simp only [diffVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply,
      PiLp.smul_apply]
    ring
  rw [empNorm_eq_norm_diffVec, empNorm_eq_norm_diffVec, empNorm_eq_norm_diffVec, hv]
  have h := norm_add_le (a • diffVec x g₁ f₀) (b • diffVec x g₂ f₀)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
  calc √((n : ℝ)⁻¹) * ‖a • diffVec x g₁ f₀ + b • diffVec x g₂ f₀‖
      ≤ √((n : ℝ)⁻¹) * (a * ‖diffVec x g₁ f₀‖ + b * ‖diffVec x g₂ f₀‖) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The empirical inner product is affine along convex combinations. -/
theorem empInner_add_smul (x : Fin n → 𝒳) (ξ : Fin n → ℝ) {g₁ g₂ f₀ : 𝒳 → ℝ} {a b : ℝ}
    (hab : a + b = 1) :
    empInner x ξ (fun z => (a • g₁ + b • g₂) z - f₀ z) =
      a * empInner x ξ (fun z => g₁ z - f₀ z) + b * empInner x ξ (fun z => g₂ z - f₀ z) := by
  obtain rfl : b = 1 - a := by linarith
  simp only [empInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Seminorm

/-! ### The localized supremum -/

section LocalSup

variable {𝒳 : Type*} {n : ℕ} {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ : 𝒳 → ℝ}
  {ξ : Fin n → ℝ}

/-- The values `⟨ξ, g − f₀⟩ₙ` over `g ∈ F` with `ℓ_{Pₙ}(g, f₀) ≤ t`. -/
noncomputable def localValues (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ) (ξ : Fin n → ℝ) (t : ℝ) :
    Set ℝ :=
  (fun g => empInner x ξ (fun z => g z - f₀ z)) '' {g | g ∈ F ∧ empNorm x g f₀ ≤ t}

/-- The localized supremum `M_ξ(t) = sup {⟨ξ, g − f₀⟩ₙ : g ∈ F, ℓ_{Pₙ}(g, f₀) ≤ t}`, a real
number: the quantity whose expectation is `G_f(t, 𝓕)` (displays (36), p. 2804, and (44),
p. 2807). -/
noncomputable def localSupReal (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ)
    (ξ : Fin n → ℝ) (t : ℝ) : ℝ :=
  sSup (localValues F x f₀ ξ t)

theorem bddAbove_localValues (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ) (ξ : Fin n → ℝ)
    (t : ℝ) : BddAbove (localValues F x f₀ ξ t) := by
  refine ⟨noiseNorm ξ * max t 0, ?_⟩
  rintro _ ⟨g, ⟨-, hgt⟩, rfl⟩
  exact (empInner_le_noiseNorm_mul x ξ g f₀).trans
    (mul_le_mul_of_nonneg_left (hgt.trans (le_max_left _ _)) (noiseNorm_nonneg ξ))

theorem le_localSupReal {g : 𝒳 → ℝ} {t : ℝ} (hg : g ∈ F) (hgt : empNorm x g f₀ ≤ t) :
    empInner x ξ (fun z => g z - f₀ z) ≤ localSupReal F x f₀ ξ t :=
  le_csSup (bddAbove_localValues F x f₀ ξ t) ⟨g, ⟨hg, hgt⟩, rfl⟩

theorem localSupReal_le (h₀ : f₀ ∈ F) {t c : ℝ} (ht : 0 ≤ t)
    (h : ∀ g ∈ F, empNorm x g f₀ ≤ t → empInner x ξ (fun z => g z - f₀ z) ≤ c) :
    localSupReal F x f₀ ξ t ≤ c :=
  csSup_le ⟨_, ⟨f₀, ⟨h₀, by rw [empNorm_self]; exact ht⟩, rfl⟩⟩
    (by rintro _ ⟨g, ⟨hg, hgt⟩, rfl⟩; exact h g hg hgt)

theorem localSupReal_nonneg (h₀ : f₀ ∈ F) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ localSupReal F x f₀ ξ t := by
  have h := le_localSupReal (x := x) (ξ := ξ) (t := t) h₀ (by rw [empNorm_self]; exact ht)
  rwa [empInner_sub_self_eq_zero] at h

/-- `M_ξ(t) ≤ ‖ξ‖ₙ t`, by Cauchy–Schwarz. -/
theorem localSupReal_le_mul (h₀ : f₀ ∈ F) {t : ℝ} (ht : 0 ≤ t) :
    localSupReal F x f₀ ξ t ≤ noiseNorm ξ * t :=
  localSupReal_le h₀ ht fun g _ hgt => (empInner_le_noiseNorm_mul x ξ g f₀).trans
    (mul_le_mul_of_nonneg_left hgt (noiseNorm_nonneg ξ))

theorem localSupReal_mono (h₀ : f₀ ∈ F) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    localSupReal F x f₀ ξ s ≤ localSupReal F x f₀ ξ t :=
  localSupReal_le h₀ hs fun _ hg hgs => le_localSupReal hg (hgs.trans hst)

theorem localSupReal_zero (h₀ : f₀ ∈ F) : localSupReal F x f₀ ξ 0 = 0 :=
  le_antisymm (by simpa using localSupReal_le_mul (x := x) (ξ := ξ) h₀ le_rfl)
    (localSupReal_nonneg h₀ le_rfl)

/-- A scaled form of `localSupReal_le`: `b M_ξ(t) ≤ c` from `b ⟨ξ, g − f₀⟩ₙ ≤ c`. -/
theorem mul_localSupReal_le (h₀ : f₀ ∈ F) {t b c : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (h : ∀ g ∈ F, empNorm x g f₀ ≤ t → b * empInner x ξ (fun z => g z - f₀ z) ≤ c) :
    b * localSupReal F x f₀ ξ t ≤ c := by
  rcases hb.eq_or_lt with rfl | hb
  · have := h f₀ h₀ (by rw [empNorm_self]; exact ht)
    simpa using this
  · rw [← le_div_iff₀' hb]
    exact localSupReal_le h₀ ht fun g hg hgt => (le_div_iff₀' hb).2 (h g hg hgt)

/-- **Concavity of the localized supremum** (the pathwise form of the concavity of
`H_f(·, 𝓕)` in Theorem 4.1, p. 2802): for a convex class `F ∋ f₀`, `t ↦ M_ξ(t)` is concave on
`[0, ∞)`. -/
theorem concaveOn_localSupReal (hF : Convex ℝ F) (h₀ : f₀ ∈ F) :
    ConcaveOn ℝ (Ici 0) (fun t => localSupReal F x f₀ ξ t) := by
  refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab => ?_⟩
  rw [mem_Ici] at hs ht
  simp only [smul_eq_mul]
  set c := localSupReal F x f₀ ξ (a * s + b * t)
  have key : ∀ g₁ ∈ F, empNorm x g₁ f₀ ≤ s → ∀ g₂ ∈ F, empNorm x g₂ f₀ ≤ t →
      a * empInner x ξ (fun z => g₁ z - f₀ z) + b * empInner x ξ (fun z => g₂ z - f₀ z)
        ≤ c := by
    intro g₁ hg₁ h₁ g₂ hg₂ h₂
    rw [← empInner_add_smul x ξ hab]
    refine le_localSupReal (hF hg₁ hg₂ ha hb hab) ((empNorm_add_smul_le x ha hb hab).trans ?_)
    gcongr
  have h1 : ∀ g₁ ∈ F, empNorm x g₁ f₀ ≤ s →
      a * empInner x ξ (fun z => g₁ z - f₀ z) ≤ c - b * localSupReal F x f₀ ξ t := by
    intro g₁ hg₁ h₁
    have := mul_localSupReal_le (x := x) (ξ := ξ) h₀ ht hb
      (c := c - a * empInner x ξ (fun z => g₁ z - f₀ z))
      fun g₂ hg₂ h₂ => by linarith [key g₁ hg₁ h₁ g₂ hg₂ h₂]
    linarith
  have := mul_localSupReal_le h₀ hs ha h1
  linarith

/-- `M_ξ(t) ≤ M_{ξ'}(t) + ‖ξ − ξ'‖ₙ t`. -/
theorem localSupReal_le_add (h₀ : f₀ ∈ F) {t : ℝ} (ht : 0 ≤ t) (ξ ξ' : Fin n → ℝ) :
    localSupReal F x f₀ ξ t ≤ localSupReal F x f₀ ξ' t + noiseNorm (ξ - ξ') * t := by
  refine localSupReal_le h₀ ht fun g hg hgt => ?_
  have e : empInner x ξ (fun z => g z - f₀ z) =
      empInner x ξ' (fun z => g z - f₀ z) + empInner x (ξ - ξ') (fun z => g z - f₀ z) := by
    simp only [empInner, Pi.sub_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have h1 := le_localSupReal (ξ := ξ') hg hgt
  have h2 := (empInner_le_noiseNorm_mul x (ξ - ξ') g f₀).trans
    (mul_le_mul_of_nonneg_left hgt (noiseNorm_nonneg _))
  linarith

/-- **Lipschitz continuity in the errors**: `ξ ↦ M_ξ(t)` is `t`-Lipschitz for the sup norm
(used here for continuity and measurability of `ξ ↦ M_ξ(t)`). -/
theorem lipschitzWith_localSupReal (h₀ : f₀ ∈ F) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith (Real.toNNReal t) (fun ξ => localSupReal F x f₀ ξ t) := by
  refine LipschitzWith.of_dist_le_mul fun ξ ξ' => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal t ht]
  have h1 := localSupReal_le_add (x := x) h₀ ht ξ ξ'
  have h2 := localSupReal_le_add (x := x) h₀ ht ξ' ξ
  have n1 := noiseNorm_le_norm (ξ - ξ')
  have n2 := noiseNorm_le_norm (ξ' - ξ)
  rw [norm_sub_rev] at n2
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

theorem continuous_localSupReal (h₀ : f₀ ∈ F) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun ξ => localSupReal F x f₀ ξ t) :=
  (lipschitzWith_localSupReal h₀ ht).continuous

end LocalSup

/-! ### The least squares estimator maximizes `M_ξ(t) − t²/2` -/

section Maximizer

variable {𝒳 : Type*} {n : ℕ} {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ f : 𝒳 → ℝ}
  {ξ : Fin n → ℝ}

/-- The least squares inequality in the form
`⟨ξ, g − f₀⟩ₙ − ℓ²_{Pₙ}(g, f₀)/2 ≤ ⟨ξ, f̂ − f₀⟩ₙ − ℓ²_{Pₙ}(f̂, f₀)/2` for `g ∈ F`. -/
theorem empInner_sub_sq_le_of_isLSE (hf : IsLSE F x (response x f₀ ξ) f) {g : 𝒳 → ℝ}
    (hg : g ∈ F) :
    empInner x ξ (fun z => g z - f₀ z) - empNorm x g f₀ ^ 2 / 2 ≤
      empInner x ξ (fun z => f z - f₀ z) - empNorm x f f₀ ^ 2 / 2 := by
  have h := hf.2 g hg
  have e : ∀ k : 𝒳 → ℝ, sumSq x (response x f₀ ξ) k = ∑ i, ξ i ^ 2 -
      2 * ∑ i, ξ i * (k (x i) - f₀ (x i)) + ∑ i, (k (x i) - f₀ (x i)) ^ 2 := by
    intro k
    simp only [sumSq, response, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, e] at h
  have key : ∑ i, ξ i * (g (x i) - f₀ (x i)) - (∑ i, (g (x i) - f₀ (x i)) ^ 2) / 2 ≤
      ∑ i, ξ i * (f (x i) - f₀ (x i)) - (∑ i, (f (x i) - f₀ (x i)) ^ 2) / 2 := by linarith
  have := mul_le_mul_of_nonneg_left key (inv_nonneg.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  rw [sq_empNorm, sq_empNorm]
  simp only [empSq, empInner]
  linarith

/-- For every `t ≥ 0`, `M_ξ(t) − t²/2 ≤ M_ξ(r) − r²/2` with `r = ℓ_{Pₙ}(f̂, f₀)`. -/
theorem localSupReal_sub_le_of_isLSE (h₀ : f₀ ∈ F) (hf : IsLSE F x (response x f₀ ξ) f)
    {t : ℝ} (ht : 0 ≤ t) :
    localSupReal F x f₀ ξ t - t ^ 2 / 2 ≤
      localSupReal F x f₀ ξ (empNorm x f f₀) - empNorm x f f₀ ^ 2 / 2 := by
  have hfr := le_localSupReal (ξ := ξ) hf.1 (le_refl (empNorm x f f₀))
  have : localSupReal F x f₀ ξ t ≤
      empInner x ξ (fun z => f z - f₀ z) - empNorm x f f₀ ^ 2 / 2 + t ^ 2 / 2 :=
    localSupReal_le h₀ ht fun g hg hgt => by
      have h1 := empInner_sub_sq_le_of_isLSE hf hg
      have h2 : empNorm x g f₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (empNorm_nonneg x g f₀) hgt 2
      linarith
  linarith

/-- `M_ξ(ℓ_{Pₙ}(f̂, f₀)) = ⟨ξ, f̂ − f₀⟩ₙ` for any least squares estimator `f̂` over `F ∋ f₀`. -/
theorem localSupReal_empNorm_eq (h₀ : f₀ ∈ F) (hf : IsLSE F x (response x f₀ ξ) f) :
    localSupReal F x f₀ ξ (empNorm x f f₀) = empInner x ξ (fun z => f z - f₀ z) := by
  refine le_antisymm (localSupReal_le h₀ (empNorm_nonneg x f f₀) fun g hg hgt => ?_)
    (le_localSupReal hf.1 le_rfl)
  have h1 := empInner_sub_sq_le_of_isLSE hf hg
  have h2 : empNorm x g f₀ ^ 2 ≤ empNorm x f f₀ ^ 2 :=
    pow_le_pow_left₀ (empNorm_nonneg x g f₀) hgt 2
  linarith

/-- **The least squares distance maximizes `M_ξ(t) − t²/2`** (the pathwise identity behind
Chatterjee's theorem, Theorem 4.1, p. 2802, where `t_f(𝓕) = argmax_{t ≥ 0} H_f(t, 𝓕)`): for any
class `F ∋ f₀` and any least squares estimator `f̂` over `F` for `Y = f₀(x) + ξ`,
`ℓ_{Pₙ}(f̂, f₀)` maximizes `t ↦ M_ξ(t) − t²/2` over `[0, ∞)`. No convexity is needed. -/
theorem isMaxOn_localSupReal_sub (h₀ : f₀ ∈ F) (hf : IsLSE F x (response x f₀ ξ) f) :
    IsMaxOn (fun t => localSupReal F x f₀ ξ t - t ^ 2 / 2) (Ici 0) (empNorm x f f₀) :=
  isMaxOn_iff.2 fun _ ht => localSupReal_sub_le_of_isLSE h₀ hf (mem_Ici.1 ht)

/-- For a concave `g` on `[0, ∞)`, `t ↦ g(t) − t²/2` has at most one maximizer on `[0, ∞)`
(it is strictly concave). -/
theorem eq_of_isMaxOn_sub_sq {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hms : IsMaxOn (fun t => g t - t ^ 2 / 2) (Ici 0) s)
    (hmr : IsMaxOn (fun t => g t - t ^ 2 / 2) (Ici 0) r) : s = r := by
  by_contra hne
  have hm := hg.2 (mem_Ici.2 hs) (mem_Ici.2 hr) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm
  have h1 := isMaxOn_iff.1 hms (1 / 2 * s + 1 / 2 * r) (mem_Ici.2 (by positivity))
  have h2 := isMaxOn_iff.1 hmr s (mem_Ici.2 hs)
  have h3 := isMaxOn_iff.1 hms r (mem_Ici.2 hr)
  have hsr : s - r ≠ 0 := sub_ne_zero.2 hne
  have hsq : 0 < (s - r) ^ 2 := by positivity
  nlinarith

/-- **Uniqueness** (Theorem 4.1, p. 2802, "`t_f(𝓕)` is unique", pathwise): for a convex class
`F ∋ f₀`, every maximizer of `t ↦ M_ξ(t) − t²/2` on `[0, ∞)` equals `ℓ_{Pₙ}(f̂, f₀)`. -/
theorem eq_empNorm_of_isMaxOn (hF : Convex ℝ F) (h₀ : f₀ ∈ F)
    (hf : IsLSE F x (response x f₀ ξ) f) {s : ℝ} (hs : 0 ≤ s)
    (hms : IsMaxOn (fun t => localSupReal F x f₀ ξ t - t ^ 2 / 2) (Ici 0) s) :
    s = empNorm x f f₀ :=
  eq_of_isMaxOn_sub_sq (concaveOn_localSupReal hF h₀) hs (empNorm_nonneg x f f₀) hms
    (isMaxOn_localSupReal_sub h₀ hf)

/-- Over a convex class, all least squares estimators are at the same empirical distance from
`f₀`. -/
theorem empNorm_eq_of_isLSE (hF : Convex ℝ F) (h₀ : f₀ ∈ F) {f' : 𝒳 → ℝ}
    (hf : IsLSE F x (response x f₀ ξ) f) (hf' : IsLSE F x (response x f₀ ξ) f') :
    empNorm x f' f₀ = empNorm x f f₀ :=
  eq_empNorm_of_isMaxOn hF h₀ hf (empNorm_nonneg x f' f₀) (isMaxOn_localSupReal_sub h₀ hf')

/-- **The pathwise lower bound (29)** (p. 2803): for any class `F ∋ f₀`, any least squares
estimator `f̂` and `t₀ ≥ 0`, if `M_ξ(t₁) < M_ξ(t₀) − t₀²/2` then `t₁ < ℓ_{Pₙ}(f̂, f₀)`.

The paper's (29) concludes `t_f(𝓕) ≥ t₁` from `H_f(t₁, 𝓕) ≤ H_f(t₀, 𝓕)` with `t₁ < t₀`, using
concavity; here the hypothesis compares `M_ξ(t₁)` itself (not `M_ξ(t₁) − t₁²/2`) with
`M_ξ(t₀) − t₀²/2`, which needs neither concavity nor `t₁ < t₀`. This is the form used in the
proof of Theorem 3.6 (Supplement, Section C.4, p. 27). -/
theorem lt_empNorm_of_localSupReal_lt (h₀ : f₀ ∈ F) (hf : IsLSE F x (response x f₀ ξ) f)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀)
    (h : localSupReal F x f₀ ξ t₁ < localSupReal F x f₀ ξ t₀ - t₀ ^ 2 / 2) :
    t₁ < empNorm x f f₀ := by
  by_contra hle
  push Not at hle
  have h1 := localSupReal_sub_le_of_isLSE h₀ hf ht₀
  have h2 := localSupReal_mono (x := x) (ξ := ξ) h₀ (empNorm_nonneg x f f₀) hle
  have h3 : 0 ≤ empNorm x f f₀ ^ 2 / 2 := by positivity
  linarith

end Maximizer

/-- For a concave `g` on `[0, ∞)` with `g(0) ≥ 0`, `s g(t) ≤ t g(s)` whenever `0 ≤ s ≤ t`; that
is, `g(t)/t` is nonincreasing (used in the proof of Lemma 4.9, Supplement, Section C.5, p. 28,
to pass from one radius to all smaller radii). -/
theorem mul_le_mul_of_concaveOn_Ici {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g) (h0 : 0 ≤ g 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : s * g t ≤ t * g s := by
  rcases (hs.trans hst).eq_or_lt with h | ht
  · subst h
    obtain rfl : s = 0 := le_antisymm hst hs
    simp
  set a := s / t
  have ha : 0 ≤ a := div_nonneg hs ht.le
  have ha1 : a ≤ 1 := (div_le_one ht).2 hst
  have hc := hg.2 (mem_Ici.2 ht.le) (mem_Ici.2 le_rfl) ha (by linarith : 0 ≤ 1 - a)
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at hc
  have hat : a * t = s := div_mul_cancel₀ s ht.ne'
  rw [hat] at hc
  have h1 : a * g t ≤ g s := by nlinarith
  have := mul_le_mul_of_nonneg_left h1 ht.le
  calc s * g t = t * (a * g t) := by rw [← hat]; ring
    _ ≤ t * g s := this

/-! ### Non-vacuity -/

section Examples

/-- The saturated model on one design point (all functions on `Fin 1`, `f₀ = 0`) with error
`ξ = 1`: the fit `1` is a least squares estimator. -/
theorem isLSE_univ_one :
    IsLSE (univ : Set (Fin 1 → ℝ)) id (response id 0 fun _ => 1) (fun _ => 1) :=
  ⟨mem_univ _, fun g _ => by
    simp only [sumSq, response, id, Pi.zero_apply, zero_add, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

theorem empNorm_one_zero : empNorm id (fun _ : Fin 1 => (1 : ℝ)) 0 = 1 := by
  simp [empNorm, empSq]

/-- Non-vacuity of `isMaxOn_localSupReal_sub` and `eq_empNorm_of_isMaxOn`: in the saturated
model above, `t = 1 = ℓ_{Pₙ}(f̂, f₀)` is the unique maximizer of `M_ξ(t) − t²/2` on `[0, ∞)`. -/
example : IsMaxOn (fun t => localSupReal (univ : Set (Fin 1 → ℝ)) id 0 (fun _ => 1) t -
      t ^ 2 / 2) (Ici 0) 1 ∧
    ∀ s, 0 ≤ s → IsMaxOn (fun t => localSupReal (univ : Set (Fin 1 → ℝ)) id 0 (fun _ => 1) t -
      t ^ 2 / 2) (Ici 0) s → s = 1 := by
  refine ⟨?_, fun s hs hms => ?_⟩
  · simpa [empNorm_one_zero] using isMaxOn_localSupReal_sub (mem_univ _) isLSE_univ_one
  · rw [← empNorm_one_zero]
    exact eq_empNorm_of_isMaxOn convex_univ (mem_univ _) isLSE_univ_one hs hms

/-- Non-vacuity of `lt_empNorm_of_localSupReal_lt`: in the saturated model above,
`M_ξ(1/4) ≤ 1/4 < 1/2 ≤ M_ξ(1) − 1/2`. -/
example : (1 / 4 : ℝ) < empNorm id (fun _ : Fin 1 => (1 : ℝ)) 0 := by
  have hnoise : noiseNorm (fun _ : Fin 1 => (1 : ℝ)) = 1 := by simp [noiseNorm]
  have h1 : localSupReal (univ : Set (Fin 1 → ℝ)) id 0 (fun _ => 1) (1 / 4) ≤ 1 / 4 := by
    have := localSupReal_le_mul (F := (univ : Set (Fin 1 → ℝ))) (x := id) (f₀ := 0)
      (ξ := fun _ => 1) (mem_univ _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [hnoise, one_mul] at this
  have h2 : 1 ≤ localSupReal (univ : Set (Fin 1 → ℝ)) id 0 (fun _ => 1) 1 := by
    have := le_localSupReal (F := (univ : Set (Fin 1 → ℝ))) (x := id) (f₀ := 0)
      (ξ := fun _ => 1) (mem_univ (fun _ => (1 : ℝ))) empNorm_one_zero.le
    simpa [empInner] using this
  exact lt_empNorm_of_localSupReal_lt (mem_univ _) isLSE_univ_one zero_le_one
    (by linarith)

end Examples

end EmpiricalProcess.ConvexRegression
