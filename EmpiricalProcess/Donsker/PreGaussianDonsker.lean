/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GaussianDominatedDonsker
import EmpiricalProcess.Donsker.SequentialProblems
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess
import EmpiricalProcess.Weak.GaussianLimit
import EmpiricalProcess.Probability.BrownianContinuous

/-!
# Corollary 2.11.12 from pre-Gaussianity

van der Vaart and Wellner (2023), §2.11.2, **Corollary 2.11.12** (p. 303), with the book's
hypothesis that `𝓕` is pre-Gaussian (§2.1.2, p. 138).

## Main declarations

* `IsPreGaussian P 𝓕`: the `P`-Brownian bridge on `𝓕` has a tight version in `ℓ^∞(𝓕)`
  (§2.1.2, p. 138): a tight Borel probability law on `ℓ^∞(𝓕)` whose finite-dimensional
  marginals are centred normal with covariances `P f g − P f P g`.
* `centredL2Dist P f g = ‖(f − Pf) − (g − Pg)‖_{P,2}`, the book's `ρ_P(f − g)` (p. 138).
* `lpSemimetric_two_eq_centredL2Dist`: for a law with the Brownian-bridge marginals, the
  intrinsic semimetric `ρ₂` of Example 1.5.10 is `ρ_P`.
* `exists_countable_approx_of_nets`: a countable set approximating every point, for a
  semimetric bounded by a totally bounded semimetric plus a real-valued function.
* `isGaussianDominatedBy_eLpNorm_of_tight`: **the step of the proof of Corollary 2.11.12 from
  pre-Gaussianity to a Gaussian `L₂(P)` semimetric**. From a tight Brownian bridge and
  `sup_f |Pf| < ∞`, the process `Z(f) = 𝔾(f) + ξ P f` (`ξ ∼ N(0, 1)` independent; a Brownian
  motion) is a separable centred Gaussian process with bounded, uniformly continuous paths and
  standard deviation semimetric `e_P`; so `e_P` is Gaussian-dominated.
* `IsPreGaussian.isGaussianDominatedBy`: the same for a pre-Gaussian class with
  `sup_f |P f| < ∞`.
* `IsDonsker.isPreGaussian`: a Donsker class (measurable members in `L₂(P)`) is pre-Gaussian.
* `isDonsker_of_isPreGaussian`: **Corollary 2.11.12** with the book's hypotheses.

## Relation to the book

* The book's proof says: since `𝓕` is pre-Gaussian and `P F < ∞`, there is a tight version of
  Brownian motion, so `e_P` is Gaussian. Here the two steps are proved. (a) Brownian motion is
  `Z(f) = 𝔾(f) + ξ P f` on `ℓ^∞(𝓕) × ℝ` with the product law, whose increments have variance
  `Var(f − g) + (P f − P g)² = P(f − g)²`. (b) The tight Brownian bridge gives, by Example
  1.5.10 (`HasGaussianIncrements.totallyBoundedLpPaths`), total boundedness of `𝓕` for `ρ_P`
  and almost surely uniformly `ρ_P`-continuous paths; since `ρ_P ≤ 2 e_P` and
  `|P f − P g| ≤ e_P(f, g)`, the paths of `Z` are uniformly `e_P`-continuous, and they are
  bounded because `|P f| ≤ P F`. A countable set separating `Z` in Doob's sense is built from
  finite `ρ_P`-nets and a grid of values of `P f` (`exists_countable_approx_of_nets`); `𝓕`
  need not be totally bounded for `e_P` for this.
* Pre-Gaussianity is the book's definition of §2.1.2 (a tight version of the Brownian bridge in
  `ℓ^∞(𝓕)`), with the marginals written through Mathlib's `multivariateGaussian`. The book
  takes `𝓕 ⊆ L₂(P)` for granted (the covariance must exist); here it is the hypothesis `hf2`.
* The book asks for `P F < ∞`; only `sup_f |P f| < ∞` is used, and it follows from the weak
  second moment of the envelope.
* The other hypotheses are those of `isDonsker_of_gaussianDominated`; Proposition 2.2.21 enters
  as the explicit hypothesis `GaussianContinuityMajorizingCriterion`, as there.

## Non-vacuity

`IsDonsker.isPreGaussian` shows that every Donsker class of measurable functions in `L₂(P)` is
pre-Gaussian; with `isDonsker_singleton` this gives `isPreGaussian_singleton`, a nondegenerate
Brownian bridge for `Var_P f > 0`. `isDonsker_of_isPreGaussian_singleton_example` checks all
hypotheses of the corollary for the class `{1_{true}}` under the uniform law on `Bool` (Brownian
bridge `N(0, 1/4)`). An infinite class satisfying all hypotheses is
`{1_{(0,t]} : 0 < t ≤ 1/2}` under the uniform law on `[0, 1]` (Example 2.11.15 with `q ≡ 1`,
`isDonsker_scaledIocClass_one` in `EmpiricalProcess.Donsker.WeightedIocDonsker`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real ProbabilityTheory Metric
open scoped ENNReal NNReal Topology

/-! ### The centred `L₂(P)` semimetric -/

section Centred

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `|P f − P g| ≤ ‖f − g‖_{P,2}` for a probability measure `P`. -/
theorem enorm_integral_sub_le_eLpNorm {f g : 𝒳 → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ‖∫ x, f x ∂P - ∫ x, g x ∂P‖ₑ ≤ eLpNorm (f - g) 2 P := by
  rw [← integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two)]
  calc ‖∫ x, f x - g x ∂P‖ₑ ≤ ∫⁻ x, ‖f x - g x‖ₑ ∂P := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (f - g) 1 P :=
        (eLpNorm_one_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable).symm
    _ ≤ eLpNorm (f - g) 2 P := eLpNorm_le_eLpNorm_of_exponent_le one_le_two

omit [IsProbabilityMeasure P] in
/-- `‖f‖_{P,2} = (∫ f² dP)^{1/2}` for `f ∈ L₂(P)`. -/
theorem eLpNorm_two_toReal_eq_sqrt {f : 𝒳 → ℝ} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal = √(∫ x, f x ^ 2 ∂P) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

variable (P) in
/-- The centred `L₂(P)` distance `ρ_P(f − g) = ‖(f − P f) − (g − P g)‖_{P,2}` (van der Vaart and
Wellner (2023), p. 138), the standard deviation of `f(X) − g(X)` for `X ∼ P`. -/
noncomputable def centredL2Dist (f g : 𝒳 → ℝ) : ℝ≥0∞ :=
  eLpNorm (f - g - fun _ => ∫ x, f x ∂P - ∫ x, g x ∂P) 2 P

theorem centredL2Dist_ne_top {f g : 𝒳 → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    centredL2Dist P f g ≠ ∞ :=
  ((hf.sub hg).sub (memLp_const _)).eLpNorm_ne_top

/-- `ρ_P(f − g) ≤ 2 ‖f − g‖_{P,2}`. -/
theorem centredL2Dist_le {f g : 𝒳 → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    centredL2Dist P f g ≤ 2 * eLpNorm (f - g) 2 P := by
  refine (eLpNorm_sub_le one_le_two).trans ?_
  rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
    ENNReal.one_rpow, mul_one, two_mul]
  gcongr
  exact enorm_integral_sub_le_eLpNorm hf hg

/-- `‖f − g‖_{P,2} ≤ ρ_P(f − g) + |P f − P g|`. -/
theorem eLpNorm_sub_le_centredL2Dist (f g : 𝒳 → ℝ) :
    eLpNorm (f - g) 2 P ≤ centredL2Dist P f g + ‖∫ x, f x ∂P - ∫ x, g x ∂P‖ₑ := by
  have h := eLpNorm_add_le (p := 2) (μ := P)
    (f := f - g - fun _ => ∫ x, f x ∂P - ∫ x, g x ∂P)
    (g := fun _ => ∫ x, f x ∂P - ∫ x, g x ∂P) one_le_two
  rw [sub_add_cancel, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P),
    measure_univ, ENNReal.one_rpow, mul_one] at h
  exact h

omit [IsProbabilityMeasure P] in
/-- The triangle inequality for `ρ_P`, in the form `ρ_P(f, h) ≤ ρ_P(f, g) + ρ_P(h, g)`. -/
theorem centredL2Dist_triangle (f g h : 𝒳 → ℝ) :
    centredL2Dist P f h ≤ centredL2Dist P f g + centredL2Dist P h g := by
  have he : (f - h - fun _ => ∫ x, f x ∂P - ∫ x, h x ∂P) =
      (f - g - fun _ => ∫ x, f x ∂P - ∫ x, g x ∂P) -
        (h - g - fun _ => ∫ x, h x ∂P - ∫ x, g x ∂P) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [centredL2Dist, he]
  exact eLpNorm_sub_le one_le_two

end Centred

/-! ### Countable approximating sets -/

/-- **A countable approximating set.** Let `ρ` satisfy `ρ(s, u) ≤ ρ(s, t) + ρ(u, t)` and have
finite `ε`-nets for every `ε > 0`, and let `d(s, t) ≤ ρ(s, t) + |m(s) − m(t)|` for a real
function `m` (which need not be bounded). Then a countable `D` approximates every `t`:
`d(uₙ, t) ≤ 3/(n + 1)` for some `uₙ ∈ D`. The set is built from the `ρ`-nets at scale
`1/(n + 1)` and the values `⌊(n + 1) m⌋`. -/
theorem exists_countable_approx_of_nets {T : Type*} (ρ d : T → T → ℝ) (m : T → ℝ)
    (htri : ∀ s t u, ρ s u ≤ ρ s t + ρ u t) (hd : ∀ s t, d s t ≤ ρ s t + |m s - m t|)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ F : Set T, F.Finite ∧ ∀ t, ∃ a ∈ F, ρ t a < ε) :
    ∃ D : Set T, D.Countable ∧ ∀ t, ∃ u : ℕ → T, (∀ n, u n ∈ D) ∧
      ∀ n : ℕ, d (u n) t ≤ 3 / ((n : ℝ) + 1) := by
  classical
  choose F hFfin hF using fun n : ℕ => hnet (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let S : ℕ → T → ℤ → Set T := fun n a j =>
    {f | ρ f a < 1 / ((n : ℝ) + 1) ∧ ⌊((n : ℝ) + 1) * m f⌋ = j}
  let r : ℕ → T → ℤ → T := fun n a j => if h : (S n a j).Nonempty then h.some else a
  have hr : ∀ n a j, (S n a j).Nonempty → r n a j ∈ S n a j := fun n a j h => by
    simp only [r, h]
    exact h.some_mem
  refine ⟨⋃ n, ⋃ a ∈ F n, range (r n a), countable_iUnion fun n =>
    (hFfin n).countable.biUnion fun a _ => countable_range _, fun t => ?_⟩
  choose a haF ha using fun n => hF n t
  refine ⟨fun n => r n (a n) ⌊((n : ℝ) + 1) * m t⌋,
    fun n => mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨a n, haF n, mem_range_self _⟩⟩, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := hr n (a n) ⌊((n : ℝ) + 1) * m t⌋ ⟨t, ha n, rfl⟩
  set u := r n (a n) ⌊((n : ℝ) + 1) * m t⌋
  have hk : (0 : ℝ) < n + 1 := by positivity
  have hρ : ρ u t < 2 / ((n : ℝ) + 1) := by
    have h3 := htri u (a n) t
    have h4 := ha n
    have h5 : (2 : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    linarith
  have hm : |m u - m t| < 1 / ((n : ℝ) + 1) := by
    have f1 := Int.floor_le (((n : ℝ) + 1) * m u)
    have f2 := Int.lt_floor_add_one (((n : ℝ) + 1) * m u)
    have f3 := Int.floor_le (((n : ℝ) + 1) * m t)
    have f4 := Int.lt_floor_add_one (((n : ℝ) + 1) * m t)
    rw [h2] at f1 f2
    have h6 : |((n : ℝ) + 1) * (m u - m t)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hk] at h6
    rw [lt_div_iff₀ hk]
    linarith
  have h7 : (3 : ℝ) / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
  linarith [hd u t]

/-! ### Pre-Gaussian classes -/

section PreGaussian

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Pre-Gaussian class** (van der Vaart and Wellner (2023), §2.1.2, p. 138): the `P`-Brownian
bridge on `𝓕` has a version that is a tight Borel measurable map into `ℓ^∞(𝓕)`. Here: there is a
tight Borel probability measure `ν` on `ℓ^∞(𝓕)` whose finite-dimensional marginals are the centred
normal laws with covariance matrices `(P φ_j φ_l − P φ_j P φ_l)_{j,l}`. The book takes the members
in `L₂(P)` (so that the covariances exist); theorems using this definition assume that
separately. -/
def IsPreGaussian (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
    ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[(φ j : 𝒳 → ℝ), (φ l : 𝒳 → ℝ); P])

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {T : Type*} {F : T → 𝒳 → ℝ}
  {ν : Measure (LInf T)}

/-- The coordinate process under a law with the Brownian-bridge marginals of `(F t)_t` is a
centred Gaussian process with covariance `cov(F s, F t)`. -/
theorem isCenteredGaussianProcess_of_bridge (hF2 : ∀ t, MemLp (F t) 2 P)
    (hmarg : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[F (c j), F (c l); P])) :
    IsCenteredGaussianProcess (fun t (z : LInf T) => z t) (fun s t => cov[F s, F t; P]) ν :=
  isCenteredGaussianProcess_coord_of_map_coordVec_eq
    (fun _ c => posSemidef_of_covariance (P := P) hF2 c) hmarg

/-- Under the Brownian-bridge marginals, `Var(𝔾(s) − 𝔾(t)) = Var_P(F s − F t)`. -/
theorem variance_coord_sub_of_bridge (hF2 : ∀ t, MemLp (F t) 2 P)
    (hmarg : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[F (c j), F (c l); P])) (s t : T) :
    Var[fun z : LInf T => z s - z t; ν] = Var[fun x => F s x - F t x; P] := by
  have hc := isCenteredGaussianProcess_of_bridge hF2 hmarg
  have := hc.isGaussianProcess.isProbabilityMeasure
  have hs : MemLp (fun z : LInf T => z s) 2 ν :=
    (hc.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht : MemLp (fun z : LInf T => z t) 2 ν :=
    (hc.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hss := hc.covariance_eq s s
  have hst := hc.covariance_eq s t
  have htt := hc.covariance_eq t t
  simp only at hss hst htt
  rw [variance_fun_sub hs ht, variance_fun_sub (hF2 s) (hF2 t), ← covariance_self hs.aemeasurable,
    ← covariance_self ht.aemeasurable, ← covariance_self (hF2 s).aemeasurable,
    ← covariance_self (hF2 t).aemeasurable, hss, hst, htt]

/-- **The intrinsic semimetric of the Brownian bridge** (p. 138 and Example 1.5.10): under the
Brownian-bridge marginals, `ρ₂(s, t) = (E(𝔾(s) − 𝔾(t))²)^{1/2}` (`lpSemimetric ν 2`) is
`ρ_P(F s − F t)`. -/
theorem lpSemimetric_two_eq_centredL2Dist (hF2 : ∀ t, MemLp (F t) 2 P)
    (hmarg : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[F (c j), F (c l); P])) (s t : T) :
    lpSemimetric ν 2 s t = centredL2Dist P (F s) (F t) := by
  have hc := isCenteredGaussianProcess_of_bridge hF2 hmarg
  have := hc.isGaussianProcess.isProbabilityMeasure
  have hG : HasGaussianLaw (fun z : LInf T => z s - z t) ν :=
    hc.isGaussianProcess.hasGaussianLaw_fun_sub
  have hs := (hc.isGaussianProcess.hasGaussianLaw_eval s).integrable
  have ht := (hc.isGaussianProcess.hasGaussianLaw_eval t).integrable
  have h0 : ∫ z, (z s - z t) ∂ν = 0 := by
    have h1 := hc.integral_eq_zero s
    have h2 := hc.integral_eq_zero t
    simp only at h1 h2
    rw [integral_sub hs ht, h1, h2, sub_zero]
  have hP : ∫ x, (F s x - F t x) ∂P = ∫ x, F s x ∂P - ∫ x, F t x ∂P :=
    integral_sub ((hF2 s).integrable one_le_two) ((hF2 t).integrable one_le_two)
  have key : incMoment ν 2 s t =
      ∫⁻ x, ‖(F s - F t - fun _ => ∫ x, F s x ∂P - ∫ x, F t x ∂P : 𝒳 → ℝ) x‖ₑ ^ (2 : ℝ) ∂P := by
    have e1 : incMoment ν 2 s t = evariance (fun z : LInf T => z s - z t) ν := by
      rw [incMoment, evariance, h0]
      simp only [sub_zero, ENNReal.rpow_two]
    have e2 : ∫⁻ x, ‖(F s - F t - fun _ => ∫ x, F s x ∂P - ∫ x, F t x ∂P : 𝒳 → ℝ) x‖ₑ ^ (2 : ℝ) ∂P =
        evariance (fun x => F s x - F t x) P := by
      rw [evariance, hP]
      simp only [Pi.sub_apply, ENNReal.rpow_two]
    have hd : MemLp (fun x => F s x - F t x) 2 P := (hF2 s).sub (hF2 t)
    rw [e1, e2, ← hG.memLp_two.ofReal_variance_eq, ← hd.ofReal_variance_eq,
      variance_coord_sub_of_bridge hF2 hmarg]
  rw [lpSemimetric, key, centredL2Dist,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (((hF2 s).sub (hF2 t)).aestronglyMeasurable.sub aestronglyMeasurable_const)]
  norm_num

/-- The identity on `(ℝ, N(0, 1))`, indexed by a one-point set, is a Gaussian process. -/
theorem isGaussianProcess_unit_gaussianReal :
    IsGaussianProcess (fun (_ : Unit) (x : ℝ) => x) (gaussianReal 0 1) where
  hasGaussianLaw I := by
    have h : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.hasGaussianLaw_id
    convert h.map (ContinuousLinearMap.pi fun (_ : I) => ContinuousLinearMap.id ℝ ℝ) using 1
    funext ω i
    rfl

/-- **From a tight Brownian bridge to a Gaussian `L₂(P)` semimetric** (the first two sentences
of the proof of Corollary 2.11.12, van der Vaart and Wellner (2023), p. 303). Let `(F t)_{t ∈ T}`
be functions in `L₂(P)` with `sup_t |P F t| ≤ M`, and let `ν` be a tight Borel probability measure
on `ℓ^∞(T)` with the marginals of the `P`-Brownian bridge (centred normal, covariances
`cov(F s, F t)`). Then the `L₂(P)` semimetric `e_P(s, t) = ‖F s − F t‖_{P,2}` is
Gaussian-dominated, with equality: it is the standard deviation semimetric of the Brownian motion
`Z(t) = 𝔾(t) + ξ P F t` on `ℓ^∞(T) × ℝ` under `ν ⊗ N(0, 1)`, which is a centred Gaussian process,
separable in Doob's sense for `e_P`, with bounded and uniformly `e_P`-continuous paths.

The book argues "there exists a tight version of Brownian motion. This means that `e_P` is
Gaussian." Here the separable version is constructed from the tight bridge through Example
1.5.10 (`HasGaussianIncrements.totallyBoundedLpPaths`) and `ρ_P ≤ 2 e_P`; the book's `P F < ∞`
is used only through `sup_t |P F t| < ∞`. -/
theorem isGaussianDominatedBy_eLpNorm_of_tight {T : Type} {F : T → 𝒳 → ℝ}
    (hF2 : ∀ t, MemLp (F t) 2 P) {M : ℝ} (hM : ∀ t, |∫ x, F t x ∂P| ≤ M)
    {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmarg : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[F (c j), F (c l); P])) :
    IsGaussianDominatedBy fun s t => (eLpNorm (F s - F t) 2 P).toReal := by
  classical
  set m : T → ℝ := fun t => ∫ x, F t x ∂P with hmdef
  have hc := isCenteredGaussianProcess_of_bridge hF2 hmarg
  -- Example 1.5.10: total boundedness for `ρ_P` and uniformly continuous paths
  have hinc : HasGaussianIncrements ν := fun s t =>
    ⟨_, _, (hc.isGaussianProcess.hasGaussianLaw_fun_sub (s := s) (t := t)).map_eq_gaussianReal⟩
  obtain ⟨hnetE, hucE⟩ := hinc.totallyBoundedLpPaths htight two_pos
  simp only [lpSemimetric_two_eq_centredL2Dist hF2 hmarg] at hnetE hucE
  -- the semimetric `e_P` and the centred semimetric `ρ_P`, as real functions
  let v : T → Lp ℝ 2 P := fun t => (hF2 t).toLp (F t)
  let σ : PseudoMetricSpace T := PseudoMetricSpace.induced v inferInstance
  have hσ : ∀ s t, σ.dist s t = (eLpNorm (F s - F t) 2 P).toReal := fun s t => by
    change dist (v s) (v t) = _
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  let ρ : T → T → ℝ := fun s t => (centredL2Dist P (F s) (F t)).toReal
  have hfin : ∀ s t, eLpNorm (F s - F t) 2 P ≠ ∞ := fun s t =>
    ((hF2 s).sub (hF2 t)).eLpNorm_ne_top
  have hρfin : ∀ s t, centredL2Dist P (F s) (F t) ≠ ∞ := fun s t =>
    centredL2Dist_ne_top (hF2 s) (hF2 t)
  have hR1 : ∀ s t, ρ s t ≤ 2 * σ.dist s t := fun s t => by
    rw [hσ]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hfin s t))
      (centredL2Dist_le (hF2 s) (hF2 t))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  have hR2 : ∀ s t, σ.dist s t ≤ ρ s t + |m s - m t| := fun s t => by
    rw [hσ]
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hρfin s t, enorm_ne_top⟩)
      (eLpNorm_sub_le_centredL2Dist (P := P) (F s) (F t))
    rwa [ENNReal.toReal_add (hρfin s t) enorm_ne_top, Real.enorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _)] at h
  have hR3 : ∀ s t, |m s - m t| ≤ σ.dist s t := fun s t => by
    rw [hσ]
    have h := ENNReal.toReal_mono (hfin s t) (enorm_integral_sub_le_eLpNorm (hF2 s) (hF2 t))
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  have hR4 : ∀ s t u, ρ s u ≤ ρ s t + ρ u t := fun s t u => by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hρfin s t, hρfin u t⟩)
      (centredL2Dist_triangle (P := P) (F s) (F t) (F u))
    rwa [ENNReal.toReal_add (hρfin s t) (hρfin u t)] at h
  have hnet : ∀ ε : ℝ, 0 < ε → ∃ A : Set T, A.Finite ∧ ∀ t, ∃ a ∈ A, ρ t a < ε := by
    intro ε hε
    obtain ⟨A, hA, hcov⟩ := hnetE (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨A, hA, fun t => (hcov t).imp fun a ⟨ha, h⟩ =>
      ⟨ha, ENNReal.toReal_lt_of_lt_ofReal h⟩⟩
  -- uniform continuity of the bridge paths, for `e_P`
  have huc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, σ.dist s t < δ →
      |z s - z t| < ε := by
    filter_upwards [hucE] with z hz ε hε
    obtain ⟨δ, hδ, hzδ⟩ := hz ε hε
    have hδ1 : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hδ0 : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' hδ1
    refine ⟨(min δ 1).toReal / 2, by positivity, fun s t hst => hzδ s t ?_⟩
    have h1 : ρ s t < (min δ 1).toReal := by linarith [hR1 s t]
    calc centredL2Dist P (F s) (F t) = ENNReal.ofReal (ρ s t) :=
          (ENNReal.ofReal_toReal (hρfin s t)).symm
      _ < ENNReal.ofReal (min δ 1).toReal := (ENNReal.ofReal_lt_ofReal_iff hδ0).2 h1
      _ = min δ 1 := ENNReal.ofReal_toReal hδ1
      _ ≤ δ := min_le_left _ _
  -- the Brownian motion `Z(t) = 𝔾(t) + ξ P F t`
  let μ : Measure (LInf T × ℝ) := ν.prod (gaussianReal 0 1)
  let Z : T → LInf T × ℝ → ℝ := fun t ω => ω.1 t + m t * ω.2
  have hZG : IsGaussianProcess Z μ := by
    have hW := isGaussianProcess_sumElim_prod hc.isGaussianProcess
      isGaussianProcess_unit_gaussianReal
    have h := isGaussianProcess_linComb hW (fun t => ![1, m t])
      (fun t => ![Sum.inl t, Sum.inr ()])
    convert h using 2 with t ω
    simp [Fin.sum_univ_two, Z]
  have hmem1 : ∀ t, MemLp (fun z : LInf T => z t) 2 ν := fun t =>
    (hc.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hmem2 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hZ0 : ∀ t, ∫ ω, Z t ω ∂μ = 0 := by
    intro t
    have h1 := hc.integral_eq_zero t
    simp only at h1
    rw [integral_add (((hmem1 t).comp_fst _).integrable one_le_two)
      ((((hmem2.comp_snd ν).integrable one_le_two)).const_mul (m t)),
      integral_fun_fst (fun z : LInf T => z t), integral_const_mul,
      integral_fun_snd (fun x : ℝ => x), integral_id_gaussianReal, h1]
    simp
  have hZvar : ∀ s t, σ.dist s t = √(variance (fun ω => Z s ω - Z t ω) μ) := by
    intro s t
    have hsplit : (fun ω : LInf T × ℝ => Z s ω - Z t ω) =
        fun ω => (fun z : LInf T => z s - z t) ω.1 + (fun x : ℝ => (m s - m t) * x) ω.2 := by
      funext ω
      simp only [Z]
      ring
    have hd : MemLp (fun x => F s x - F t x) 2 P := (hF2 s).sub (hF2 t)
    have hv := variance_add_prod (μ := ν) (ν := gaussianReal 0 1)
      (X := fun z : LInf T => z s - z t) (Y := fun x : ℝ => (m s - m t) * x)
      ((hmem1 s).sub (hmem1 t)) (hmem2.const_mul _)
    rw [hsplit, show μ = ν.prod (gaussianReal 0 1) from rfl, hv,
      variance_coord_sub_of_bridge hF2 hmarg, variance_const_mul,
      variance_fun_id_gaussianReal, variance_eq_sub hd, hσ,
      eLpNorm_two_toReal_eq_sqrt ((hF2 s).sub (hF2 t))]
    have hint : ∫ x, (F s x - F t x) ∂P = m s - m t :=
      integral_sub ((hF2 s).integrable one_le_two) ((hF2 t).integrable one_le_two)
    rw [hint]
    congr 1
    simp only [Pi.pow_apply, Pi.sub_apply, NNReal.coe_one]
    ring
  -- paths of `Z`
  have hpath : ∀ᵐ ω ∂μ, @UniformContinuous T ℝ σ.toUniformSpace _ (fun t => Z t ω) ∧
      BddAbove (range fun t => |Z t ω|) := by
    have hae : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, σ.dist s t < δ →
        |ω.1 s - ω.1 t| < ε :=
      QuasiMeasurePreserving.ae (measurePreserving_fst (μ := ν)
        (ν := gaussianReal 0 1)).quasiMeasurePreserving huc
    filter_upwards [hae] with ω hω
    let _ : PseudoMetricSpace T := σ
    refine ⟨Metric.uniformContinuous_iff.2 fun ε hε => ?_, ⟨‖ω.1‖ + M * |ω.2|, ?_⟩⟩
    · obtain ⟨δ, hδ, hδε⟩ := hω (ε / 2) (by positivity)
      refine ⟨min δ (ε / (2 * (|ω.2| + 1))), lt_min hδ (by positivity), fun s t hst => ?_⟩
      have h1 := hδε s t (hst.trans_le (min_le_left _ _))
      have h2 : σ.dist s t < ε / (2 * (|ω.2| + 1)) := hst.trans_le (min_le_right _ _)
      have h3 : |m s - m t| * |ω.2| ≤ ε / (2 * (|ω.2| + 1)) * (|ω.2| + 1) := by
        have := hR3 s t
        have h0 : 0 ≤ |ω.2| := abs_nonneg _
        nlinarith [abs_nonneg (m s - m t)]
      have h4 : ε / (2 * (|ω.2| + 1)) * (|ω.2| + 1) = ε / 2 := by
        field_simp
      rw [Real.dist_eq]
      calc |Z s ω - Z t ω| = |(ω.1 s - ω.1 t) + (m s - m t) * ω.2| := by
            simp only [Z]; ring_nf
        _ ≤ |ω.1 s - ω.1 t| + |m s - m t| * |ω.2| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := by ring
    · rintro _ ⟨t, rfl⟩
      have h1 : |ω.1 t| ≤ ‖ω.1‖ := by
        rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero ω.1 t
      have h2 : |m t * ω.2| ≤ M * |ω.2| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM t) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  -- Doob separability
  obtain ⟨D, hD, happrox⟩ := exists_countable_approx_of_nets ρ σ.dist m hR4 hR2 hnet
  have hsep : ∃ D : Set T, D.Countable ∧ ∀ᵐ ω ∂μ, ∀ t, ∃ u : ℕ → T, (∀ n, u n ∈ D) ∧
      Tendsto u atTop (@nhds T σ.toUniformSpace.toTopologicalSpace t) ∧
      Tendsto (fun n => Z (u n) ω) atTop (𝓝 (Z t ω)) := by
    refine ⟨D, hD, ?_⟩
    filter_upwards [hpath] with ω hω t
    let _ : PseudoMetricSpace T := σ
    obtain ⟨u, huD, hu⟩ := happrox t
    have hut : Tendsto u atTop (𝓝 t) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h3 : Tendsto (fun n : ℕ => 3 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have h4 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
        rw [mul_zero] at h4
        exact h4.congr fun n => by ring
      exact squeeze_zero (fun n => dist_nonneg) hu h3
    exact ⟨u, huD, hut, (hω.1.continuous.tendsto t).comp hut⟩
  exact ⟨σ, LInf T × ℝ, inferInstance, μ, inferInstance, Z, hZG, hZ0, hZvar,
    fun s t => (hσ s t).ge, hsep, hpath⟩

end PreGaussian

/-! ### Donsker classes are pre-Gaussian -/

section DonskerPreGaussian

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **A Donsker class is pre-Gaussian** (van der Vaart and Wellner (2023), §2.1.2, p. 138: the
limit of the empirical process is a tight Brownian bridge), for measurable members in `L₂(P)`:
the tight limit law of `𝔾ₙ` has the Brownian-bridge marginals (multivariate central limit
theorem and uniqueness of weak limits). -/
theorem IsDonsker.isPreGaussian {𝓕 : Set (𝒳 → ℝ)} (h : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) : IsPreGaussian P 𝓕 := by
  obtain ⟨hB, ν, hν, htight, hw⟩ := h
  refine ⟨ν, hν, htight, fun k φ => ?_⟩
  rw [(hw.map (continuous_coordVec φ)).unique (weakConv_coordVec_empProcLInfOf hB hFm hf2 φ)]
  congr 1
  ext j l
  simp only [empiricalCovMatrix, Matrix.of_apply]
  have := covariance_map (μ := canonLaw P) (Z := canonSample 0)
    (hFm _ (φ j).2).aestronglyMeasurable (hFm _ (φ l).2).aestronglyMeasurable
    (measurable_canonSample 0).aemeasurable
  rw [map_canonSample] at this
  exact this.symm

end DonskerPreGaussian

/-! ### Corollary 2.11.12 -/

section Corollary

variable {𝒳 : Type} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **A pre-Gaussian class has a Gaussian `L₂(P)` semimetric** (proof of Corollary 2.11.12,
van der Vaart and Wellner (2023), p. 303): if `𝓕 ⊆ L₂(P)` is pre-Gaussian and
`sup_{f ∈ 𝓕} |P f| ≤ M`, then `e_P(f, g) = ‖f − g‖_{P,2}` is Gaussian-dominated (it is the
standard deviation semimetric of a separable Brownian motion with bounded, uniformly
`e_P`-continuous paths). See `isGaussianDominatedBy_eLpNorm_of_tight`. -/
theorem IsPreGaussian.isGaussianDominatedBy {𝓕 : Set (𝒳 → ℝ)} (h : IsPreGaussian P 𝓕)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    IsGaussianDominatedBy fun f g : 𝓕 =>
      (eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P).toReal := by
  obtain ⟨ν, hν, htight, hmarg⟩ := h
  exact isGaussianDominatedBy_eLpNorm_of_tight (F := fun f : 𝓕 => (f : 𝒳 → ℝ))
    (fun f => hf2 f f.2) (fun f => hM f f.2) htight hmarg

/-- **Corollary 2.11.12** (van der Vaart and Wellner (2023), p. 303), with the book's hypotheses.
Let `𝓕` be a pre-Gaussian class (`IsPreGaussian`) of measurable functions in `L₂(P)` with a
measurable envelope `G ≥ |f|` that has a weak second moment, `x² P(G > x) → 0`. Suppose there is
a Gaussian-dominated `ρ` on `𝓕` such that for every `ρ`-ball `{f : ρ(f, t) < r}` and every
`ε > r` there is a measurable majorant `D` of `sup_{f, g} |f − g|` over the ball with
`sup_{x>0} x² P(D > x) ≤ ε²` (`hball`). Then `𝓕` is `P`-Donsker.

Deviations: `𝓕 ⊆ L₂(P)` (`hf2`) is stated explicitly (the book's pre-Gaussianity presupposes
it); the ball condition is the form of `isDonsker_of_gaussianDominated` (a measurable majorant,
balls of every radius `r < ε`); Proposition 2.2.21 is the explicit hypothesis `hcrit`. The
book's `P F < ∞` follows from the weak second moment. -/
theorem isDonsker_of_isPreGaussian (hcrit : GaussianContinuityMajorizingCriterion)
    {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGm : Measurable G) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGw : HasWeakSecondMoment P G) (hpg : IsPreGaussian P 𝓕)
    (ρ : 𝓕 → 𝓕 → ℝ) (hρ : IsGaussianDominatedBy ρ)
    (hball : ∀ (t : 𝓕) (r ε : ℝ), 0 < r → r < ε → ∃ D : 𝒳 → ℝ, Measurable D ∧
      (∀ y (f g : 𝓕), ρ f t < r → ρ g t < r → |(f : 𝒳 → ℝ) y - (g : 𝒳 → ℝ) y| ≤ D y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * P {y | x < D y} ≤ ENNReal.ofReal (ε ^ 2)) :
    IsDonsker P 𝓕 := by
  refine isDonsker_of_gaussianDominated hcrit hFm hf2 hGm hG hGw
    (hpg.isGaussianDominatedBy hf2 (M := ∫ z, G z ∂P) fun f hf => ?_) ρ hρ hball
  have hG0 : ∀ z, 0 ≤ G z := fun z => (abs_nonneg _).trans (hG f hf z)
  have hGi : Integrable G P := integrable_of_hasWeakSecondMoment hGm hG0 hGw
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hGi (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact hG f hf z)

end Corollary

/-! ### Non-vacuity -/

section Examples

/-- A singleton `{f}` with `f` measurable and in `L₂(P)` is pre-Gaussian (it is Donsker,
`isDonsker_singleton`). For `Var_P f > 0` the Brownian bridge is a nondegenerate normal
variable. -/
theorem isPreGaussian_singleton {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hfm : Measurable f) (hf2 : MemLp f 2 P) :
    IsPreGaussian P ({f} : Set (𝒳 → ℝ)) :=
  (isDonsker_singleton hfm hf2).isPreGaussian (fun g hg => by rw [hg]; exact hfm)
    fun g hg => by rw [hg]; exact hf2

/-- **Non-vacuity of Corollary 2.11.12 from pre-Gaussianity** (`isDonsker_of_isPreGaussian`):
all hypotheses hold for the class `{1_{true}}` under the uniform law on `Bool`, whose Brownian
bridge is the nondegenerate normal law `N(0, 1/4)` (pre-Gaussianity by
`isPreGaussian_singleton`), with `ρ = 0`. Proposition 2.2.21 is taken as a hypothesis, as in the
corollary. -/
theorem isDonsker_of_isPreGaussian_singleton_example
    (hcrit : GaussianContinuityMajorizingCriterion) :
    IsDonsker boolLaw ({fun b : Bool => if b then (1 : ℝ) else 0} : Set (Bool → ℝ)) := by
  set f : Bool → ℝ := fun b => if b then (1 : ℝ) else 0 with hfdef
  have hf01 : ∀ b, 0 ≤ f b ∧ f b ≤ 1 := fun b => by cases b <;> simp [hfdef]
  have heq : ∀ g ∈ ({f} : Set (Bool → ℝ)), g = f := fun g hg => hg
  have hf2 : MemLp f 2 boolLaw :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun b => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 b).1]; exact (hf01 b).2)
  refine isDonsker_of_isPreGaussian hcrit (G := f)
    (fun g hg => by rw [heq g hg]; exact measurable_of_finite _)
    (fun g hg => by rw [heq g hg]; exact hf2)
    (measurable_of_finite _) (fun g hg z => by rw [heq g hg, abs_of_nonneg (hf01 z).1])
    ?_ (isPreGaussian_singleton (measurable_of_finite _) hf2) (fun _ _ => 0)
    (isGaussianDominatedBy_of_nonpos fun _ _ => le_rfl) (fun t r ε hr hrε => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with x hx
    have : {z | (x : ℝ) < f z} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hf01 z).2.trans (by exact_mod_cast hx)
    rw [this, measure_empty, mul_zero]
  · refine ⟨fun _ => 0, measurable_const, fun y g h _ _ => ?_, fun x hx => ?_⟩
    · rw [heq g g.2, heq h h.2, sub_self, abs_zero]
    · have : {y : Bool | x < (fun _ => (0 : ℝ)) y} = ∅ := by
        ext y; simp [hx.le.not_gt]
      rw [this, measure_empty, mul_zero]
      exact zero_le

end Examples

end EmpiricalProcess
