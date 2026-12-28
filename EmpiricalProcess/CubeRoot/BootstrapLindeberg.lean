/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.CubeRoot.BootstrapTightness
import EmpiricalProcess.Bootstrap.FiniteDim
import EmpiricalProcess.Bootstrap.InProbability
import EmpiricalProcess.Statistics.Permutation

/-!
# Cattaneo, Jansson and Nagasawa (2020): Lemma A.9

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, and its Supplemental Material (online appendix;
Lemma A.9 and its proof are on pp. 8–9). Condition CRA is stated on p. 2209.

## A conditional Lindeberg–Feller theorem for resampled sums

Given numbers `yₙ₁, …, yₙₙ ∈ ℝᵈ` (a row of a triangular array, possibly random), Efron's
resampling draws `I : Fin n → Fin n` uniformly and forms `n^{-1/2} ∑ⱼ y_{n, I j}`, whose law is
`resampledLaw yₙ`. Given the data, the summands are i.i.d. with the empirical law of the row, so
the Lindeberg–Feller theorem applies conditionally. Here it is proved directly:

* `tendsto_dBL_resampledLaw`: for a deterministic sequence of rows of sizes `Nⱼ → ∞` with
  `∑ᵢ yⱼᵢ = 0`, empirical second moments `Nⱼ⁻¹ ∑ᵢ yⱼᵢ yⱼᵢ′ → S` and
  `maxᵢ ‖yⱼᵢ‖ = o(√Nⱼ)`, the resampled laws converge to `N(0, S)` in the bounded Lipschitz
  distance. The characteristic function factorizes as `ψⱼ(t)^{Nⱼ}`
  (`charFun_resampledLaw`), and the library's `tendsto_mean_exp_pow_of_tendsto`
  (`EmpiricalProcess.Statistics.Permutation`) is the triangular-array limit.
* `condWeakConvOuterProb_resampledLaw`: **the conditional Lindeberg–Feller theorem for
  resampled sums**: if the rows are random, measurable, centered, with
  `n⁻¹ ∑ᵢ yₙᵢ yₙᵢ′ → S` in probability and `P(maxᵢ ‖yₙᵢ‖ > η√n) → 0` for every `η > 0`, then the
  resampled laws converge to `N(0, S)` conditionally in probability (`CondWeakConvOuterProb`,
  `d_BL` in outer probability). The proof extracts from every subsequence a further subsequence
  along which the hypotheses hold almost surely (`exists_subseq_ae_eventually_notMem`) and
  applies the deterministic theorem path by path. The condition on the maximum is the
  conditional Lindeberg condition: it is implied by the conditional Lindeberg condition
  `n⁻¹ ∑ᵢ ‖yₙᵢ‖² 1{‖yₙᵢ‖ > η√n} →_P 0` and by the Lyapunov condition of the paper,
  `n⁻² ∑ᵢ ‖yₙᵢ‖⁴ →_P 0`.

## Lemma A.9

Data `z₁, z₂, …` (`X i : Ω → 𝒳`) have law `P` each; `M̂ₙ(θ) = n⁻¹∑_{i<n} mₙ(zᵢ, θ)`, and the
bootstrap criterion is `M̂*ₙ(θ) = n⁻¹∑_{j<n} mₙ(z_{w j}, θ)` for the index map
`w : Fin n → Fin n`, uniform given the data. The bootstrap process is
`G̃*ₙ(s) = rₙ²((M̂*ₙ − M̂ₙ)(θ̂ₙ + s/rₙ) − (M̂*ₙ − M̂ₙ)(θ̂ₙ))1{θ̂ₙ + s/rₙ ∈ Θ}`
(`localize Θ rₙ θ̂ₙ (M̂*ₙ − M̂ₙ)`, the process `G̃*ₙ` of the paper, p. 8; with `nqₙ = rₙ³` it is
`n^{-1/2}∑ⱼ ψ̂ₙ(z*ⱼ; s)`). `CubeRoot.condWeakConvOuterProb_bootLocProc_coordVec` is
**Lemma A.9**: its
finite-dimensional laws given the data converge in probability to the centered Gaussian laws with
covariance `C₀`. The proof is that of the paper: the covariance `n⁻¹∑ᵢ ψ̂ₙ(zᵢ; s)ψ̂ₙ(zᵢ; t)`
converges to `C₀(s, t)` in probability, and the conditional Lindeberg condition holds.

## Literature input

The paper (p. 8) uses "Pollard (1989, Theorem 4.2)" for the uniform law of large numbers
`rₙqₙ(ℙₙ − P)[{mₙ(·, θ + s/rₙ) − mₙ(·, θ)}{mₙ(·, θ + t/rₙ) − mₙ(·, θ)}] = o_P(1)` at the random
`θ = θ̂ₙ`. (D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4 (1989), 341–354,
Theorem 4.2: for a manageable class with envelope `F`, `E* sup_f |ℙₙ f − P f| ≤ C √(E F²/n)`.
The products `(mₙ(·, θ₁) − mₙ(·, θ₀))(mₙ(·, θ₂) − mₙ(·, θ₀))`, `θ₁, θ₂ ∈ Θ₀^δ`, form a manageable
class with envelope `(d̄ₙ^δ)²` when the classes `𝒟ₙ^δ` of Condition CRA (iii) are manageable,
by the stability of manageability under products, D. Pollard, *Empirical Processes: Theory and
Applications*, NSF-CBMS Regional Conference Series 2 (1990), §5.) Manageability is not defined
in this library, so the inequality for these product classes at `δ = R/rₙ` is the hypothesis
`hmaxP`, with the measurability conditions under which Pollard's theorem holds left implicit as
in the paper. Its right side is `Cₚ √(E[d̄ₙ^{R/rₙ}(z)⁴]/n)`, which is `o(1/(rₙqₙ))` by the
moment part of Condition CRA (iv) (`hlyap`).

## Hypotheses compared with the paper

* Condition CRA (iii): `d̄ₙ^δ` (`dbar`) is a measurable envelope of `𝒟ₙ^δ` (`hd`, `hdm`);
  the moment and manageability parts enter only through `hmaxP`.
* Condition CRA (iv): `q³ₙrₙ⁻¹E[d̄ₙ^{R/rₙ}(z)⁴] → 0` (`hlyap`, with finiteness `hd4`), and the
  covariance display in the form `hcovu`: for every `R > 0`,
  `rₙqₙE[(mₙ(z, θ + s/rₙ) − mₙ(z, θ))(mₙ(z, θ + t/rₙ) − mₙ(z, θ))] → C₀(s, t)` uniformly in
  `‖θ − θ₀‖ ≤ R/rₙ`. This is the paper's display with `δₙ = R/rₙ` after the change of variables
  `s ↦ s/R`: the paper gives the limit `R C₀(s/R, t/R)`, and comparing with `δₙ = 1/rₙ` at
  `θ = θ₀` gives `R C₀(s/R, t/R) = C₀(s, t)`. The positivity condition on `C₀` is not needed.
* `rₙ(θ̂ₙ − θ₀) = O_P(1)` (`hrate`) and `sup_{‖s‖ ≤ K} |Ĝₙ(s) + Qₙ(s)| = o_P(√n)` (`hGQ`; note
  `Ĝₙ + Qₙ = localize Θ rₙ θ₀ M̂ₙ`), as in the statement of Lemma A.9.
* `rₙ → ∞` (`hr`), `nqₙ = rₙ³` eventually (`hrq`), `qₙ > 0` eventually (`hq`), `θ₀` interior
  (`hint`).

## Non-vacuity

* `condWeakConvOuterProb_resampledLaw_example`: the conditional Lindeberg–Feller theorem with
  the nondegenerate limit `N(0, 1)`.
* `condWeakConvOuterProb_bootLocProc_coordVec_example`: Lemma A.9 in a degenerate model (zero
  criterion); a nondegenerate instance needs Pollard's inequality `hmaxP` for a concrete model.

## Deviations

* `Θ` lies in a real normed space `E` (the paper: `ℝᵈ`).
* Measurability, implicit in the paper, is assumed where the subsequence argument needs it: the
  criterion is jointly measurable (`hmj`), `Θ` (`hΘ`), `θ̂ₙ` (`hθhat`) and the data (`hX`) are
  measurable. The data need only have the common law `P` (`hlaw`); independence enters only
  through `hmaxP`.
* The conclusion is stated for each finite set of points `c : Fin d → E` with the conditional
  laws of the vectors `(G̃*ₙ(c j))ⱼ`, which is the paper's "conditional weak convergence in
  probability of finite-dimensional projections".
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ENNReal Matrix

/-! ### Resampled sums -/

section Resampled

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The normalized resampled sum `n^{-1/2} ∑ⱼ y_{I j}` of a row `y : Fin n → ℝᵈ` for the index
map `I : Fin n → Fin n`. -/
noncomputable def resampledSum {n : ℕ} (y : Fin n → V) (I : Fin n → Fin n) : V :=
  (√(n : ℝ))⁻¹ • ∑ j, y (I j)

/-- The **resampling law** of the row `y`: the law of `resampledSum y I` for `I` uniform on
`Fin n → Fin n`, i.e. of `n^{-1/2}` times the sum of `n` independent draws from the empirical
law of `y₀, …, y_{n-1}`. -/
noncomputable def resampledLaw {n : ℕ} (y : Fin n → V) : Measure V := unifLaw (resampledSum y)

instance {n : ℕ} (y : Fin n → V) : IsProbabilityMeasure (resampledLaw y) :=
  haveI : Nonempty (Fin n → Fin n) := ⟨id⟩
  isProbabilityMeasure_unifLaw _

/-- The characteristic function of the resampling law factorizes as `ψ(t)ⁿ`, with
`ψ(t) = n⁻¹ ∑ₘ exp (i ⟪yₘ/√n, t⟫)`. -/
theorem charFun_resampledLaw {n : ℕ} (y : Fin n → V) (t : V) :
    charFun (resampledLaw y) t =
      ((n : ℂ)⁻¹ * ∑ m : Fin n,
        Complex.exp (⟪(√(n : ℝ))⁻¹ • y m, t⟫ * Complex.I)) ^ n := by
  rw [resampledLaw, charFun_unifLaw]
  have h : ∀ J : Fin n → Fin n, Complex.exp (⟪resampledSum y J, t⟫ * Complex.I) =
      ∏ j, Complex.exp (⟪(√(n : ℝ))⁻¹ • y (J j), t⟫ * Complex.I) := by
    intro J
    rw [resampledSum, Finset.smul_sum, sum_inner, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (m : Fin n) =>
    Complex.exp (⟪(√(n : ℝ))⁻¹ • y m, t⟫ * Complex.I))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    mul_pow, Nat.cast_pow, inv_pow]

/-- A limit of empirical second-moment matrices is positive semidefinite. -/
theorem posSemidef_of_tendsto_secondMoment {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ}
    {y : ∀ j, Fin (N j) → V} {S : Matrix (Fin d) (Fin d) ℝ}
    (hcov : ∀ a b, Tendsto (fun j => (N j : ℝ)⁻¹ * ∑ i, y j i a * y j i b) l (𝓝 (S a b))) :
    S.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact tendsto_nhds_unique (hcov b a) ((hcov a b).congr fun j => by
      simp only [mul_comm (y j _ a)])
  · have h : Tendsto (fun j => ∑ a, ∑ b, x a * ((N j : ℝ)⁻¹ * ∑ i, y j i a * y j i b) * x b)
        l (𝓝 (∑ a, ∑ b, x a * S a b * x b)) :=
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        ((hcov a b).const_mul (x a)).mul_const (x b)
    have hq : star x ⬝ᵥ (S *ᵥ x) = ∑ a, ∑ b, x a * S a b * x b := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hq]
    refine ge_of_tendsto h (Eventually.of_forall fun j => ?_)
    set c : ℝ := (N j : ℝ)⁻¹ with hc
    have : ∑ a, ∑ b, x a * (c * ∑ i, y j i a * y j i b) * x b =
        c * ∑ i, (∑ a, x a * y j i a) ^ 2 := by
      calc ∑ a, ∑ b, x a * (c * ∑ i, y j i a * y j i b) * x b
          = ∑ a, ∑ b, ∑ i, c * (x a * y j i a) * (x b * y j i b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ = ∑ a, ∑ i, ∑ b, c * (x a * y j i a) * (x b * y j i b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i, ∑ a, ∑ b, c * (x a * y j i a) * (x b * y j i b) := Finset.sum_comm
        _ = c * ∑ i, (∑ a, x a * y j i a) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
    rw [this]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- **The resampling CLT for deterministic triangular arrays** along sizes `Nⱼ → ∞`: if the rows
`yⱼ : Fin Nⱼ → ℝᵈ` are centered, `∑ᵢ yⱼᵢ = 0`, their empirical second moments converge,
`Nⱼ⁻¹ ∑ᵢ yⱼᵢ yⱼᵢ′ → S`, and `maxᵢ ‖yⱼᵢ‖ = o(√Nⱼ)`, then the resampling laws converge to
`N(0, S)` in the bounded Lipschitz distance. (Given the row, the resampled sum is a normalized
sum of `Nⱼ` i.i.d. draws from the empirical law of the row, with mean zero and covariance
`Nⱼ⁻¹ ∑ᵢ yⱼᵢ yⱼᵢ′`; this is the Lindeberg–Feller theorem for that array, proved here through
the characteristic functions and Lévy's continuity theorem. `S` is positive semidefinite as a
limit of second-moment matrices.) -/
theorem tendsto_dBL_resampledLaw {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {y : ∀ j, Fin (N j) → V} {S : Matrix (Fin d) (Fin d) ℝ}
    (hc : ∀ j, ∑ i, y j i = 0)
    (hcov : ∀ a b, Tendsto (fun j => (N j : ℝ)⁻¹ * ∑ i, y j i a * y j i b) atTop (𝓝 (S a b)))
    (hmax : ∀ η > 0, ∀ᶠ j in atTop, ∀ i, ‖y j i‖ ≤ η * √(N j : ℝ)) :
    Tendsto (fun j => dBL (resampledLaw (y j)) (multivariateGaussian 0 S)) atTop (𝓝 0) := by
  have hS : S.PosSemidef := posSemidef_of_tendsto_secondMoment hcov
  have hconv : Tendsto (β := ProbabilityMeasure V)
      (fun j => ⟨resampledLaw (y j), inferInstance⟩) atTop
      (𝓝 ⟨multivariateGaussian 0 S, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    simp only [ProbabilityMeasure.coe_mk]
    rw [charFun_multivariateGaussian hS, inner_zero_right]
    set a : ∀ j, Fin (N j) → ℝ := fun j m => ⟪(√(N j : ℝ))⁻¹ • y j m, t⟫ with ha
    have hlim := tendsto_mean_exp_pow_of_tendsto (a := a) (σ2 := t.ofLp ⬝ᵥ S *ᵥ t.ofLp) hN
      (hN.eventually_gt_atTop 0)
      (fun j => by
        simp only [ha, ← sum_inner, ← Finset.smul_sum, hc j, smul_zero, inner_zero_left])
      ?_ ?_
    · have hfun : ∀ j, charFun (resampledLaw (y j)) t =
          ((N j : ℂ)⁻¹ * ∑ m, Complex.exp (a j m * Complex.I)) ^ N j :=
        fun j => charFun_resampledLaw _ _
      simp_rw [hfun]
      convert hlim using 3
      push_cast
      ring
    · have hq : ∀ j, ∑ m, a j m ^ 2 =
          ∑ p, ∑ q, t p * t q * ((N j : ℝ)⁻¹ * ∑ i, y j i p * y j i q) := by
        intro j
        have hsq : (√(N j : ℝ)) ^ 2 = N j := Real.sq_sqrt (Nat.cast_nonneg _)
        have h1 : ∀ m, a j m ^ 2 = (N j : ℝ)⁻¹ * ⟪y j m, t⟫ ^ 2 := by
          intro m
          simp only [ha, inner_smul_left, RCLike.conj_to_real, mul_pow, inv_pow, hsq]
        calc ∑ m, a j m ^ 2
            = ∑ m, ∑ p, ∑ q, (N j : ℝ)⁻¹ * (t p * t q * (y j m p * y j m q)) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [h1, inner_sq_eq_sum, Finset.mul_sum]
              simp_rw [Finset.mul_sum]
          _ = ∑ p, ∑ m, ∑ q, (N j : ℝ)⁻¹ * (t p * t q * (y j m p * y j m q)) :=
              Finset.sum_comm
          _ = ∑ p, ∑ q, ∑ m, (N j : ℝ)⁻¹ * (t p * t q * (y j m p * y j m q)) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              ring
      simp_rw [hq]
      have : t.ofLp ⬝ᵥ S *ᵥ t.ofLp = ∑ p, ∑ q, t p * t q * S p q := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
      rw [this]
      refine (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ =>
        (hcov p q).const_mul _).congr' ?_
      filter_upwards [hN.eventually_gt_atTop 0] with j hj
      rw [div_self (by exact_mod_cast hj.ne'), one_mul]
    · intro δ hδ
      have hη : 0 < δ / (‖t‖ + 1) := by positivity
      filter_upwards [hmax _ hη, hN.eventually_gt_atTop 0] with j hj hpos m
      have hs : 0 < √(N j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
      calc |a j m| ≤ ‖(√(N j : ℝ))⁻¹ • y j m‖ * ‖t‖ := abs_real_inner_le_norm _ _
        _ = (√(N j : ℝ))⁻¹ * ‖y j m‖ * ‖t‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
        _ ≤ (√(N j : ℝ))⁻¹ * (δ / (‖t‖ + 1) * √(N j : ℝ)) * (‖t‖ + 1) := by
            gcongr
            · exact hj m
            · linarith
        _ = δ := by field_simp
  have h := (tendsto_iff_tendsto_dBL (μ := (⟨multivariateGaussian 0 S, inferInstance⟩ :
    ProbabilityMeasure V))).1 hconv
  exact h

end Resampled

/-! ### The conditional theorem -/

section Conditional

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Convergence in probability from almost sure convergence along a further subsequence of
every subsequence, for measurable real maps (the easy half of Lemma 1.9.2 (ii) of van der Vaart
and Wellner (2023), p. 53, in the measurable case). -/
theorem tendsto_measure_lt_of_forall_subseq_ae [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ}
    (hYm : ∀ n, Measurable (Y n))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Y (φ (ψ n)) ω) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < Y n ω}) atTop (𝓝 0) := by
  by_contra hne
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ᶠ n in atTop, δ < μ {ω | ε < Y n ω} := by
    rw [ENNReal.tendsto_nhds_zero] at hne
    push Not at hne
    exact hne
  obtain ⟨φ, hφ, hφδ⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, -, hψ⟩ := h φ hφ
  have hm := tendstoInMeasure_of_tendsto_ae (g := fun _ => (0 : ℝ))
    (fun n => (hYm (φ (ψ n))).aestronglyMeasurable) hψ
  have h0 := hm (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  have hle : ∀ n, δ ≤ μ {ω | ENNReal.ofReal ε ≤ edist (Y (φ (ψ n)) ω) 0} := fun n =>
    (hφδ (ψ n)).le.trans (measure_mono fun ω (hω : ε < Y _ ω) => by
      show ENNReal.ofReal ε ≤ edist (Y (φ (ψ n)) ω) 0
      rw [edist_dist, Real.dist_eq, sub_zero]
      exact ENNReal.ofReal_le_ofReal (hω.le.trans (le_abs_self _)))
  exact absurd (ge_of_tendsto' h0 hle) (not_le.2 hδ)

/-- **The conditional Lindeberg–Feller theorem for resampled sums.** Let `yₙ : Ω → Fin n → ℝᵈ`
be measurable random rows, centered, `∑ᵢ yₙᵢ = 0`, with empirical second moments converging in
probability, `n⁻¹ ∑ᵢ yₙᵢ yₙᵢ′ →_P S`, and the conditional Lindeberg condition in the form
`P(maxᵢ ‖yₙᵢ‖ > η√n) → 0` for every `η > 0`. Then the resampling laws converge to `N(0, S)`
conditionally in probability: `d_BL(resampledLaw yₙ, N(0, S)) → 0` in outer probability.

This is the bootstrap form of the Lindeberg–Feller theorem: given the data, the resampled sum
is a normalized sum of `n` i.i.d. draws from the empirical law of the row. The proof applies
`tendsto_dBL_resampledLaw` along almost every path of a further subsequence of every
subsequence (`exists_subseq_ae_eventually_notMem`).

Non-vacuity: `condWeakConvOuterProb_resampledLaw_example` (nondegenerate limit `N(0, 1)`). -/
theorem condWeakConvOuterProb_resampledLaw [IsFiniteMeasure μ] {y : ∀ n, Ω → Fin n → V}
    (hym : ∀ n, Measurable (y n)) (hc : ∀ n ω, ∑ i, y n ω i = 0)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (hcov : ∀ a b, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω |
      ε < |(n : ℝ)⁻¹ * ∑ i, y n ω i a * y n ω i b - S a b|}) atTop (𝓝 0))
    (hmax : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => μ {ω | ∃ i, η * √(n : ℝ) < ‖y n ω i‖})
      atTop (𝓝 0)) :
    CondWeakConvOuterProb μ (fun n ω => resampledLaw (y n ω)) atTop
      (multivariateGaussian 0 S) := by
  rw [condWeakConvOuterProb_iff]
  intro ε hε
  have hYm : ∀ n, Measurable fun ω => dBL (resampledLaw (y n ω)) (multivariateGaussian 0 S) := by
    intro n
    have : Nonempty (Fin n → Fin n) := ⟨id⟩
    have hL := (lipschitzWith_dBL_unifLaw (W := Fin n → Fin n) (B := V)
      (multivariateGaussian 0 S)).continuous.measurable
    refine hL.comp ?_
    refine measurable_pi_iff.2 fun I => ?_
    exact (Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply (I j)).comp (hym n)).const_smul ((√(n : ℝ))⁻¹)
  refine tendsto_measure_lt_of_forall_subseq_ae hYm (fun φ hφ => ?_) hε
  let A : (Fin d × Fin d × ℕ) ⊕ ℕ → ℕ → Set Ω := Sum.elim
    (fun p n => {ω | 1 / ((p.2.2 : ℝ) + 1) <
      |(n : ℝ)⁻¹ * ∑ i, y n ω i p.1 * y n ω i p.2.1 - S p.1 p.2.1|})
    (fun j n => {ω | ∃ i, 1 / ((j : ℝ) + 1) * √(n : ℝ) < ‖y n ω i‖})
  have hA : ∀ k, Tendsto (fun n => μ (A k n)) atTop (𝓝 0) := by
    rintro (⟨a, b, j⟩ | j)
    · exact hcov a b _ (by positivity)
    · exact hmax _ (by positivity)
  obtain ⟨ψ, hψ, hae⟩ := CubeRoot.exists_subseq_ae_eventually_notMem hA hφ
  refine ⟨ψ, hψ, hae.mono fun ω hω => ?_⟩
  have hN : Tendsto (fun n => φ (ψ n)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  refine tendsto_dBL_resampledLaw (N := fun n => φ (ψ n)) (y := fun n => y (φ (ψ n)) ω) hN
    (fun n => hc _ ω) (fun a b => ?_) (fun η hη => ?_)
  · rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt he
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hω (Sum.inl ⟨a, b, j⟩))
    refine ⟨M, fun n hn => ?_⟩
    have h1 := hM n hn
    simp only [A, Sum.elim_inl, mem_ofPred_eq, not_lt] at h1
    rw [Real.dist_eq]
    exact h1.trans_lt hj
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
    filter_upwards [hω (Sum.inr j)] with n hn i
    simp only [A, Sum.elim_inr, mem_ofPred_eq, not_exists, not_lt] at hn
    exact (hn i).trans (mul_le_mul_of_nonneg_right hj.le (Real.sqrt_nonneg _))

end Conditional

/-! ### Tools -/

section Tools

/-- A sequence in `[0, ∞]` tends to `0` if, for every `ρ > 0`, it is eventually at most
`ρ + gₙ` for some `gₙ → 0`. -/
theorem tendsto_zero_of_forall_le_ofReal_add {f : ℕ → ℝ≥0∞}
    (h : ∀ ρ : ℝ, 0 < ρ → ∃ g : ℕ → ℝ≥0∞, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal ρ + g n) : Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨ρ, -, hρ0, hρδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  obtain ⟨g, hg, hfg⟩ := h ρ (ENNReal.ofReal_pos.1 hρ0)
  have hgev := (ENNReal.tendsto_nhds_zero.1 hg) (δ - ENNReal.ofReal ρ) (tsub_pos_of_lt hρδ)
  filter_upwards [hfg, hgev] with n h1 h2
  calc f n ≤ ENNReal.ofReal ρ + g n := h1
    _ ≤ ENNReal.ofReal ρ + (δ - ENNReal.ofReal ρ) := by gcongr
    _ = δ := add_tsub_cancel_of_le hρδ.le

/-- `|ℙₙ((a − c)(b − c)) − P((a − c)(b − c))| ≤ 4β` if the four products `ab, ac, cb, cc`
deviate by at most `β`. -/
theorem abs_mean_mul_sub_integral_le {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {n : ℕ}
    (x : Fin n → 𝒳) {a b c : 𝒳 → ℝ} (hab : Integrable (fun z => a z * b z) P)
    (hac : Integrable (fun z => a z * c z) P) (hcb : Integrable (fun z => c z * b z) P)
    (hcc : Integrable (fun z => c z * c z) P) {β : ℝ}
    (h1 : |(n : ℝ)⁻¹ * ∑ i, a (x i) * b (x i) - ∫ z, a z * b z ∂P| ≤ β)
    (h2 : |(n : ℝ)⁻¹ * ∑ i, a (x i) * c (x i) - ∫ z, a z * c z ∂P| ≤ β)
    (h3 : |(n : ℝ)⁻¹ * ∑ i, c (x i) * b (x i) - ∫ z, c z * b z ∂P| ≤ β)
    (h4 : |(n : ℝ)⁻¹ * ∑ i, c (x i) * c (x i) - ∫ z, c z * c z ∂P| ≤ β) :
    |(n : ℝ)⁻¹ * ∑ i, (a (x i) - c (x i)) * (b (x i) - c (x i)) -
      ∫ z, (a z - c z) * (b z - c z) ∂P| ≤ 4 * β := by
  have hI : ∫ z, (a z - c z) * (b z - c z) ∂P = ∫ z, a z * b z ∂P - ∫ z, a z * c z ∂P -
      ∫ z, c z * b z ∂P + ∫ z, c z * c z ∂P := by
    have hfun : (fun z => (a z - c z) * (b z - c z)) =
        fun z => a z * b z - a z * c z - c z * b z + c z * c z := by
      funext z; ring
    have i1 : Integrable (fun z => a z * b z - a z * c z) P := hab.sub hac
    have i2 : Integrable (fun z => a z * b z - a z * c z - c z * b z) P := i1.sub hcb
    rw [hfun, integral_add i2 hcc, integral_sub i1 hcb, integral_sub hab hac]
  have hS : (n : ℝ)⁻¹ * ∑ i, (a (x i) - c (x i)) * (b (x i) - c (x i)) =
      (n : ℝ)⁻¹ * ∑ i, a (x i) * b (x i) - (n : ℝ)⁻¹ * ∑ i, a (x i) * c (x i) -
        (n : ℝ)⁻¹ * ∑ i, c (x i) * b (x i) + (n : ℝ)⁻¹ * ∑ i, c (x i) * c (x i) := by
    simp only [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hI, hS]
  set u1 := (n : ℝ)⁻¹ * ∑ i, a (x i) * b (x i) - ∫ z, a z * b z ∂P
  set u2 := (n : ℝ)⁻¹ * ∑ i, a (x i) * c (x i) - ∫ z, a z * c z ∂P
  set u3 := (n : ℝ)⁻¹ * ∑ i, c (x i) * b (x i) - ∫ z, c z * b z ∂P
  set u4 := (n : ℝ)⁻¹ * ∑ i, c (x i) * c (x i) - ∫ z, c z * c z ∂P
  have he : (n : ℝ)⁻¹ * ∑ i, a (x i) * b (x i) - (n : ℝ)⁻¹ * ∑ i, a (x i) * c (x i) -
      (n : ℝ)⁻¹ * ∑ i, c (x i) * b (x i) + (n : ℝ)⁻¹ * ∑ i, c (x i) * c (x i) -
      (∫ z, a z * b z ∂P - ∫ z, a z * c z ∂P - ∫ z, c z * b z ∂P + ∫ z, c z * c z ∂P) =
      u1 - u2 - u3 + u4 := by ring
  rw [he]
  have := abs_add_le (u1 - u2 - u3) u4
  have := abs_sub (u1 - u2) u3
  have := abs_sub u1 u2
  linarith

end Tools

/-! ### Lemma A.9 -/

namespace CubeRoot

section BootProc

variable {𝒳 : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bootstrap process `G̃*ₙ(s)` of the online appendix (p. 8) for the data `x : Fin n → 𝒳`
and the index map `w : Fin n → Fin n` of a resample:
`localize Θ r θ̂ (M̂*ₙ − M̂ₙ) s`, with `M̂ₙ(θ) = n⁻¹ ∑ᵢ m(xᵢ, θ)` and
`M̂*ₙ(θ) = n⁻¹ ∑ⱼ m(x_{w j}, θ)`. -/
noncomputable def bootLocProc (Θ : Set E) (r : ℝ) (θh : E) (m : E → 𝒳 → ℝ) {n : ℕ}
    (x : Fin n → 𝒳) (w : Fin n → Fin n) (s : E) : ℝ :=
  localize Θ r θh (sampleMean (fun z θ => m θ z) (fun j => x (w j)) -
    sampleMean (fun z θ => m θ z) x) s

/-- The summand `ψ̂ₙ(xᵢ; s) = n^{-1/2} r² (Dₛ(xᵢ) − ℙₙDₛ) 1{θ̂ + s/r ∈ Θ}`,
`Dₛ = m(·, θ̂ + s/r) − m(·, θ̂)`, of the bootstrap process; when `nqₙ = rₙ³` the factor
`n^{-1/2} rₙ²` is `√(rₙqₙ)` and this is the paper's `ψ̂ₙ(xᵢ; s)` (p. 8). -/
noncomputable def bootSummand (Θ : Set E) (r : ℝ) (θh : E) (m : E → 𝒳 → ℝ) {n : ℕ}
    (x : Fin n → 𝒳) (s : E) (i : Fin n) : ℝ :=
  Θ.indicator (fun _ => (1 : ℝ)) (θh + r⁻¹ • s) * ((√(n : ℝ))⁻¹ * r ^ 2) *
    (m (θh + r⁻¹ • s) (x i) - m θh (x i) -
      (n : ℝ)⁻¹ * ∑ k, (m (θh + r⁻¹ • s) (x k) - m θh (x k)))

variable {Θ : Set E} {r : ℝ} {θh : E} {m : E → 𝒳 → ℝ} {n : ℕ}

/-- The bootstrap process is the normalized resampled sum of the summands `ψ̂ₙ(xᵢ; s)`. -/
theorem bootLocProc_eq (hn : n ≠ 0) (x : Fin n → 𝒳) (w : Fin n → Fin n) (s : E) :
    bootLocProc Θ r θh m x w s = (√(n : ℝ))⁻¹ * ∑ j, bootSummand Θ r θh m x s (w j) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hs : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn'.le]
  set θ1 := θh + r⁻¹ • s with hθ1
  set a : Fin n → ℝ := fun k => m θ1 (x k) - m θh (x k) with ha
  have hc : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k, a k) = ∑ k, a k := by field_simp
  simp only [bootLocProc, bootSummand, localize, ← hθ1]
  by_cases h : θ1 ∈ Θ
  · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
    change r ^ 2 * (_ - _) = _ * ∑ j, (√(n : ℝ))⁻¹ * r ^ 2 * (a (w j) - (n : ℝ)⁻¹ * ∑ k, a k)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hc, ← mul_assoc, ← mul_assoc, hs]
    simp only [Pi.sub_apply, sampleMean, ha, Finset.sum_sub_distrib]
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h]
    simp

/-- The summands are centered: `∑ᵢ ψ̂ₙ(xᵢ; s) = 0`. -/
theorem sum_bootSummand (x : Fin n → 𝒳) (s : E) : ∑ i, bootSummand Θ r θh m x s i = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [bootSummand]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k, (m (θh + r⁻¹ • s) (x k) - m θh (x k))) =
      ∑ k, (m (θh + r⁻¹ • s) (x k) - m θh (x k)) := by
    field_simp
  rw [this, sub_self, mul_zero]

/-- The empirical second moments of the summands:
`n⁻¹ ∑ᵢ ψ̂ₙ(xᵢ; s) ψ̂ₙ(xᵢ; t) = n⁻¹r⁴ ℙₙ(DₛDₜ) − (n^{-1/2}r²ℙₙDₛ)(n^{-1/2}r²ℙₙDₜ)` when
`θ̂ + s/r, θ̂ + t/r ∈ Θ`. -/
theorem mean_bootSummand_mul (hn : n ≠ 0) (x : Fin n → 𝒳) {s t : E}
    (hs : θh + r⁻¹ • s ∈ Θ) (ht : θh + r⁻¹ • t ∈ Θ) :
    (n : ℝ)⁻¹ * ∑ i, bootSummand Θ r θh m x s i * bootSummand Θ r θh m x t i =
      (n : ℝ)⁻¹ * r ^ 4 * ((n : ℝ)⁻¹ * ∑ i, (m (θh + r⁻¹ • s) (x i) - m θh (x i)) *
        (m (θh + r⁻¹ • t) (x i) - m θh (x i))) -
      ((√(n : ℝ))⁻¹ * r ^ 2 * ((n : ℝ)⁻¹ * ∑ k, (m (θh + r⁻¹ • s) (x k) - m θh (x k)))) *
      ((√(n : ℝ))⁻¹ * r ^ 2 * ((n : ℝ)⁻¹ * ∑ k, (m (θh + r⁻¹ • t) (x k) - m θh (x k)))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hsq : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn'.le
  simp only [bootSummand, indicator_of_mem hs, indicator_of_mem ht, one_mul]
  set A : Fin n → ℝ := fun i => m (θh + r⁻¹ • s) (x i) - m θh (x i) with hA
  set B : Fin n → ℝ := fun i => m (θh + r⁻¹ • t) (x i) - m θh (x i) with hB
  change (n : ℝ)⁻¹ * ∑ i, (√(n : ℝ))⁻¹ * r ^ 2 * (A i - (n : ℝ)⁻¹ * ∑ k, A k) *
      ((√(n : ℝ))⁻¹ * r ^ 2 * (B i - (n : ℝ)⁻¹ * ∑ k, B k)) =
    (n : ℝ)⁻¹ * r ^ 4 * ((n : ℝ)⁻¹ * ∑ i, A i * B i) -
      ((√(n : ℝ))⁻¹ * r ^ 2 * ((n : ℝ)⁻¹ * ∑ k, A k)) *
      ((√(n : ℝ))⁻¹ * r ^ 2 * ((n : ℝ)⁻¹ * ∑ k, B k))
  set a := (n : ℝ)⁻¹ * ∑ k, A k with ha
  set b := (n : ℝ)⁻¹ * ∑ k, B k with hb
  have hsumA : ∑ i, A i = n * a := by rw [ha]; field_simp
  have hsumB : ∑ i, B i = n * b := by rw [hb]; field_simp
  have hexp : ∀ i, (√(n : ℝ))⁻¹ * r ^ 2 * (A i - a) * ((√(n : ℝ))⁻¹ * r ^ 2 * (B i - b)) =
      ((√(n : ℝ))⁻¹) ^ 2 * r ^ 4 * (A i * B i - b * A i - a * B i + a * b) := by
    intro i; ring
  simp_rw [hexp]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsumA, hsumB, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_pow, hsq]
  field_simp
  rw [hsq]
  ring

end BootProc

section LemmaA9

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Increments of the localized process at `θ₀` are increments of `M` at `θ̂`:
`L(u + s) − L(u) = r²(M(θ̂ + s/r) − M(θ̂))` for `L = localize Θ r θ₀ M`, `u = r(θ̂ − θ₀)`, when
`θ̂, θ̂ + s/r ∈ Θ`. -/
theorem localize_add_sub_localize {Θ : Set E} {r : ℝ} (hr : r ≠ 0) {θ0 θh : E} (M : E → ℝ)
    (s : E) (hθh : θh ∈ Θ) (hs : θh + r⁻¹ • s ∈ Θ) :
    localize Θ r θ0 M (r • (θh - θ0) + s) - localize Θ r θ0 M (r • (θh - θ0)) =
      r ^ 2 * (M (θh + r⁻¹ • s) - M θh) := by
  have h1 : θ0 + r⁻¹ • (r • (θh - θ0) + s) = θh + r⁻¹ • s := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hr, one_smul]; abel
  have h2 : θ0 + r⁻¹ • (r • (θh - θ0)) = θh := by
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]; abel
  simp only [localize, h1, h2, indicator_of_mem hs, indicator_of_mem hθh]
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **Lemma A.9** (online appendix, p. 8): conditional finite-dimensional convergence of the
bootstrap process. Let the data `X i` have law `P`, `M̂ₙ(θ) = n⁻¹∑_{i<n} mₙ(X i, θ)`, and let
`G̃*ₙ(s) = localize Θ rₙ θ̂ₙ (M̂*ₙ − M̂ₙ) s` (`bootLocProc`) be the bootstrap process for the
uniform index map `w : Fin n → Fin n`. Under Conditions CRA (iii)–(iv) (`hd`, `hd4`, `hlyap`,
`hcovu`), Pollard's maximal inequality for the product classes (`hmaxP`, see the module
docstring), `rₙ(θ̂ₙ − θ₀) = O_P(1)` (`hrate`) and `sup_{‖v‖ ≤ R} |Ĝₙ(v) + Qₙ(v)| = o_P(√n)`
(`hGQ`), for every finite family of points `c : Fin d → E` the conditional law of
`(G̃*ₙ(c j))ⱼ` given the data converges in probability to `N(0, (C₀(c j, c l))ⱼₗ)`.

The proof is the paper's: `G̃*ₙ(s) = n^{-1/2}∑ⱼ ψ̂ₙ(z*ⱼ; s)` (`bootLocProc_eq`) with centered
summands (`sum_bootSummand`), the conditional Lindeberg–Feller theorem
(`condWeakConvOuterProb_resampledLaw`), the covariance
`n⁻¹∑ᵢψ̂ₙ(zᵢ; s)ψ̂ₙ(zᵢ; t) = rₙqₙℙₙ(DₛDₜ) − n⁻¹Q̂ₙ(s)Q̂ₙ(t) →_P C₀(s, t)` (`hmaxP`, `hcovu`,
`hGQ`), and the conditional Lindeberg condition `maxᵢ |ψ̂ₙ(zᵢ; s)| = o_P(√n)`, which follows
from `q³ₙrₙ⁻¹E[d̄ₙ^{R/rₙ}(z)⁴] → 0` by Markov's inequality (the paper's Lyapunov condition).
Deviations: see the module docstring (measurability; `E` a normed space).

Non-vacuity: `condWeakConvOuterProb_bootLocProc_coordVec_example`. -/
theorem condWeakConvOuterProb_bootLocProc_coordVec {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, μ.map (X i) = P)
    {Θ : Set E} (hΘ : MeasurableSet Θ) {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hmj : ∀ n, Measurable fun p : E × 𝒳 => m n p.1 p.2)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd4 : ∀ R, 0 < R → ∀ᶠ n in atTop, Integrable (fun z => dbar n (R / r n) z ^ 4) P)
    (hlyap : ∀ R, 0 < R →
      Tendsto (fun n => q n ^ 3 / r n * ∫ z, dbar n (R / r n) z ^ 4 ∂P) atTop (𝓝 0))
    {C0 : E → E → ℝ}
    (hcovu : ∀ R, 0 < R → ∀ s t : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : E,
      ‖θ - θ0‖ ≤ R / r n → |r n * q n * ∫ z, (m n (θ + (r n)⁻¹ • s) z - m n θ z) *
        (m n (θ + (r n)⁻¹ • t) z - m n θ z) ∂P - C0 s t| ≤ ε)
    {Cp : ℝ}
    (hmaxP : ∀ R, 0 < R → ∀ᶠ n in atTop, outerLIntegral μ (fun ω =>
      ⨆ θ1 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n}, ⨆ θ2 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n},
        ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n, (m n θ1 (X i ω) - m n θ0 (X i ω)) *
          (m n θ2 (X i ω) - m n θ0 (X i ω)) -
          ∫ z, (m n θ1 z - m n θ0 z) * (m n θ2 z - m n θ0 z) ∂P|) ≤
        ENNReal.ofReal (Cp * √((∫ z, dbar n (R / r n) z ^ 4 ∂P) / n)))
    {θhat : ℕ → Ω → E} (hθhat : ∀ n, Measurable (θhat n))
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    (hGQ : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ v : E, ‖v‖ ≤ R ∧
      ε * √(n : ℝ) < |localize Θ (r n) θ0
        (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|}) atTop (𝓝 0))
    {d : ℕ} (c : Fin d → E) :
    CondWeakConvOuterProb μ (fun n ω => unifLaw fun w : Fin n → Fin n =>
      (WithLp.toLp 2 fun j => bootLocProc Θ (r n) (θhat n ω) (m n)
        (fun i : Fin n => X i ω) w (c j) : EuclideanSpace ℝ (Fin d)))
      atTop (multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l))) := by
  set y : ∀ n, Ω → Fin n → EuclideanSpace ℝ (Fin d) := fun n ω i =>
    WithLp.toLp 2 fun j => bootSummand Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω)
      (c j) i with hy
  -- the bootstrap law is the resampling law of the rows `y`
  have hlaw_eq : ∀ n, n ≠ 0 → ∀ ω, (unifLaw fun w : Fin n → Fin n =>
      (WithLp.toLp 2 fun j => bootLocProc Θ (r n) (θhat n ω) (m n)
        (fun i : Fin n => X i ω) w (c j) : EuclideanSpace ℝ (Fin d))) = resampledLaw (y n ω) := by
    intro n hn ω
    rw [resampledLaw]
    congr 1
    funext w
    rw [resampledSum, ← WithLp.toLp_sum, ← WithLp.toLp_smul]
    congr 1
    funext j
    rw [bootLocProc_eq hn, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hθm : ∀ n (v : E), Measurable fun ω => θhat n ω + v := fun n v => (hθhat n).add_const v
  have hmθ : ∀ n (f : Ω → E), Measurable f → ∀ k : ℕ, Measurable fun ω => m n (f ω) (X k ω) :=
    fun n f hf k => (hmj n).comp (hf.prodMk (hX k))
  have hym : ∀ n, Measurable (y n) := by
    intro n
    refine measurable_pi_iff.2 fun i => ?_
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => ?_)
    simp only [bootSummand]
    refine (((measurable_const.indicator hΘ).comp (hθm n _)).mul measurable_const).mul ?_
    exact ((hmθ n _ (hθm n _) i).sub (hmθ n _ (hθhat n) i)).sub (measurable_const.mul
      (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun k _ =>
        (hmθ n _ (hθm n ((r n)⁻¹ • c j)) k).sub (hmθ n _ (hθhat n) k)))
  have hc : ∀ n ω, ∑ i, y n ω i = 0 := by
    intro n ω
    simp only [hy]
    rw [← WithLp.toLp_sum]
    have : ∑ i : Fin n, (fun j => bootSummand Θ (r n) (θhat n ω) (m n)
        (fun i : Fin n => X i ω) (c j) i) = 0 := by
      funext j
      rw [Finset.sum_apply, Pi.zero_apply]
      exact sum_bootSummand _ _
    rw [this]
    rfl
  -- eventual facts
  have hr0 : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hRη : ∀ R : ℝ, ∀ᶠ n in atTop, R / r n < η := fun R =>
    (tendsto_const_nhds.div_atTop hr).eventually (gt_mem_nhds hη)
  -- the good event: points near `θ̂ₙ` lie in `Θ`, within `R/rₙ` of `θ₀`
  have hgood : ∀ {n : ℕ} {k R : ℝ}, 0 < r n → R / r n < η → ∀ {θh : E},
      r n * ‖θh - θ0‖ ≤ k → ∀ v : E, k + ‖v‖ ≤ R →
        θh + (r n)⁻¹ • v ∈ Θ ∧ ‖θh + (r n)⁻¹ • v - θ0‖ ≤ R / r n := by
    intro n k R hrn hRn θh hθh v hv
    have h1 : ‖θh + (r n)⁻¹ • v - θ0‖ ≤ R / r n := by
      calc ‖θh + (r n)⁻¹ • v - θ0‖ = ‖(θh - θ0) + (r n)⁻¹ • v‖ := by congr 1; abel
        _ ≤ ‖θh - θ0‖ + ‖(r n)⁻¹ • v‖ := norm_add_le _ _
        _ = ‖θh - θ0‖ + ‖v‖ / r n := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrn, inv_mul_eq_div]
        _ ≤ k / r n + ‖v‖ / r n := by
            gcongr
            rw [le_div_iff₀ hrn, mul_comm]; exact hθh
        _ = (k + ‖v‖) / r n := by ring
        _ ≤ R / r n := by gcongr
    refine ⟨hint ?_, h1⟩
    rw [mem_ball, dist_eq_norm]
    exact h1.trans_lt hRn
  -- products of increments are integrable
  have hprod_int : ∀ {n : ℕ} {R : ℝ}, Integrable (fun z => dbar n (R / r n) z ^ 4) P →
      ∀ θ1 θ2, θ1 ∈ Θ → ‖θ1 - θ0‖ ≤ R / r n → θ2 ∈ Θ → ‖θ2 - θ0‖ ≤ R / r n →
        Integrable (fun z => (m n θ1 z - m n θ0 z) * (m n θ2 z - m n θ0 z)) P := by
    intro n R h4 θ1 θ2 h1 h1' h2 h2'
    have hm' : ∀ θ, Measurable fun z => m n θ z := fun θ =>
      (hmj n).comp (measurable_const.prodMk measurable_id)
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add h4)
      (((hm' θ1).sub (hm' θ0)).mul ((hm' θ2).sub (hm' θ0))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have a1 := hd n _ θ1 h1 h1' z
    have a2 := hd n _ θ2 h2 h2' z
    have hb0 : 0 ≤ dbar n (R / r n) z := (abs_nonneg _).trans a1
    rw [Real.norm_eq_abs, abs_mul]
    calc |m n θ1 z - m n θ0 z| * |m n θ2 z - m n θ0 z| ≤
          dbar n (R / r n) z * dbar n (R / r n) z :=
          mul_le_mul a1 a2 (abs_nonneg _) hb0
      _ ≤ 1 + dbar n (R / r n) z ^ 4 := by nlinarith [sq_nonneg (dbar n (R / r n) z ^ 2 - 1)]
  -- the `Ĝₙ + Qₙ` bound gives `n^{-1/2} r² ℙₙDₛ` small
  have hQbound : ∀ {n : ℕ} {k R e : ℝ} {ω : Ω}, n ≠ 0 → 0 < r n → R / r n < η →
      r n * ‖θhat n ω - θ0‖ ≤ k → 0 ≤ k →
      (∀ v : E, ‖v‖ ≤ R → |localize Θ (r n) θ0
        (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v| ≤ e * √(n : ℝ)) →
      ∀ s : E, k + ‖s‖ ≤ R →
        |(√(n : ℝ))⁻¹ * r n ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (m n (θhat n ω + (r n)⁻¹ • s) (X i ω) - m n (θhat n ω) (X i ω)))| ≤ 2 * e := by
    intro n k R e ω hn hrn hRn hθk hk0 hL s hs
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    obtain ⟨hθ1, -⟩ := hgood hrn hRn hθk s hs
    obtain ⟨hθ0, -⟩ := hgood hrn hRn hθk 0 (by rw [norm_zero, add_zero]; linarith [norm_nonneg s])
    simp only [smul_zero, add_zero] at hθ0
    set M := sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω with hM
    have hD : r n ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (m n (θhat n ω + (r n)⁻¹ • s) (X i ω) - m n (θhat n ω) (X i ω))) =
        localize Θ (r n) θ0 M (r n • (θhat n ω - θ0) + s) -
          localize Θ (r n) θ0 M (r n • (θhat n ω - θ0)) := by
      rw [localize_add_sub_localize hrn.ne' M s hθ0 hθ1, hM]
      simp only [sampleMean, Finset.sum_sub_distrib]
      ring
    have hu : ‖r n • (θhat n ω - θ0)‖ ≤ k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrn]; exact hθk
    have h1 := hL _ (hu.trans (by linarith [norm_nonneg s]))
    have h2 := hL (r n • (θhat n ω - θ0) + s)
      ((norm_add_le _ _).trans (by linarith))
    rw [mul_assoc, hD, abs_mul, abs_of_pos (inv_pos.2 hsq)]
    calc (√(n : ℝ))⁻¹ * |localize Θ (r n) θ0 M (r n • (θhat n ω - θ0) + s) -
          localize Θ (r n) θ0 M (r n • (θhat n ω - θ0))|
        ≤ (√(n : ℝ))⁻¹ * (e * √(n : ℝ) + e * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h2 h1))
            (inv_nonneg.2 hsq.le)
      _ = 2 * e := by field_simp; ring
  have hcov : ∀ a b, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      |(n : ℝ)⁻¹ * ∑ i, y n ω i a * y n ω i b - (Matrix.of fun j l => C0 (c j) (c l)) a b|})
      atTop (𝓝 0) := by
    intro a b ε hε
    set s := c a with hs_def
    set t := c b with ht_def
    refine tendsto_zero_of_forall_le_ofReal_add fun ρ hρ => ?_
    obtain ⟨K, hK⟩ := hrate ρ hρ
    set k := max K 0 with hk_def
    have hk0 : 0 ≤ k := le_max_right _ _
    set R := k + ‖s‖ + ‖t‖ + 1 with hR_def
    have hR : 0 < R := by positivity
    set e : ℝ := min 1 (ε / 12) with he_def
    have he : 0 < e := lt_min one_pos (by positivity)
    have he1 : e ≤ 1 := min_le_left _ _
    have he2 : e ≤ ε / 12 := min_le_right _ _
    set T : ℕ → Ω → ℝ≥0∞ := fun n ω =>
      ⨆ θ1 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n}, ⨆ θ2 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n},
        ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n, (m n θ1 (X i ω) - m n θ0 (X i ω)) *
          (m n θ2 (X i ω) - m n θ0 (X i ω)) -
          ∫ z, (m n θ1 z - m n θ0 z) * (m n θ2 z - m n θ0 z) ∂P| with hT
    set β : ℕ → ℝ := fun n => ε / (12 * (r n * q n)) with hβ
    set B1 : ℕ → Set Ω := fun n => {ω | ∃ v : E, ‖v‖ ≤ R ∧ e * √(n : ℝ) < |localize Θ (r n) θ0
      (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|} with hB1
    set B2 : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (β n) < T n ω} with hB2_def
    have hB2 : Tendsto (fun n => μ (B2 n)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n => ENNReal.ofReal (12 * Cp / ε *
          √(q n ^ 3 / r n * ∫ z, dbar n (R / r n) z ^ 4 ∂P))) atTop (𝓝 0) := by
        have h1 := ((Real.continuous_sqrt.tendsto 0).comp (hlyap R hR)).const_mul (12 * Cp / ε)
        rw [Real.sqrt_zero, mul_zero] at h1
        simpa using ENNReal.tendsto_ofReal h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hmaxP R hR, hr0, hq, hrq, eventually_ne_atTop 0] with n hP hrn hqn hnq hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hβ0 : 0 < β n := by simp only [hβ]; positivity
      have hqe : q n = r n ^ 3 / n := by rw [eq_div_iff hn'.ne', mul_comm]; exact hnq
      calc μ (B2 n) ≤ outerLIntegral μ (T n) / ENNReal.ofReal (β n) :=
            measure_lt_le_outerLIntegral_div μ (T n) (ENNReal.ofReal_pos.2 hβ0).ne'
              ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Cp * √((∫ z, dbar n (R / r n) z ^ 4 ∂P) / n)) /
              ENNReal.ofReal (β n) := ENNReal.div_le_div_right hP _
        _ = ENNReal.ofReal (Cp * √((∫ z, dbar n (R / r n) z ^ 4 ∂P) / n) / β n) :=
            (ENNReal.ofReal_div_of_pos hβ0).symm
        _ = _ := by
            congr 1
            have hid : q n ^ 3 / r n * ∫ z, dbar n (R / r n) z ^ 4 ∂P =
                (r n * q n) ^ 2 * ((∫ z, dbar n (R / r n) z ^ 4 ∂P) / n) := by
              rw [hqe]; field_simp
            have hrq0 : 0 < r n * q n := mul_pos hrn hqn
            rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrq0.le]
            simp only [hβ]
            field_simp
    refine ⟨fun n => μ (B1 n) + μ (B2 n), by simpa using (hGQ R e he).add hB2, ?_⟩
    filter_upwards [hK, hr0, hq, hrq, eventually_ne_atTop 0, hRη R,
      hcovu R hR s t (ε / 3) (by positivity), hd4 R hR] with n hKn hrn hqn hnq hn hRn hcovn h4n
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hβ0 : 0 < β n := by simp only [hβ]; positivity
    have hqe : q n = r n ^ 3 / n := by rw [eq_div_iff hn'.ne', mul_comm]; exact hnq
    have hsub : {ω | ε < |(n : ℝ)⁻¹ * ∑ i, y n ω i a * y n ω i b -
        (Matrix.of fun j l => C0 (c j) (c l)) a b|} ⊆
        {ω | K < |r n * ‖θhat n ω - θ0‖|} ∪ B1 n ∪ B2 n := by
      intro ω hω
      by_contra hcon
      simp only [mem_union, not_or] at hcon
      obtain ⟨⟨hG, h1⟩, h2⟩ := hcon
      simp only [mem_ofPred_eq, not_lt] at hG hω
      simp only [hB1, mem_ofPred_eq, not_exists, not_and, not_lt] at h1
      simp only [hB2_def, mem_ofPred_eq, not_lt] at h2
      have hθk : r n * ‖θhat n ω - θ0‖ ≤ k := (le_abs_self _).trans (hG.trans (le_max_left _ _))
      set θh := θhat n ω with hθh
      have hms := hgood hrn hRn hθk s (by linarith [norm_nonneg t])
      have hmt := hgood hrn hRn hθk t (by linarith [norm_nonneg s])
      have hR0 : k + ‖(0 : E)‖ ≤ R := by
        rw [norm_zero, add_zero]; linarith [norm_nonneg s, norm_nonneg t]
      have hm0 := hgood hrn hRn hθk 0 hR0
      simp only [smul_zero, add_zero] at hm0
      set x : Fin n → 𝒳 := fun i => X i ω with hx
      change ε < |(n : ℝ)⁻¹ * ∑ i, bootSummand Θ (r n) θh (m n) x s i *
        bootSummand Θ (r n) θh (m n) x t i - C0 s t| at hω
      rw [mean_bootSummand_mul hn x hms.1 hmt.1] at hω
      -- the product term
      have hTb : ∀ θ1 θ2, θ1 ∈ Θ ∧ ‖θ1 - θ0‖ ≤ R / r n → θ2 ∈ Θ ∧ ‖θ2 - θ0‖ ≤ R / r n →
          |(n : ℝ)⁻¹ * ∑ i : Fin n, (m n θ1 (x i) - m n θ0 (x i)) * (m n θ2 (x i) - m n θ0 (x i)) -
            ∫ z, (m n θ1 z - m n θ0 z) * (m n θ2 z - m n θ0 z) ∂P| ≤ β n := fun θ1 θ2 g1 g2 =>
        (ENNReal.ofReal_le_ofReal_iff hβ0.le).1
          ((le_iSup₂_of_le (f := fun θ1 (_ : θ1 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n}) =>
            ⨆ θ2 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n},
              ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n, (m n θ1 (x i) - m n θ0 (x i)) *
                (m n θ2 (x i) - m n θ0 (x i)) -
                ∫ z, (m n θ1 z - m n θ0 z) * (m n θ2 z - m n θ0 z) ∂P|) θ1 g1
            (le_iSup₂_of_le θ2 g2 le_rfl)).trans h2)
      have hI := fun θ1 θ2 (g1 : θ1 ∈ Θ ∧ ‖θ1 - θ0‖ ≤ R / r n)
          (g2 : θ2 ∈ Θ ∧ ‖θ2 - θ0‖ ≤ R / r n) => hprod_int h4n θ1 θ2 g1.1 g1.2 g2.1 g2.2
      have hP4 := abs_mean_mul_sub_integral_le (P := P) x (hI _ _ hms hmt)
        (hI _ _ hms hm0) (hI _ _ hm0 hmt) (hI _ _ hm0 hm0)
        (hTb _ _ hms hmt) (hTb _ _ hms hm0) (hTb _ _ hm0 hmt)
        (hTb _ _ hm0 hm0)
      simp only [sub_sub_sub_cancel_right] at hP4
      have hcv := hcovn θh hm0.2
      have hQs := hQbound hn hrn hRn hθk hk0 h1 s (by linarith [norm_nonneg t])
      have hQt := hQbound hn hrn hRn hθk hk0 h1 t (by linarith [norm_nonneg s])
      have hr4 : (n : ℝ)⁻¹ * r n ^ 4 = r n * q n := by rw [hqe]; field_simp
      rw [hr4] at hω
      set Pn := (n : ℝ)⁻¹ * ∑ i : Fin n, (m n (θh + (r n)⁻¹ • s) (x i) - m n θh (x i)) *
        (m n (θh + (r n)⁻¹ • t) (x i) - m n θh (x i))
      set In := ∫ z, (m n (θh + (r n)⁻¹ • s) z - m n θh z) *
        (m n (θh + (r n)⁻¹ • t) z - m n θh z) ∂P
      set Qs := (√(n : ℝ))⁻¹ * r n ^ 2 * ((n : ℝ)⁻¹ * ∑ k : Fin n,
        (m n (θh + (r n)⁻¹ • s) (x k) - m n θh (x k)))
      set Qt := (√(n : ℝ))⁻¹ * r n ^ 2 * ((n : ℝ)⁻¹ * ∑ k : Fin n,
        (m n (θh + (r n)⁻¹ • t) (x k) - m n θh (x k)))
      have hrq0 : 0 < r n * q n := mul_pos hrn hqn
      have e1 : |r n * q n * (Pn - In)| ≤ ε / 3 := by
        rw [abs_mul, abs_of_pos hrq0]
        calc r n * q n * |Pn - In| ≤ r n * q n * (4 * β n) :=
              mul_le_mul_of_nonneg_left hP4 hrq0.le
          _ = ε / 3 := by simp only [hβ]; field_simp; ring
      have e3 : |Qs * Qt| ≤ ε / 3 := by
        rw [abs_mul]
        calc |Qs| * |Qt| ≤ (2 * e) * (2 * e) := mul_le_mul hQs hQt (abs_nonneg _) (by positivity)
          _ ≤ ε / 3 := by nlinarith
      have : |r n * q n * Pn - Qs * Qt - C0 s t| ≤ ε := by
        have h := abs_sub (r n * q n * (Pn - In) + (r n * q n * In - C0 s t)) (Qs * Qt)
        have h' := abs_add_le (r n * q n * (Pn - In)) (r n * q n * In - C0 s t)
        calc |r n * q n * Pn - Qs * Qt - C0 s t| =
            |r n * q n * (Pn - In) + (r n * q n * In - C0 s t) - Qs * Qt| := by ring_nf
          _ ≤ ε := by linarith
      exact absurd hω (not_lt.2 this)
    calc μ {ω | ε < |(n : ℝ)⁻¹ * ∑ i, y n ω i a * y n ω i b -
          (Matrix.of fun j l => C0 (c j) (c l)) a b|}
        ≤ μ ({ω | K < |r n * ‖θhat n ω - θ0‖|} ∪ B1 n ∪ B2 n) := measure_mono hsub
      _ ≤ μ {ω | K < |r n * ‖θhat n ω - θ0‖|} + μ (B1 n) + μ (B2 n) := by
          refine (measure_union_le _ _).trans ?_
          gcongr
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal ρ + (μ (B1 n) + μ (B2 n)) := by
          rw [← add_assoc]; gcongr
  have hmax : ∀ η' : ℝ, 0 < η' → Tendsto (fun n : ℕ => μ {ω | ∃ i, η' * √(n : ℝ) < ‖y n ω i‖})
      atTop (𝓝 0) := by
    intro η' hη'
    refine tendsto_zero_of_forall_le_ofReal_add fun ρ hρ => ?_
    obtain ⟨K, hK⟩ := hrate ρ hρ
    set k := max K 0 with hk_def
    have hk0 : 0 ≤ k := le_max_right _ _
    set R := k + ∑ j, ‖c j‖ + 1 with hR_def
    have hR : 0 < R := by positivity
    have hcR : ∀ j, k + ‖c j‖ ≤ R := fun j => by
      have := Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_univ j)
      linarith
    have hd1 : (0 : ℝ) < d + 1 := by positivity
    set e : ℝ := η' / (4 * (d + 1)) with he_def
    have he : 0 < e := by positivity
    set τ : ℕ → ℝ := fun n => η' * n / (4 * (d + 1) * r n ^ 2) with hτ_def
    set B1 : ℕ → Set Ω := fun n => {ω | ∃ v : E, ‖v‖ ≤ R ∧ e * √(n : ℝ) < |localize Θ (r n) θ0
      (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|} with hB1
    set B3 : ℕ → Set Ω := fun n => {ω | ∃ i : Fin n, τ n < dbar n (R / r n) (X i ω)}
      with hB3_def
    have hB3 : Tendsto (fun n => μ (B3 n)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n => ENNReal.ofReal ((4 * (d + 1) / η') ^ 4 *
          (q n ^ 3 / r n * ∫ z, dbar n (R / r n) z ^ 4 ∂P))) atTop (𝓝 0) := by
        have h1 := (hlyap R hR).const_mul ((4 * (d + 1) / η') ^ 4)
        rw [mul_zero] at h1
        simpa using ENNReal.tendsto_ofReal h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hr0, hq, hrq, eventually_ne_atTop 0, hd4 R hR] with n hrn hqn hnq hn h4
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hτ : 0 < τ n := by simp only [hτ_def]; positivity
      have hqe : q n = r n ^ 3 / n := by rw [eq_div_iff hn'.ne', mul_comm]; exact hnq
      have hE0 : 0 ≤ ∫ z, dbar n (R / r n) z ^ 4 ∂P :=
        integral_nonneg fun z => by positivity
      have hone : ∀ i : ℕ, μ {ω | τ n < dbar n (R / r n) (X i ω)} ≤
          ENNReal.ofReal (∫ z, dbar n (R / r n) z ^ 4 ∂P) / ENNReal.ofReal (τ n ^ 4) := by
        intro i
        have hmeas : MeasurableSet {z | τ n < dbar n (R / r n) z} :=
          measurableSet_lt measurable_const (hdm n _)
        calc μ {ω | τ n < dbar n (R / r n) (X i ω)} = P {z | τ n < dbar n (R / r n) z} := by
              rw [← hlaw i, Measure.map_apply (hX i) hmeas]; rfl
          _ ≤ P {z | ENNReal.ofReal (τ n ^ 4) ≤ ENNReal.ofReal (dbar n (R / r n) z ^ 4)} :=
              measure_mono fun z (hz : τ n < _) =>
                ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hτ.le hz.le 4)
          _ ≤ (∫⁻ z, ENNReal.ofReal (dbar n (R / r n) z ^ 4) ∂P) / ENNReal.ofReal (τ n ^ 4) :=
              meas_ge_le_lintegral_div ((hdm n _).pow_const 4).ennreal_ofReal.aemeasurable
                (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
          _ = _ := by
              rw [ofReal_integral_eq_lintegral_ofReal h4
                (Eventually.of_forall fun z => by positivity)]
      have hU : B3 n = ⋃ i : Fin n, {ω | τ n < dbar n (R / r n) (X i ω)} := by
        ext ω; simp [hB3_def]
      calc μ (B3 n) ≤ ∑ i : Fin n, μ {ω | τ n < dbar n (R / r n) (X i ω)} := by
            rw [hU]; exact measure_iUnion_fintype_le _ _
        _ ≤ ∑ _i : Fin n, ENNReal.ofReal (∫ z, dbar n (R / r n) z ^ 4 ∂P) /
              ENNReal.ofReal (τ n ^ 4) := Finset.sum_le_sum fun i _ => hone i
        _ = ENNReal.ofReal (n * (∫ z, dbar n (R / r n) z ^ 4 ∂P) / τ n ^ 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]
        _ = _ := by
            congr 1
            simp only [hτ_def]
            rw [hqe]
            field_simp
    refine ⟨fun n => μ (B1 n) + μ (B3 n), by simpa using (hGQ R e he).add hB3, ?_⟩
    filter_upwards [hK, hr0, eventually_ne_atTop 0, hRη R] with n hKn hrn hn hRn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hsq1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
    have hsub : {ω | ∃ i, η' * √(n : ℝ) < ‖y n ω i‖} ⊆
        {ω | K < |r n * ‖θhat n ω - θ0‖|} ∪ B1 n ∪ B3 n := by
      intro ω hω
      by_contra hcon
      simp only [mem_union, not_or] at hcon
      obtain ⟨⟨hG, h1⟩, h3⟩ := hcon
      simp only [mem_ofPred_eq, not_lt] at hG
      simp only [hB1, mem_ofPred_eq, not_exists, not_and, not_lt] at h1
      simp only [hB3_def, mem_ofPred_eq, not_exists, not_lt] at h3
      obtain ⟨i, hi⟩ := hω
      have hθk : r n * ‖θhat n ω - θ0‖ ≤ k := (le_abs_self _).trans (hG.trans (le_max_left _ _))
      set θh := θhat n ω with hθh
      set x : Fin n → 𝒳 := fun i => X i ω with hx
      have hm0 := hgood hrn hRn hθk 0 (by
        rw [norm_zero, add_zero]
        have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (c j))
        linarith)
      simp only [smul_zero, add_zero] at hm0
      have h_rτ : r n ^ 2 * τ n = η' * n / (4 * (d + 1)) := by
        simp only [hτ_def]; field_simp
      have h_sn : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by rw [inv_mul_eq_div, Real.div_sqrt]
      have hbd : ∀ j, |bootSummand Θ (r n) θh (m n) x (c j) i| ≤ η' * √(n : ℝ) / (d + 1) := by
        intro j
        have hmj' := hgood hrn hRn hθk (c j) (hcR j)
        have hQ := hQbound hn hrn hRn hθk hk0 h1 (c j) (hcR j)
        have hb_eq : bootSummand Θ (r n) θh (m n) x (c j) i =
            (√(n : ℝ))⁻¹ * r n ^ 2 * (m n (θh + (r n)⁻¹ • c j) (x i) - m n θh (x i)) -
            (√(n : ℝ))⁻¹ * r n ^ 2 * ((n : ℝ)⁻¹ * ∑ k : Fin n,
              (m n (θh + (r n)⁻¹ • c j) (x k) - m n θh (x k))) := by
          simp only [bootSummand, indicator_of_mem hmj'.1, one_mul]; ring
        have hD : |m n (θh + (r n)⁻¹ • c j) (x i) - m n θh (x i)| ≤ 2 * τ n := by
          have a1 := hd n (R / r n) _ hmj'.1 hmj'.2 (x i)
          have a2 := hd n (R / r n) _ hm0.1 hm0.2 (x i)
          have a3 := h3 i
          have a4 := abs_sub (m n (θh + (r n)⁻¹ • c j) (x i) - m n θ0 (x i))
            (m n θh (x i) - m n θ0 (x i))
          rw [sub_sub_sub_cancel_right] at a4
          linarith
        rw [hb_eq]
        have hA : |(√(n : ℝ))⁻¹ * r n ^ 2 * (m n (θh + (r n)⁻¹ • c j) (x i) - m n θh (x i))| ≤
            η' * √(n : ℝ) / (2 * (d + 1)) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc (√(n : ℝ))⁻¹ * r n ^ 2 * |m n (θh + (r n)⁻¹ • c j) (x i) - m n θh (x i)|
              ≤ (√(n : ℝ))⁻¹ * r n ^ 2 * (2 * τ n) :=
                mul_le_mul_of_nonneg_left hD (by positivity)
            _ = 2 * (r n ^ 2 * τ n) * (√(n : ℝ))⁻¹ := by ring
            _ = η' * ((√(n : ℝ))⁻¹ * n) / (2 * (d + 1)) := by rw [h_rτ]; field_simp; ring
            _ = η' * √(n : ℝ) / (2 * (d + 1)) := by rw [h_sn]
        have h2e : 2 * e ≤ η' * √(n : ℝ) / (2 * (d + 1)) := by
          simp only [he_def]
          rw [show 2 * (η' / (4 * (d + 1))) = η' / (2 * (d + 1)) by field_simp; ring]
          gcongr
          exact le_mul_of_one_le_right hη'.le hsq1
        calc _ ≤ _ := abs_sub _ _
          _ ≤ η' * √(n : ℝ) / (2 * (d + 1)) + η' * √(n : ℝ) / (2 * (d + 1)) :=
              add_le_add hA (hQ.trans h2e)
          _ = η' * √(n : ℝ) / (d + 1) := by field_simp; ring
      have hnorm : ‖y n ω i‖ ≤ η' * √(n : ℝ) := by
        rw [EuclideanSpace.norm_eq]
        have hdd : (d : ℝ) ≤ (d + 1) ^ 2 := by nlinarith
        have hsum : ∑ j, ‖(y n ω i) j‖ ^ 2 ≤ (η' * √(n : ℝ)) ^ 2 := by
          calc ∑ j, ‖(y n ω i) j‖ ^ 2 ≤ ∑ _j : Fin d, (η' * √(n : ℝ) / (d + 1)) ^ 2 :=
                Finset.sum_le_sum fun j _ => by
                  rw [Real.norm_eq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hbd j) 2
            _ = d * (η' * √(n : ℝ)) ^ 2 / (d + 1) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
                  mul_div_assoc]
            _ ≤ (d + 1) ^ 2 * (η' * √(n : ℝ)) ^ 2 / (d + 1) ^ 2 := by gcongr
            _ = (η' * √(n : ℝ)) ^ 2 := by field_simp
        calc √(∑ j, ‖(y n ω i) j‖ ^ 2) ≤ √((η' * √(n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = η' * √(n : ℝ) := Real.sqrt_sq (by positivity)
      exact absurd hi (not_lt.2 hnorm)
    calc μ {ω | ∃ i, η' * √(n : ℝ) < ‖y n ω i‖}
        ≤ μ ({ω | K < |r n * ‖θhat n ω - θ0‖|} ∪ B1 n ∪ B3 n) := measure_mono hsub
      _ ≤ μ {ω | K < |r n * ‖θhat n ω - θ0‖|} + μ (B1 n) + μ (B3 n) := by
          refine (measure_union_le _ _).trans ?_
          gcongr
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal ρ + (μ (B1 n) + μ (B3 n)) := by
          rw [← add_assoc]; gcongr
  have hmain := condWeakConvOuterProb_resampledLaw hym hc hcov hmax
  intro ε hε
  refine (hmain ε hε).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [hlaw_eq n hn]

end LemmaA9

end CubeRoot

/-! ### Non-vacuity -/

section Examples

/-- `|∑_{k<n} (−1)^k| ≤ 1`. -/
theorem CubeRoot.abs_sum_neg_one_pow_le (n : ℕ) : |∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)| ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℝ) ^ k) n]
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k = if Even n then 0 else 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd n with h | h
      · rw [ite_eq_left h,
          ite_eq_right (Nat.not_even_iff_odd.2 h.add_one), h.neg_one_pow]
        ring
      · rw [ite_eq_right (Nat.not_even_iff_odd.2 h),
          ite_eq_left h.add_one, h.neg_one_pow]
        ring
  rw [h]
  split_ifs <;> simp

/-- **Non-vacuity of `condWeakConvOuterProb_resampledLaw`, with a nondegenerate limit**: the
centered alternating rows `yₙᵢ = (−1)^i − n⁻¹∑ₖ(−1)^k` in `ℝ¹` (data not depending on `ω`)
satisfy the hypotheses with `S = (1)`, so their resampling laws converge to `N(0, 1)`. -/
theorem condWeakConvOuterProb_resampledLaw_example :
    CondWeakConvOuterProb (Measure.dirac ()) (fun n (_ : Unit) => resampledLaw fun i : Fin n =>
      (WithLp.toLp 2 fun _ : Fin 1 => (-1 : ℝ) ^ (i : ℕ) -
        (n : ℝ)⁻¹ * ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) : EuclideanSpace ℝ (Fin 1))) atTop
      (multivariateGaussian 0 (Matrix.of fun _ _ => 1)) := by
  set mn : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) with hmn
  have hm : ∀ n, |mn n| ≤ (n : ℝ)⁻¹ := fun n => by
    simp only [hmn, abs_mul, abs_inv, Nat.abs_cast]
    exact mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg _))
      (CubeRoot.abs_sum_neg_one_pow_le n)
  have hsum : ∀ n, n ≠ 0 → ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) = n * mn n := fun n hn => by
    simp only [hmn]; field_simp
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine condWeakConvOuterProb_resampledLaw (fun n => measurable_const) (fun n _ => ?_)
    (fun a b ε hε => ?_) (fun η hη => ?_)
  · rw [← WithLp.toLp_sum]
    have : ∑ i : Fin n, (fun _ : Fin 1 => (-1 : ℝ) ^ (i : ℕ) - mn n) = 0 := by
      funext j
      rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      rw [hsum n hn.ne']
      ring
    rw [this]
    rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn hn0
    symm
    refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun _ hω => ?_)
    have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hval : (n : ℝ)⁻¹ * ∑ i : Fin n, ((-1 : ℝ) ^ (i : ℕ) - mn n) * ((-1 : ℝ) ^ (i : ℕ) - mn n)
        - 1 = -(mn n) ^ 2 := by
      have hsq : ∀ i : Fin n, ((-1 : ℝ) ^ (i : ℕ) - mn n) * ((-1 : ℝ) ^ (i : ℕ) - mn n) =
          1 - 2 * mn n * (-1 : ℝ) ^ (i : ℕ) + mn n ^ 2 := fun i => by
        have : ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
        nlinarith [this]
      simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum n hn0.ne']
      field_simp
      ring
    simp only [mem_ofPred_eq, Matrix.of_apply] at hω
    change ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, ((-1 : ℝ) ^ (i : ℕ) - mn n) *
      ((-1 : ℝ) ^ (i : ℕ) - mn n) - 1| at hω
    rw [hval, abs_neg, abs_pow] at hω
    have h1 := hm n
    have h2 : |mn n| ^ 2 ≤ (n : ℝ)⁻¹ := by
      have hle1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn0)
      calc |mn n| ^ 2 ≤ (n : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ ≤ (n : ℝ)⁻¹ := by nlinarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n)]
    linarith
  · refine tendsto_const_nhds.congr' ?_
    have hs : Tendsto (fun n : ℕ => η * √(n : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη
    filter_upwards [hs.eventually_ge_atTop 2, eventually_gt_atTop 0] with n hn hn0
    symm
    refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun _ hω => ?_)
    obtain ⟨i, hi⟩ := hω
    rw [EuclideanSpace.norm_eq] at hi
    simp only [Real.norm_eq_abs, sq_abs, Finset.univ_unique, Finset.sum_singleton] at hi
    change η * √(n : ℝ) < √(((-1 : ℝ) ^ (i : ℕ) - mn n) ^ 2) at hi
    rw [Real.sqrt_sq_eq_abs] at hi
    have h1 : |(-1 : ℝ) ^ (i : ℕ)| = 1 := by simp
    have h2 := hm n
    have h3 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn0)
    have := abs_sub ((-1 : ℝ) ^ (i : ℕ)) (mn n)
    linarith

/-- **Non-vacuity of Lemma A.9** (`condWeakConvOuterProb_bootLocProc_coordVec`), degenerate: for
the zero criterion `mₙ = 0` (data `z ∼ δ₀` on `ℝ`, `Θ = ℝ`, `θ₀ = θ̂ₙ = 0`, `rₙ = n`, `qₙ = n²`,
`d̄ = 0`, `C₀ = 0`) all hypotheses hold, and the conditional limit is the point mass at `0`. A
nondegenerate instance needs Pollard's maximal inequality `hmaxP` for the product classes of a
concrete model, a literature result not proved in the library. -/
theorem condWeakConvOuterProb_bootLocProc_coordVec_example {d : ℕ} (c : Fin d → ℝ) :
    CondWeakConvOuterProb (Measure.dirac (0 : ℝ)) (fun n ω => unifLaw fun w : Fin n → Fin n =>
      (WithLp.toLp 2 fun j => CubeRoot.bootLocProc (univ : Set ℝ) (n : ℝ) 0
        (fun _ _ => (0 : ℝ)) (fun _ : Fin n => ω) w (c j) : EuclideanSpace ℝ (Fin d)))
      atTop (multivariateGaussian 0 (Matrix.of fun (_ _ : Fin d) => (0 : ℝ))) := by
  have h := CubeRoot.condWeakConvOuterProb_bootLocProc_coordVec (P := Measure.dirac (0 : ℝ))
    (μ := Measure.dirac (0 : ℝ)) (X := fun _ => id) (fun _ => measurable_id)
    (fun _ => Measure.map_id) MeasurableSet.univ (θ0 := (0 : ℝ)) one_pos (subset_univ _)
    (r := fun n => (n : ℝ)) (q := fun n => (n : ℝ) ^ 2) tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun n => by ring)
    (by filter_upwards [eventually_gt_atTop 0] with n hn; exact pow_pos (Nat.cast_pos.2 hn) 2)
    (m := fun _ _ _ => (0 : ℝ)) (fun _ => measurable_const) (dbar := fun _ _ _ => 0)
    (fun _ _ => measurable_const) (fun _ _ _ _ _ _ => by simp)
    (fun _ _ => Eventually.of_forall fun _ => by simp)
    (fun _ _ => by simp) (C0 := fun _ _ => 0)
    (fun _ _ _ _ ε hε => Eventually.of_forall fun _ _ => by simp [hε.le]) (Cp := 0)
    (fun _ _ => Eventually.of_forall fun n => by
      refine (outerLIntegral_le_lintegral (U := fun _ => 0) measurable_const
        fun ω => ?_).trans (by simp)
      simp)
    (θhat := fun _ _ => 0) (fun _ => measurable_const)
    (fun ε hε => ⟨0, Eventually.of_forall fun _ => by simp⟩)
    (fun R ε hε => by
      refine tendsto_const_nhds.congr fun n => ?_
      symm
      refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun ω hω => ?_)
      obtain ⟨v, -, hv⟩ := hω
      have h0 : CubeRoot.localize (univ : Set ℝ) (n : ℝ) 0
          (CubeRoot.sampleMean (fun _ _ => (0 : ℝ)) fun i : Fin n => (id ω : ℝ)) v = 0 := by
        simp [CubeRoot.localize, CubeRoot.sampleMean]
      rw [h0, abs_zero] at hv
      exact absurd hv (not_lt.2 (mul_nonneg hε.le (Real.sqrt_nonneg _))))
    c
  exact h

end Examples

end EmpiricalProcess
