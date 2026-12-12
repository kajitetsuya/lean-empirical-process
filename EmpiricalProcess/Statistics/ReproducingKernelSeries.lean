/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ReproducingKernelFeature
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Series kernels (Example 3.4.37): the reproducing kernel Hilbert space

van der Vaart and Wellner (2023), §3.4.12, Example 3.4.37 (p. 472). For functions
`ψ₁, ψ₂, … : 𝒳 → ℝ` and weights `μⱼ > 0` with `∑ⱼ μⱼ ψⱼ(x)² < ∞` for every `x`, the series kernel
is `K(x, y) = ∑ⱼ μⱼ ψⱼ(x) ψⱼ(y)`. The book states that if the `ψⱼ` are linearly independent, then
the RKHS of `K` consists of the functions `θ = ∑ⱼ θⱼ ψⱼ` with `∑ⱼ θⱼ²/μⱼ < ∞`, with square norm
`‖θ‖²_ℍ = ∑ⱼ θⱼ²/μⱼ`.

## Main results

* `featureNorm_featureFun_eq_norm_iff`: for any feature map `Φ : 𝒳 → H`, the RKHS norm satisfies
  `‖f_β‖_ℍ = ‖β‖` for every `β ∈ H` if and only if `β ↦ f_β` is injective on `H`.
* `seriesFeature`: the feature map `Φ(x) = (√μⱼ ψⱼ(x))ⱼ ∈ ℓ²`, with kernel
  `featureKernel_seriesFeature : ⟨Φ(x), Φ(y)⟩ = ∑ⱼ μⱼ ψⱼ(x) ψⱼ(y)`, functions
  `featureFun_seriesFeature : f_β = ∑ⱼ θⱼ ψⱼ` for `θⱼ = √μⱼ βⱼ` (every `θ` with
  `∑ θⱼ²/μⱼ < ∞` arises), and `norm_sq_eq_tsum_div : ‖β‖² = ∑ⱼ θⱼ²/μⱼ`.
* `seriesRKHS_norm_iff`: the book's norm formula `‖∑ θⱼ ψⱼ‖²_ℍ = ∑ θⱼ²/μⱼ` holds for every
  coefficient sequence if and only if the expansion is unique: `∑ⱼ θⱼ ψⱼ ≡ 0` with
  `∑ θⱼ²/μⱼ < ∞` forces `θ = 0`.
* `not_seriesRKHS_norm_of_linearIndependent`: **book imprecision**: linear independence of the
  `ψⱼ` (finite linear combinations) does not suffice. On `𝒳 = ℕ` with `μⱼ = 1`, `ψ₀(x) = 2^{−x}`
  for `x ≥ 1`, `ψ₀(0) = 0`, and `ψⱼ = 1_{\{j\}}` for `j ≥ 1`, the `ψⱼ` are linearly independent
  and `∑ⱼ ψⱼ(x)² < ∞`, but `−ψ₀ + ∑_{j ≥ 1} 2^{−j} ψⱼ ≡ 0`, so the norm formula fails for the
  coefficients `(−1, 2^{−1}, 2^{−2}, …)`. The later assumptions of the example (the `L²(P)`-norm
  of `∑ θⱼ ψⱼ` equivalent to `‖(θⱼ)‖₂`) imply uniqueness for bounded `μⱼ`.
* `seriesRKHS_norm_indicator`: a positive example, `ψⱼ = 1_{\{j\}}` on `ℕ`, `μⱼ = 1`.

## Not formalized

The rate computation of the example (the bound of the modulus (3.4.31) through the
symmetrized process, the contraction step and the Cauchy–Schwarz split at a level `N`, and the
resulting rate inequalities) is partly formalized in `SupportVectorMachineSeries.lean`; the
coefficient bounds `A`, `B` there are hypotheses, and the full rate is not derived.
-/

namespace EmpiricalProcess.SupportVectorMachines

open Set Function
open scoped RealInnerProductSpace

variable {𝒳 : Type*}

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a feature map `Φ`, `‖f_β‖_ℍ = ‖β‖` for every `β ∈ H` if and only if `β ↦ f_β` is
injective (equivalently, the features span a dense subspace of `H`). -/
theorem featureNorm_featureFun_eq_norm_iff (Φ : 𝒳 → H) :
    (∀ β, featureNorm Φ (featureFun Φ β) = ‖β‖) ↔ Injective (featureFun Φ) := by
  constructor
  · intro h β γ hβγ
    have h1 : featureFun Φ (β - γ) = featureFun Φ 0 := by
      rw [featureFun_sub, hβγ, sub_self, featureFun_zero]
    have h2 := h (β - γ)
    rw [h1, h 0, norm_zero] at h2
    exact sub_eq_zero.1 (norm_eq_zero.1 h2.symm)
  · intro h β
    rw [featureNorm_featureFun]
    congr 1
    exact h (featureFun_starProjection Φ β)

end General

section Series

/-- The square-summability of the series feature map at `x`. -/
theorem memℓp_seriesFeature {μ : ℕ → ℝ} {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2) (x : 𝒳) :
    Memℓp (fun j => Real.sqrt (μ j) * ψ j x) 2 := by
  refine memℓp_gen ?_
  convert hs x using 1
  funext j
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (hμ j)]

/-- The feature map `Φ(x) = (√μⱼ ψⱼ(x))ⱼ ∈ ℓ²` of the series kernel (Example 3.4.37). -/
noncomputable def seriesFeature {μ : ℕ → ℝ} {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2) (x : 𝒳) : lp (fun _ : ℕ => ℝ) 2 :=
  ⟨fun j => Real.sqrt (μ j) * ψ j x, memℓp_seriesFeature hμ hs x⟩

variable {μ : ℕ → ℝ} {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 ≤ μ j)
  (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2)

/-- The kernel of the series feature map is `K(x, y) = ∑ⱼ μⱼ ψⱼ(x) ψⱼ(y)`. -/
theorem featureKernel_seriesFeature (x y : 𝒳) :
    featureKernel (seriesFeature hμ hs) x y = ∑' j, μ j * ψ j x * ψ j y := by
  rw [featureKernel, lp.inner_eq_tsum]
  congr 1
  funext j
  change ⟪Real.sqrt (μ j) * ψ j x, Real.sqrt (μ j) * ψ j y⟫ = _
  rw [real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
  have := Real.mul_self_sqrt (hμ j)
  linear_combination (ψ j x * ψ j y) * this

/-- The functions of the RKHS: `f_β(x) = ∑ⱼ θⱼ ψⱼ(x)` with `θⱼ = √μⱼ βⱼ`. -/
theorem featureFun_seriesFeature (β : lp (fun _ : ℕ => ℝ) 2) (x : 𝒳) :
    featureFun (seriesFeature hμ hs) β x = ∑' j, Real.sqrt (μ j) * β j * ψ j x := by
  rw [featureFun, lp.inner_eq_tsum]
  congr 1
  funext j
  change ⟪Real.sqrt (μ j) * ψ j x, β j⟫ = _
  rw [real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
  ring

/-- `‖β‖² = ∑ⱼ θⱼ²/μⱼ` for `θⱼ = √μⱼ βⱼ`, when every `μⱼ > 0`. -/
theorem norm_sq_eq_tsum_div (hμ' : ∀ j, 0 < μ j) (β : lp (fun _ : ℕ => ℝ) 2) :
    ‖β‖ ^ 2 = ∑' j, (Real.sqrt (μ j) * β j) ^ 2 / μ j := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  congr 1
  funext j
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hμ' j).le]
  field_simp [(hμ' j).ne']

/-- Every coefficient sequence `θ` with `∑ θⱼ²/μⱼ < ∞` is `θⱼ = √μⱼ βⱼ` for some `β ∈ ℓ²`. -/
theorem exists_lp_of_summable (hμ' : ∀ j, 0 < μ j) {θ : ℕ → ℝ}
    (hθ : Summable fun j => θ j ^ 2 / μ j) :
    ∃ β : lp (fun _ : ℕ => ℝ) 2, ∀ j, Real.sqrt (μ j) * β j = θ j := by
  have hmem : Memℓp (fun j => θ j / Real.sqrt (μ j)) 2 := by
    refine memℓp_gen ?_
    convert hθ using 1
    funext j
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (hμ' j).le]
  refine ⟨⟨_, hmem⟩, fun j => ?_⟩
  change Real.sqrt (μ j) * (θ j / Real.sqrt (μ j)) = θ j
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 (hμ' j)).ne']

/-- **Example 3.4.37** (p. 472), the RKHS of a series kernel, corrected: the norm formula
`‖∑ⱼ θⱼ ψⱼ‖²_ℍ = ∑ⱼ θⱼ²/μⱼ` (with `θⱼ = √μⱼ βⱼ`, `β ∈ ℓ²`) holds for every coefficient
sequence if and only if `β ↦ ∑ⱼ √μⱼ βⱼ ψⱼ` is injective on `ℓ²` (uniqueness of the
expansion). -/
theorem seriesRKHS_norm_iff (hμ' : ∀ j, 0 < μ j) :
    (∀ β : lp (fun _ : ℕ => ℝ) 2, featureNorm (seriesFeature hμ hs)
        (featureFun (seriesFeature hμ hs) β) ^ 2 = ∑' j, (Real.sqrt (μ j) * β j) ^ 2 / μ j) ↔
      Injective (featureFun (seriesFeature hμ hs)) := by
  rw [← featureNorm_featureFun_eq_norm_iff]
  refine forall_congr' fun β => ?_
  rw [← norm_sq_eq_tsum_div hμ' β]
  have h0 : 0 ≤ featureNorm (seriesFeature hμ hs) (featureFun (seriesFeature hμ hs) β) := by
    rw [featureNorm_featureFun]; exact norm_nonneg _
  exact pow_left_inj₀ h0 (norm_nonneg _) two_ne_zero

end Series

/-! ### Linear independence does not suffice -/

/-- The functions of the counterexample: `ψ₀(x) = 2^{−x}` for `x ≥ 1`, `ψ₀(0) = 0`, and
`ψⱼ = 1_{\{j\}}` for `j ≥ 1`, on `𝒳 = ℕ`. -/
noncomputable def ctrPsi (j x : ℕ) : ℝ :=
  if j = 0 then (if x = 0 then 0 else (1 / 2 : ℝ) ^ x) else (if x = j then 1 else 0)

theorem ctrPsi_eq_zero {j x : ℕ} (hj : j ≠ 0) (hjx : j ≠ x) : ctrPsi j x = 0 := by
  simp [ctrPsi, hj, Ne.symm hjx]

theorem summable_ctrPsi_sq (x : ℕ) : Summable fun j => (1 : ℝ) * ctrPsi j x ^ 2 := by
  refine summable_of_ne_finset_zero (s := {0, x}) fun j hj => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rw [ctrPsi_eq_zero hj.1 hj.2]
  ring

theorem linearIndependent_ctrPsi : LinearIndependent ℝ ctrPsi := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  have hev : ∀ x, ∑ i ∈ s, g i * ctrPsi i x = 0 := fun x => by
    have := congrFun hg x
    simpa [Finset.sum_apply] using this
  -- evaluate far out: only `ψ₀` contributes
  set N := s.sup id + 1
  have hN : ∀ i ∈ s, i ≠ N := fun i hi => by
    have : i ≤ s.sup id := Finset.le_sup (f := id) hi
    omega
  have hg0 : 0 ∈ s → g 0 = 0 := fun h0 => by
    have h := hev N
    rw [← Finset.add_sum_erase s _ h0, Finset.sum_eq_zero fun i hi => by
      rw [ctrPsi_eq_zero (Finset.ne_of_mem_erase hi) (hN i (Finset.mem_of_mem_erase hi)),
        mul_zero]] at h
    have hN0 : N ≠ 0 := by omega
    simp only [ctrPsi, add_zero, hN0] at h
    exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (by norm_num))
  intro i hi
  by_cases hi0 : i = 0
  · exact hi0 ▸ hg0 (hi0 ▸ hi)
  · have h := hev i
    rw [← Finset.add_sum_erase s _ hi, Finset.sum_eq_zero fun k hk => ?_] at h
    · simpa [ctrPsi, hi0] using h
    · by_cases hk0 : k = 0
      · subst hk0; rw [hg0 (Finset.mem_of_mem_erase hk), zero_mul]
      · rw [ctrPsi_eq_zero hk0 (Finset.ne_of_mem_erase hk), mul_zero]

/-- The coefficients `(−1, 2^{−1}, 2^{−2}, …)`. -/
noncomputable def ctrCoef (j : ℕ) : ℝ := if j = 0 then -1 else (1 / 2 : ℝ) ^ j

theorem memℓp_ctrCoef : Memℓp ctrCoef 2 := by
  refine memℓp_gen ?_
  rw [ENNReal.toReal_ofNat]
  refine (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).of_nonneg_of_le (fun j => by positivity) fun j => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  by_cases hj : j = 0
  · simp [ctrCoef, hj]
  · simp only [ctrCoef, hj, ↓reduceIte]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num

theorem tsum_ctrPsi_ctrCoef (x : ℕ) : ∑' j, ctrCoef j * ctrPsi j x = 0 := by
  rw [tsum_eq_sum (s := {0, x}) fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [ctrPsi_eq_zero hj.1 hj.2, mul_zero]]
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx; simp [ctrPsi]
  · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ x)]
    simp [ctrPsi, ctrCoef, hx.ne']

/-- **Book imprecision in Example 3.4.37** (p. 472): the `ψⱼ` of `ctrPsi` are linearly
independent and `∑ⱼ ψⱼ(x)² < ∞` for every `x`, yet for the weights `μⱼ = 1` the norm formula
`‖∑ⱼ θⱼ ψⱼ‖²_ℍ = ∑ⱼ θⱼ²/μⱼ` fails: `θ = (−1, 2^{−1}, 2^{−2}, …)` gives the zero function, with
RKHS norm `0`, while `∑ θⱼ² = 4/3`. Uniqueness of the expansion (`seriesRKHS_norm_iff`) is needed
in place of linear independence. -/
theorem not_seriesRKHS_norm_of_linearIndependent :
    LinearIndependent ℝ ctrPsi ∧
    ¬ ∀ β : lp (fun _ : ℕ => ℝ) 2,
      featureNorm (seriesFeature (μ := fun _ => 1) (fun _ => zero_le_one) summable_ctrPsi_sq)
        (featureFun (seriesFeature (μ := fun _ => 1) (fun _ => zero_le_one) summable_ctrPsi_sq)
          β) ^ 2 = ∑' j, (Real.sqrt 1 * β j) ^ 2 / 1 := by
  refine ⟨linearIndependent_ctrPsi, fun h => ?_⟩
  have hinj := (seriesRKHS_norm_iff (μ := fun _ => 1) (fun _ => zero_le_one) summable_ctrPsi_sq
    (fun _ => one_pos)).1 h
  set β : lp (fun _ : ℕ => ℝ) 2 := ⟨ctrCoef, memℓp_ctrCoef⟩
  have hβ : featureFun (seriesFeature (μ := fun _ => 1) (fun _ => zero_le_one)
      summable_ctrPsi_sq) β = featureFun (seriesFeature (μ := fun _ => 1) (fun _ => zero_le_one)
      summable_ctrPsi_sq) 0 := by
    funext x
    rw [featureFun_zero, featureFun_seriesFeature]
    simp only [Real.sqrt_one, one_mul, Pi.zero_apply]
    exact tsum_ctrPsi_ctrCoef x
  have := congrFun (congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => (f : ℕ → ℝ)) (hinj hβ)) 0
  simp [β, ctrCoef] at this

/-- The indicators `ψⱼ = 1_{\{j\}}` on `ℕ`. -/
noncomputable def indPsi (j x : ℕ) : ℝ := if x = j then 1 else 0

theorem summable_indPsi_sq (x : ℕ) : Summable fun j => (1 : ℝ) * indPsi j x ^ 2 := by
  refine summable_of_ne_finset_zero (s := {x}) fun j hj => ?_
  simp only [Finset.mem_singleton] at hj
  simp [indPsi, Ne.symm hj]

/-- **Non-vacuity of `seriesRKHS_norm_iff`**: for `ψⱼ = 1_{\{j\}}` on `ℕ` and `μⱼ = 1`,
`f_β = β` is injective, so the norm formula `‖∑ θⱼ ψⱼ‖²_ℍ = ∑ θⱼ²/μⱼ` holds for every `β ∈ ℓ²`. -/
theorem seriesRKHS_norm_indicator (β : lp (fun _ : ℕ => ℝ) 2) :
    featureNorm (seriesFeature (μ := fun _ => 1) (fun _ => zero_le_one) summable_indPsi_sq)
      (featureFun (seriesFeature (μ := fun _ => 1) (fun _ => zero_le_one) summable_indPsi_sq)
        β) ^ 2 = ∑' j, (Real.sqrt 1 * β j) ^ 2 / 1 := by
  refine (seriesRKHS_norm_iff (μ := fun _ => 1) (fun _ => zero_le_one) summable_indPsi_sq
    (fun _ => one_pos)).2 (fun β γ h => ?_) β
  have hf : ∀ (b : lp (fun _ : ℕ => ℝ) 2) x, featureFun (seriesFeature (μ := fun _ => 1)
      (fun _ => zero_le_one) summable_indPsi_sq) b x = b x := fun b x => by
    rw [featureFun_seriesFeature, tsum_eq_single x fun j hj => by simp [indPsi, Ne.symm hj]]
    simp [indPsi]
  ext x
  have := congrFun h x
  rwa [hf, hf] at this

end EmpiricalProcess.SupportVectorMachines
