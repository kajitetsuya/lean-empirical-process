/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SupportVectorMachines

/-!
# The reproducing kernel Hilbert space of a feature map (Lemma 3.4.28)

van der Vaart and Wellner (2023), §3.4.12, Lemma 3.4.28 and (3.4.32) (pp. 462–466). Let
`Φ : 𝒳 → H` be a feature map into a real Hilbert space, `K(x, y) = ⟨Φ(x), Φ(y)⟩` its kernel and
`H₀` the closed linear span of `Φ(𝒳)`. The functions `f_β(x) = ⟨Φ(x), β⟩`, `β ∈ H`, form the
space `ℍ` of the lemma; it is normed by
`‖f‖_ℍ = inf {‖β‖ : f_β = f}`, which equals `‖Pβ‖` for `f = f_β`, `P` the projection onto `H₀`,
and its inner product is obtained from the norm by polarization. This is the reproducing kernel
Hilbert space of `K`, constructed from the given feature map instead of from a Gaussian process
as in the book's proof.

## Main results

* `featureFun_injOn`: `β ↦ f_β` is injective on `H₀` (the one-to-one correspondence in the
  proof of Lemma 3.4.28).
* `featureNorm_featureFun`: `‖f_β‖_ℍ = ‖Pβ‖`; `featureNorm_featureFun_of_mem`: `= ‖β‖` on `H₀`.
* `featureInner_featureFun`: `⟨f_β, f_γ⟩_ℍ = ⟨Pβ, Pγ⟩`.
* `featureFun_feature_apply` and `exists_mem_span_kernel_featureNorm_sub_lt` (part (i):
  `K(x, ·) = f_{Φ(x)} ∈ ℍ`, and the span of these functions is dense in `ℍ`),
  `featureFun_apply_eq_featureInner` (part (ii), the reproducing property
  `f(x) = ⟨K(x, ·), f⟩_ℍ`), `kernel_eq_featureInner` (part (iii)) and `featureNorm_kernel`.
* `abs_featureFun_le` (3.4.32): `|f(x)| ≤ ‖f‖_ℍ √K(x, x)`.
* `isMinOn_featureCrit_iff`: the last assertion of **Lemma 3.4.28** (p. 462), corrected:
  `β` minimizes `n⁻¹ ∑ ℓᵢ(⟨Φ(Xᵢ), β⟩) + λ‖β‖²` over `H` if and only if `β ∈ H₀` and `f_β`
  minimizes `f ↦ n⁻¹ ∑ ℓᵢ(f(Xᵢ)) + λ‖f‖²_ℍ` over `ℍ` (`λ > 0`). The code's `lam` plays the
  role of the book's `λ²`.
* `not_isMinOn_featureCrit_of_rkhsCrit`, `not_isMinOn_featureCrit_of_rkhsCrit_euclidean`:
  **book error** — the book's form ("`β` minimizes iff `f_β ∈ ℍ` and `f_β` minimizes") is false
  in the direction "if": `f_β ∈ ℍ` always holds, and `f_β` can minimize while `β ∉ H₀` does
  not (example in `ℝ²`).

## Generality and what is not formalized

* The construction starts from an arbitrary feature map into an arbitrary real Hilbert space; the
  losses `ℓᵢ` are arbitrary. Every symmetric nonnegative-definite `K` admits a feature map (the
  book's proof uses the Gaussian process with covariance `K`); that existence statement and part
  (v) (injectivity of `x ↦ K(x, ·)` for strictly positive-definite `K`) are in
  `ReproducingKernelExistence.lean`. The completeness of `ℍ` is not stated separately:
  `β ↦ f_β` is an isometry from the Hilbert space `H₀` onto `ℍ` (`featureFun_injOn`,
  `featureNorm_featureFun_of_mem`, `featureFun_starProjection`).
-/

namespace EmpiricalProcess.SupportVectorMachines

open Set
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {𝒳 : Type*}

/-- The function `f_β(x) = ⟨Φ(x), β⟩` attached to `β ∈ H` (Lemma 3.4.28). -/
def featureFun (Φ : 𝒳 → H) (β : H) : 𝒳 → ℝ := fun x => ⟪Φ x, β⟫

/-- The kernel `K(x, y) = ⟨Φ(x), Φ(y)⟩`. -/
def featureKernel (Φ : 𝒳 → H) (x y : 𝒳) : ℝ := ⟪Φ x, Φ y⟫

omit [CompleteSpace H] in
theorem featureFun_add (Φ : 𝒳 → H) (β γ : H) :
    featureFun Φ (β + γ) = featureFun Φ β + featureFun Φ γ := by
  funext x; simp [featureFun, inner_add_right]

omit [CompleteSpace H] in
theorem featureFun_smul (Φ : 𝒳 → H) (c : ℝ) (β : H) :
    featureFun Φ (c • β) = c • featureFun Φ β := by
  funext x; simp [featureFun, inner_smul_right]

omit [CompleteSpace H] in
theorem featureFun_zero (Φ : 𝒳 → H) : featureFun Φ 0 = 0 := by
  funext x; simp [featureFun]

omit [CompleteSpace H] in
theorem featureFun_sub (Φ : 𝒳 → H) (β γ : H) :
    featureFun Φ (β - γ) = featureFun Φ β - featureFun Φ γ := by
  funext x; simp [featureFun, inner_sub_right]

theorem featureFun_starProjection (Φ : 𝒳 → H) (β : H) :
    featureFun Φ ((featureSpan Φ).starProjection β) = featureFun Φ β := by
  funext x; exact inner_starProjection_feature Φ x β

omit [CompleteSpace H] in
/-- A vector orthogonal to every feature is orthogonal to `H₀`. -/
theorem featureSpan_le_orthogonal (Φ : 𝒳 → H) {v : H} (hv : ∀ x, ⟪v, Φ x⟫ = 0) :
    featureSpan Φ ≤ (ℝ ∙ v)ᗮ :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hv x)))
    (Submodule.isClosed_orthogonal _)

omit [CompleteSpace H] in
/-- `β ↦ f_β` is injective on `H₀` (proof of Lemma 3.4.28, p. 463). -/
theorem featureFun_injOn (Φ : 𝒳 → H) : InjOn (featureFun Φ) (featureSpan Φ) := by
  intro β hβ γ hγ h
  set v := β - γ
  have hv : ∀ x, ⟪v, Φ x⟫ = 0 := fun x => by
    have := congrFun h x
    simp only [featureFun] at this
    rw [real_inner_comm, inner_sub_right, this, sub_self]
  have hmem : v ∈ featureSpan Φ := (featureSpan Φ).sub_mem hβ hγ
  have := Submodule.mem_orthogonal_singleton_iff_inner_right.1
    (featureSpan_le_orthogonal Φ hv hmem)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- The norm `‖f‖_ℍ = inf {‖β‖ : f_β = f}` of the reproducing kernel Hilbert space. -/
noncomputable def featureNorm (Φ : 𝒳 → H) (f : 𝒳 → ℝ) : ℝ :=
  sInf {r | ∃ β, featureFun Φ β = f ∧ ‖β‖ = r}

/-- Two representatives of the same function have the same projection onto `H₀`. -/
theorem starProjection_eq_of_featureFun_eq (Φ : 𝒳 → H) {β γ : H}
    (h : featureFun Φ β = featureFun Φ γ) :
    (featureSpan Φ).starProjection β = (featureSpan Φ).starProjection γ :=
  featureFun_injOn Φ ((featureSpan Φ).starProjection_apply_mem β)
    ((featureSpan Φ).starProjection_apply_mem γ) (by
      rw [featureFun_starProjection, featureFun_starProjection, h])

/-- `‖f_β‖_ℍ = ‖Pβ‖` (proof of Lemma 3.4.28, p. 463). -/
theorem featureNorm_featureFun (Φ : 𝒳 → H) (β : H) :
    featureNorm Φ (featureFun Φ β) = ‖(featureSpan Φ).starProjection β‖ := by
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨γ, -, rfl⟩; exact norm_nonneg _⟩
      ⟨_, featureFun_starProjection Φ β, rfl⟩
  · refine le_csInf ⟨_, β, rfl, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [← starProjection_eq_of_featureFun_eq Φ hγ]
    exact norm_starProjection_le _ γ

/-- On `H₀`, `β ↦ f_β` is an isometry: `‖f_β‖_ℍ = ‖β‖`. -/
theorem featureNorm_featureFun_of_mem (Φ : 𝒳 → H) {β : H} (hβ : β ∈ featureSpan Φ) :
    featureNorm Φ (featureFun Φ β) = ‖β‖ := by
  rw [featureNorm_featureFun, Submodule.starProjection_eq_self_iff.2 hβ]

theorem featureNorm_featureFun_le (Φ : 𝒳 → H) (β : H) :
    featureNorm Φ (featureFun Φ β) ≤ ‖β‖ := by
  rw [featureNorm_featureFun]; exact norm_starProjection_le _ β

/-- The inner product of `ℍ`, by polarization of `‖·‖_ℍ`. -/
noncomputable def featureInner (Φ : 𝒳 → H) (f g : 𝒳 → ℝ) : ℝ :=
  (featureNorm Φ (f + g) ^ 2 - featureNorm Φ (f - g) ^ 2) / 4

/-- `⟨f_β, f_γ⟩_ℍ = ⟨Pβ, Pγ⟩`. -/
theorem featureInner_featureFun (Φ : 𝒳 → H) (β γ : H) :
    featureInner Φ (featureFun Φ β) (featureFun Φ γ) =
      ⟪(featureSpan Φ).starProjection β, (featureSpan Φ).starProjection γ⟫ := by
  rw [featureInner, ← featureFun_add, ← featureFun_sub, featureNorm_featureFun,
    featureNorm_featureFun, map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
  ring

theorem feature_mem_featureSpan' (Φ : 𝒳 → H) (x : 𝒳) :
    (featureSpan Φ).starProjection (Φ x) = Φ x :=
  Submodule.starProjection_eq_self_iff.2 (feature_mem_featureSpan Φ x)

omit [CompleteSpace H] in
/-- **Lemma 3.4.28 (i)**: `K(x, ·) = f_{Φ(x)}` belongs to `ℍ`. -/
theorem featureFun_feature_apply (Φ : 𝒳 → H) (x : 𝒳) :
    featureFun Φ (Φ x) = fun y => featureKernel Φ x y := by
  funext y; simp [featureFun, featureKernel, real_inner_comm]

/-- **Lemma 3.4.28 (i)**, density: the linear span of the functions `K(x, ·)` is dense in `ℍ`
for `‖·‖_ℍ`: every `f ∈ ℍ` is approximated within any `ε > 0` by a finite linear combination
of kernel sections. -/
theorem exists_mem_span_kernel_featureNorm_sub_lt (Φ : 𝒳 → H) (β : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ Submodule.span ℝ (range fun x => fun y => featureKernel Φ x y),
      featureNorm Φ (featureFun Φ β - g) < ε := by
  have hP : (featureSpan Φ).starProjection β ∈
      closure (Submodule.span ℝ (range Φ) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact (featureSpan Φ).starProjection_apply_mem β
  obtain ⟨γ, hγ, hd⟩ := Metric.mem_closure_iff.1 hP ε hε
  refine ⟨featureFun Φ γ, ?_, ?_⟩
  · refine Submodule.span_induction
      (p := fun γ _ => featureFun Φ γ ∈
        Submodule.span ℝ (range fun x => fun y => featureKernel Φ x y)) ?_ ?_ ?_ ?_ hγ
    · rintro _ ⟨x, rfl⟩
      rw [featureFun_feature_apply]
      exact Submodule.subset_span ⟨x, rfl⟩
    · rw [featureFun_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [featureFun_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [featureFun_smul]; exact Submodule.smul_mem _ c ha
  · have hγ0 : (featureSpan Φ).starProjection γ = γ :=
      Submodule.starProjection_eq_self_iff.2 (Submodule.le_topologicalClosure _ hγ)
    rw [← featureFun_sub, featureNorm_featureFun, map_sub, hγ0, ← dist_eq_norm]
    exact hd

/-- **Lemma 3.4.28 (ii)**, the reproducing property: `f(x) = ⟨K(x, ·), f⟩_ℍ` for `f ∈ ℍ`. -/
theorem featureFun_apply_eq_featureInner (Φ : 𝒳 → H) (β : H) (x : 𝒳) :
    featureFun Φ β x = featureInner Φ (fun y => featureKernel Φ x y) (featureFun Φ β) := by
  rw [← featureFun_feature_apply, featureInner_featureFun, feature_mem_featureSpan']
  exact (inner_starProjection_feature Φ x β).symm

/-- **Lemma 3.4.28 (iii)**: `K(x, y) = ⟨K(x, ·), K(y, ·)⟩_ℍ`. -/
theorem kernel_eq_featureInner (Φ : 𝒳 → H) (x y : 𝒳) :
    featureKernel Φ x y =
      featureInner Φ (fun z => featureKernel Φ x z) (fun z => featureKernel Φ y z) := by
  rw [← featureFun_feature_apply, ← featureFun_feature_apply, featureInner_featureFun,
    feature_mem_featureSpan', feature_mem_featureSpan']
  rfl

/-- `‖K(x, ·)‖²_ℍ = K(x, x)`. -/
theorem featureNorm_kernel (Φ : 𝒳 → H) (x : 𝒳) :
    featureNorm Φ (fun z => featureKernel Φ x z) ^ 2 = featureKernel Φ x x := by
  rw [← featureFun_feature_apply, featureNorm_featureFun_of_mem Φ (feature_mem_featureSpan Φ x),
    featureKernel, real_inner_self_eq_norm_sq]

/-- **(3.4.32)** (p. 466): `|f(x)| ≤ ‖f‖_ℍ √K(x, x)` for `f ∈ ℍ`, by the reproducing property
and the Cauchy–Schwarz inequality. -/
theorem abs_featureFun_le (Φ : 𝒳 → H) (β : H) (x : 𝒳) :
    |featureFun Φ β x| ≤ featureNorm Φ (featureFun Φ β) * Real.sqrt (featureKernel Φ x x) := by
  rw [featureNorm_featureFun, featureKernel, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), mul_comm]
  have : featureFun Φ β x = ⟪Φ x, (featureSpan Φ).starProjection β⟫ :=
    (inner_starProjection_feature Φ x β).symm
  rw [this]
  exact abs_real_inner_le_norm _ _

/-- The criterion `f ↦ n⁻¹ ∑ ℓᵢ(f(Xᵢ)) + λ‖f‖²_ℍ` over `ℍ` (Lemma 3.4.28, p. 462). -/
noncomputable def rkhsCrit {n : ℕ} (Φ : 𝒳 → H) (X : Fin n → 𝒳) (ℓ : Fin n → ℝ → ℝ) (lam : ℝ)
    (f : 𝒳 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ℓ i (f (X i)) + lam * featureNorm Φ f ^ 2

/-- The criterion over `H` dominates the one over `ℍ`, with equality on `H₀`. -/
theorem rkhsCrit_featureFun_le {n : ℕ} (Φ : 𝒳 → H) (X : Fin n → 𝒳) (ℓ : Fin n → ℝ → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (β : H) :
    rkhsCrit Φ X ℓ lam (featureFun Φ β) ≤ featureCrit Φ X ℓ lam β := by
  unfold rkhsCrit featureCrit
  have h := featureNorm_featureFun_le Φ β
  have h0 : 0 ≤ featureNorm Φ (featureFun Φ β) := by
    rw [featureNorm_featureFun]; exact norm_nonneg _
  have : featureNorm Φ (featureFun Φ β) ^ 2 ≤ ‖β‖ ^ 2 := pow_le_pow_left₀ h0 h 2
  simp only [featureFun]
  nlinarith

theorem rkhsCrit_featureFun_eq_of_mem {n : ℕ} (Φ : 𝒳 → H) (X : Fin n → 𝒳)
    (ℓ : Fin n → ℝ → ℝ) (lam : ℝ) {β : H} (hβ : β ∈ featureSpan Φ) :
    rkhsCrit Φ X ℓ lam (featureFun Φ β) = featureCrit Φ X ℓ lam β := by
  unfold rkhsCrit featureCrit
  rw [featureNorm_featureFun_of_mem Φ hβ]
  rfl

/-- **The last assertion of Lemma 3.4.28** (p. 462), in corrected form: for `λ > 0`, `β`
minimizes `n⁻¹ ∑ ℓᵢ(⟨Φ(Xᵢ), β⟩) + λ‖β‖²` over `H` if and only if `β ∈ H₀` and `f_β` minimizes
`f ↦ n⁻¹ ∑ ℓᵢ(f(Xᵢ)) + λ‖f‖²_ℍ` over `ℍ = {f_γ : γ ∈ H}`. The losses `ℓᵢ` are arbitrary. -/
theorem isMinOn_featureCrit_iff {n : ℕ} (Φ : 𝒳 → H) (X : Fin n → 𝒳) (ℓ : Fin n → ℝ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (β : H) :
    (∀ β', featureCrit Φ X ℓ lam β ≤ featureCrit Φ X ℓ lam β') ↔
      β ∈ featureSpan Φ ∧ ∀ β', rkhsCrit Φ X ℓ lam (featureFun Φ β) ≤
        rkhsCrit Φ X ℓ lam (featureFun Φ β') := by
  constructor
  · intro h
    have hβ := mem_of_isMinOn_featureCrit Φ X ℓ hlam h
    refine ⟨hβ, fun β' => ?_⟩
    set P := (featureSpan Φ).starProjection β'
    rw [rkhsCrit_featureFun_eq_of_mem Φ X ℓ lam hβ, ← featureFun_starProjection Φ β',
      rkhsCrit_featureFun_eq_of_mem Φ X ℓ lam ((featureSpan Φ).starProjection_apply_mem β')]
    exact h _
  · rintro ⟨hβ, h⟩ β'
    rw [← rkhsCrit_featureFun_eq_of_mem Φ X ℓ lam hβ]
    exact (h β').trans (rkhsCrit_featureFun_le Φ X ℓ hlam.le β')

/-- **Book error in Lemma 3.4.28** (p. 462): the book states that `β` minimizes the criterion
over `H` if and only if `f_β ∈ ℍ` and `f_β` minimizes the criterion over `ℍ`. The direction
"if" fails. Let `e, u` be orthonormal, `Φ ≡ e` on one input, one observation with the loss
`ℓ(t) = (t − 2)²`, `λ = 1`, and `β = e + u ∉ H₀ = ℝe`. Then `f_β = f_e` minimizes
`(f(x) − 2)² + ‖f‖²_ℍ` over `ℍ` (value `2`), but `β` does not minimize
`(⟨e, β⟩ − 2)² + ‖β‖²` over `H` (value `3` at `β`, `2` at `e`). The condition `β ∈ H₀` of
`isMinOn_featureCrit_iff` is needed. -/
theorem not_isMinOn_featureCrit_of_rkhsCrit {e u : H} (he : ‖e‖ = 1) (hu : ‖u‖ = 1)
    (heu : ⟪e, u⟫ = 0) :
    (∀ β', rkhsCrit (n := 1) (fun _ : Unit => e) (fun _ => ()) (fun _ t => (t - 2) ^ 2) 1
        (featureFun (fun _ : Unit => e) (e + u)) ≤
      rkhsCrit (n := 1) (fun _ : Unit => e) (fun _ => ()) (fun _ t => (t - 2) ^ 2) 1
        (featureFun (fun _ : Unit => e) β')) ∧
    ¬ ∀ β', featureCrit (n := 1) (fun _ : Unit => e) (fun _ => ()) (fun _ t => (t - 2) ^ 2) 1
        (e + u) ≤
      featureCrit (n := 1) (fun _ : Unit => e) (fun _ => ()) (fun _ t => (t - 2) ^ 2) 1 β' := by
  set Φ : Unit → H := fun _ => e
  set ℓ : Fin 1 → ℝ → ℝ := fun _ t => (t - 2) ^ 2
  have hcrit : ∀ γ : H, featureCrit (n := 1) Φ (fun _ => ()) ℓ 1 γ =
      (⟪e, γ⟫ - 2) ^ 2 + ‖γ‖ ^ 2 := fun γ => by
    simp [featureCrit, Φ, ℓ]
  have hge : ∀ γ : H, 2 ≤ featureCrit (n := 1) Φ (fun _ => ()) ℓ 1 γ := fun γ => by
    rw [hcrit]
    have h1 := abs_real_inner_le_norm e γ
    rw [he, one_mul] at h1
    have h2 : ⟪e, γ⟫ ^ 2 ≤ ‖γ‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (⟪e, γ⟫ - 1)]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hfe : featureFun Φ (e + u) = featureFun Φ e := by
    funext x; simp [featureFun, Φ, inner_add_right, heu]
  have he0 : e ∈ featureSpan Φ := feature_mem_featureSpan Φ ()
  refine ⟨fun β' => ?_, fun h => ?_⟩
  · rw [hfe, rkhsCrit_featureFun_eq_of_mem Φ _ ℓ 1 he0, hcrit, hee, he,
      ← featureFun_starProjection Φ β',
      rkhsCrit_featureFun_eq_of_mem Φ _ ℓ 1 ((featureSpan Φ).starProjection_apply_mem β')]
    have := hge ((featureSpan Φ).starProjection β')
    norm_num at this ⊢
    linarith
  · have h1 := h e
    rw [hcrit, hcrit, hee, he, inner_add_right, hee, heu, norm_add_sq_real, he, hu, heu] at h1
    norm_num at h1

/-- The counterexample of `not_isMinOn_featureCrit_of_rkhsCrit` in `ℝ²`: `e = e₁`, `u = e₂`,
`β = e₁ + e₂`. -/
theorem not_isMinOn_featureCrit_of_rkhsCrit_euclidean :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 ∧
    ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 ∧
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫ = 0 :=
  ⟨by simp, by simp, by simp [EuclideanSpace.inner_single_left]⟩

/-- **Non-vacuity of `isMinOn_featureCrit_iff`**: with `H = ℝ`, the feature map `Φ ≡ 1` on one
input, the squared loss `ℓ(t) = (t − 2)²` at one observation and `λ = 1`, the criterion
`(β − 2)² + β²` is minimized at `β = 1 ∈ H₀`; so both sides of the equivalence hold. -/
theorem isMinOn_featureCrit_nonvacuous :
    ∀ β' : ℝ, featureCrit (n := 1) (fun _ : Unit => (1 : ℝ)) (fun _ => ()) (fun _ t => (t - 2) ^ 2)
      1 1 ≤ featureCrit (n := 1) (fun _ : Unit => (1 : ℝ)) (fun _ => ()) (fun _ t => (t - 2) ^ 2)
      1 β' := by
  intro β'
  simp only [featureCrit, Nat.cast_one, inv_one, Finset.univ_unique, Finset.sum_singleton,
    one_mul, real_inner_eq_re_inner, RCLike.re_to_real, Real.norm_eq_abs, sq_abs]
  simp only [inner, star_one, mul_one]
  nlinarith [sq_nonneg (β' - 1)]

end EmpiricalProcess.SupportVectorMachines
