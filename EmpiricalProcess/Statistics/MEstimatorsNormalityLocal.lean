/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimatorsNormality
import EmpiricalProcess.Weak.LInfty
import EmpiricalProcess.Donsker.ChangingClasses

/-!
# Asymptotic normality of i.i.d. M-estimators at the `√n` rate (Theorem 3.2.22)

van der Vaart and Wellner (2023), §3.2.4.1 (pp. 411–413): condition (3.2.21), Theorem 3.2.22
and (3.2.23).

## Setting and encodings

* Observations: `(𝒳ⁿ, Pⁿ)` for each `n` (`Measure.pi`), the setting of the library's
  Theorems 2.11.24 and 2.11.25 (`Donsker/ChangingClasses.lean`, `Donsker/BracketingArrays.lean`).
  Estimators and the sequences `θ̃ₙ` are arbitrary maps `(Fin n → 𝒳) → E`.
* Parameter space: a finite-dimensional real inner product space `E` with an orthonormal basis
  `b = (b_i)` (the book: Euclidean space with the unit vectors `eᵢ`).
* `localDiff m θ₀ n h = √n (m_{θ₀+h/√n} − m_θ₀)` (p. 412), so that the book's
  `(ṁ_{n,θ₀})ᵢ = √n(m_{θ₀+eᵢ/√n} − m_θ₀)` is `localDiff m θ₀ n (b i)`, and
  `localScore P m θ₀ b y = ∑ᵢ 𝔾ₙ(ṁ_{n,θ₀})ᵢ bᵢ` is `𝔾ₙ ṁ_{n,θ₀}`.
* The limit process. Only the second moments of the linear, zero-mean Gaussian process `G`
  enter the proof of (3.2.21). For a linear `G` on `E`, `E(G(g) − G(h))² = ⟪Σ(g − h), g − h⟫`
  for a linear map `Σ` (the covariance operator of `G`), and conversely; the hypothesis
  `E(G(g) − G(h))²` of the book is therefore written `⟪Σ(g − h), g − h⟫`.
* The second display of Theorem 3.2.22 (`lim_{δ↓0} P(m_{θ₀+δg} − m_{θ₀+δh})²/δ² = …`) is used
  only along `δ = n^{-1/2}`, where it reads
  `P(localDiff m θ₀ n g − localDiff m θ₀ n h)² → ⟪Σ(g − h), g − h⟫`; this sequence form is the
  hypothesis (weaker than the book's).
* The first display (uniform `L₂` continuity) and the entropy conditions (3.2.8)/(3.2.9) are
  used in the book only to make `h ↦ 𝔾ₙ localDiff m θ₀ n h` asymptotically tight in
  `ℓ^∞{‖h‖ ≤ K}` through Theorem 2.11.24 or 2.11.25. Here asymptotic uniform equicontinuity in
  probability of these processes for every `K` is the hypothesis of the core theorem
  `tendstoZero_localRem`; `…_of_changingClassUniformEntropy` derives it from the hypotheses of
  Theorem 2.11.24 (`ChangingClassUniformEntropy`) on the localized classes, and
  `Statistics/MEstimatorsNormalityBracketing.lean` derives it from (3.2.9) and the first display
  (`asymptoticallyEquicontinuous_localDiff_of_bracketing`).

## Main results

* `tendsto_integral_localRem_sq`: the marginal step of the proof (p. 412): for every `h`,
  `P(√n(m_{θ₀+h/√n} − m_θ₀) − h'ṁ_{n,θ₀})² → E(G(h) − ∑ hᵢ G(eᵢ))² = 0`.
* `tendsto_measure_exists_lt_abs_localRem`: `h ↦ 𝔾ₙ(√n(m_{θ₀+h/√n} − m_θ₀) − h'ṁ_{n,θ₀})`
  tends to zero in outer probability in `ℓ^∞{‖h‖ ≤ K}` for every `K`.
* `tendstoZero_localRem`: **Theorem 3.2.22, (3.2.21)** for every `θ̃ₙ = θ₀ + O*_P(n^{-1/2})`.
* `tendstoZero_sqrt_mul_sub_add_localScore`: **Theorem 3.2.22, second assertion**
  (`√n(θ̂ₙ − θ₀) = −V⁻¹𝔾ₙṁ_{n,θ₀} + o*_P(1)`), through Theorem 3.2.16; the rate
  `√n(θ̂ₙ − θ₀) = O*_P(1)` is a hypothesis (the book obtains it from Theorem 3.2.5; under (3.2.9)
  it is derived in `Statistics/MEstimatorsNormalityBracketing.lean`,
  `tendstoZero_sqrt_mul_sub_add_localScore_of_bracketing`).
-/

namespace EmpiricalProcess.MEstimators

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The localized criterion functions `√n (m_{θ₀+h/√n} − m_θ₀)` of Theorem 3.2.22 (p. 412). -/
noncomputable def localDiff (m : E → 𝒳 → ℝ) (θ0 : E) (n : ℕ) (h : E) : 𝒳 → ℝ :=
  fun x => Real.sqrt n * (m (θ0 + (Real.sqrt n)⁻¹ • h) x - m θ0 x)

/-- The score process `𝔾ₙ ṁ_{n,θ₀} = ∑ᵢ 𝔾ₙ(√n(m_{θ₀+bᵢ/√n} − m_θ₀)) bᵢ` of Theorem 3.2.22
(p. 412), for an orthonormal basis `b`. -/
noncomputable def localScore (P : Measure 𝒳) (m : E → 𝒳 → ℝ) (θ0 : E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {n : ℕ} (y : Fin n → 𝒳) : E :=
  ∑ i, empProc P (localDiff m θ0 n (b i)) y • b i

/-- The remainder `√n(m_{θ₀+h/√n} − m_θ₀) − h'ṁ_{n,θ₀}` in (3.2.21) (p. 412). -/
noncomputable def localRem (m : E → 𝒳 → ℝ) (θ0 : E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (n : ℕ) (h : E) : 𝒳 → ℝ :=
  fun x => localDiff m θ0 n h x - ∑ i, ⟪b i, h⟫ * localDiff m θ0 n (b i) x

omit [MeasurableSpace 𝒳] in
theorem localDiff_zero (m : E → 𝒳 → ℝ) (θ0 : E) (n : ℕ) : localDiff m θ0 n 0 = 0 := by
  funext x
  simp [localDiff]

omit [MeasurableSpace 𝒳] in
theorem localDiff_sqrt_smul (m : E → 𝒳 → ℝ) (θ0 θ : E) {n : ℕ} (hn : 1 ≤ n) :
    localDiff m θ0 n (Real.sqrt n • (θ - θ0)) = fun x => Real.sqrt n * (m θ x - m θ0 x) := by
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  funext x
  simp [localDiff, smul_smul, inv_mul_cancel₀ hs]

omit [IsProbabilityMeasure P] in
/-- For `L₂(P)`-functions near `θ₀`, the localized functions at `‖h‖ ≤ K` are eventually in
`L₂(P)`. -/
theorem eventually_memLp_localDiff (m : E → 𝒳 → ℝ) (θ0 : E) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (h2 : ∀ θ, ‖θ - θ0‖ < δ0 → MemLp (fun x => m θ x - m θ0 x) 2 P) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : E, ‖h‖ ≤ K → MemLp (localDiff m θ0 n h) 2 P := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_gt_atTop (max K 0 / δ0), eventually_ge_atTop 1] with n hn hn1
  intro h hh
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hlt : ‖(θ0 + (Real.sqrt n)⁻¹ • h) - θ0‖ < δ0 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn,
      inv_mul_lt_iff₀ hsn]
    rw [div_lt_iff₀ hδ0] at hn
    nlinarith [le_max_left K 0]
  exact (h2 _ hlt).const_mul _

/-! ### The marginal step: `P(√n(m_{θ₀+h/√n} − m_θ₀) − h'ṁ_{n,θ₀})² → 0` -/

section Marginal

variable {ι : Type*} [Fintype ι]

omit [IsProbabilityMeasure P] in
/-- **Polarization** (p. 412: "By using the formula `2⟨x, y⟩ = ‖x − y‖² − ‖x‖² − ‖y‖²`"):
the covariances of the localized functions converge,
`P(√n(m_{θ₀+g/√n} − m_θ₀))(√n(m_{θ₀+h/√n} − m_θ₀)) → (⟪Σg, h⟫ + ⟪Σh, g⟫)/2`, when
`P(localDiff g − localDiff h)² → ⟪Σ(g − h), g − h⟫`. -/
theorem tendsto_integral_localDiff_mul (m : E → 𝒳 → ℝ) (θ0 : E) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (h2 : ∀ θ, ‖θ - θ0‖ < δ0 → MemLp (fun x => m θ x - m θ0 x) 2 P) (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (g h : E) :
    Tendsto (fun n : ℕ => ∫ x, localDiff m θ0 n g x * localDiff m θ0 n h x ∂P) atTop
      (𝓝 ((⟪S g, h⟫ + ⟪S h, g⟫) / 2)) := by
  have hlim := (((hcov g 0).add (hcov h 0)).sub (hcov g h)).div_const 2
  have hval : (⟪S (g - 0), g - 0⟫ + ⟪S (h - 0), h - 0⟫ - ⟪S (g - h), g - h⟫) / 2 =
      (⟪S g, h⟫ + ⟪S h, g⟫) / 2 := by
    simp only [sub_zero, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_memLp_localDiff m θ0 hδ0 h2 (max ‖g‖ ‖h‖)] with n hn
  have hg := hn g (le_max_left _ _)
  have hh := hn h (le_max_right _ _)
  simp only [localDiff_zero, Pi.zero_apply, sub_zero]
  rw [← integral_add hg.integrable_sq hh.integrable_sq]
  calc _ = (∫ x, (localDiff m θ0 n g x ^ 2 + localDiff m θ0 n h x ^ 2 -
        (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2) ∂P) / 2 := by
        have i1 : Integrable (fun x => localDiff m θ0 n g x ^ 2 + localDiff m θ0 n h x ^ 2) P :=
          hg.integrable_sq.add hh.integrable_sq
        have i2 : Integrable (fun x => (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2) P :=
          (hg.sub hh).integrable_sq
        rw [integral_sub i1 i2]
    _ = ∫ x, (localDiff m θ0 n g x ^ 2 + localDiff m θ0 n h x ^ 2 -
        (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2) / 2 ∂P := (integral_div _ _).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- The limit bilinear form `(⟪Σx, y⟫ + ⟪Σy, x⟫)/2` is linear in its first argument along the
expansion `h = ∑ᵢ ⟪bᵢ, h⟫ bᵢ`. -/
theorem sum_inner_mul_symmForm (S : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) (h y : E) :
    ∑ i, ⟪b i, h⟫ * ((⟪S (b i), y⟫ + ⟪S y, b i⟫) / 2) = (⟪S h, y⟫ + ⟪S y, h⟫) / 2 := by
  have e1 : ∑ i, ⟪b i, h⟫ * ⟪S (b i), y⟫ = ⟪S h, y⟫ := by
    conv_rhs => rw [← b.sum_repr' h]
    rw [map_sum, sum_inner]
    simp only [map_smul, real_inner_smul_left]
  have e2 : ∑ i, ⟪b i, h⟫ * ⟪S y, b i⟫ = ⟪S y, h⟫ := by
    conv_rhs => rw [← b.sum_repr' h]
    rw [inner_sum]
    simp only [real_inner_smul_right]
  rw [← e1, ← e2, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [IsProbabilityMeasure P] in
/-- **The marginal step of the proof of Theorem 3.2.22** (p. 412): under the covariance
condition, `P(√n(m_{θ₀+h/√n} − m_θ₀) − h'ṁ_{n,θ₀})² → E(G(h) − ∑ᵢ hᵢ G(eᵢ))² = 0` for every
`h`, by the linearity of `G` (here: of the limit form `⟪Σ·, ·⟫`). -/
theorem tendsto_integral_localRem_sq (m : E → 𝒳 → ℝ) (θ0 : E) (b : OrthonormalBasis ι ℝ E)
    {δ0 : ℝ} (hδ0 : 0 < δ0)
    (h2 : ∀ θ, ‖θ - θ0‖ < δ0 → MemLp (fun x => m θ x - m θ0 x) 2 P) (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (h : E) : Tendsto (fun n : ℕ => ∫ x, localRem m θ0 b n h x ^ 2 ∂P) atTop (𝓝 0) := by
  set B : E → E → ℝ := fun x y => (⟪S x, y⟫ + ⟪S y, x⟫) / 2 with hB
  set c : ι → ℝ := fun i => ⟪b i, h⟫ with hc
  set a : ℕ → E → E → ℝ := fun n g k => ∫ x, localDiff m θ0 n g x * localDiff m θ0 n k x ∂P
  have ha : ∀ g k, Tendsto (fun n => a n g k) atTop (𝓝 (B g k)) := fun g k =>
    tendsto_integral_localDiff_mul m θ0 hδ0 h2 S hcov g k
  have hlim : Tendsto (fun n => a n h h - 2 * ∑ i, c i * a n h (b i) +
      ∑ i, ∑ j, c i * c j * a n (b i) (b j)) atTop
      (𝓝 (B h h - 2 * ∑ i, c i * B h (b i) + ∑ i, ∑ j, c i * c j * B (b i) (b j))) :=
    ((ha h h).sub ((tendsto_finsetSum _ fun i _ => (ha h (b i)).const_mul (c i)).const_mul 2)).add
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (ha (b i) (b j)).const_mul (c i * c j))
  have hB0 : B h h - 2 * ∑ i, c i * B h (b i) + ∑ i, ∑ j, c i * c j * B (b i) (b j) = 0 := by
    have h1 : ∑ i, c i * B h (b i) = B h h := by
      have : ∀ i, B h (b i) = (⟪S (b i), h⟫ + ⟪S h, b i⟫) / 2 := fun i => by
        simp only [hB]; ring
      simp_rw [this]
      exact sum_inner_mul_symmForm S b h h
    have h2' : ∑ i, ∑ j, c i * c j * B (b i) (b j) = B h h := by
      have : ∀ i, ∑ j, c i * c j * B (b i) (b j) = c i * B h (b i) := fun i => by
        have e := sum_inner_mul_symmForm S b h (b i)
        have : B h (b i) = (⟪S h, b i⟫ + ⟪S (b i), h⟫) / 2 := by simp only [hB]
        rw [this, ← e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hB, c]
        ring
      simp_rw [this]
      exact h1
    rw [h1, h2']
    ring
  rw [hB0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_memLp_localDiff m θ0 hδ0 h2 (max ‖h‖ 1)] with n hn
  have hh := hn h (le_max_left _ _)
  have hbi : ∀ i, MemLp (localDiff m θ0 n (b i)) 2 P := fun i =>
    hn (b i) (by rw [b.orthonormal.1 i]; exact le_max_right _ _)
  have hpt : ∀ x, localRem m θ0 b n h x ^ 2 = localDiff m θ0 n h x * localDiff m θ0 n h x -
      2 * ∑ i, c i * (localDiff m θ0 n h x * localDiff m θ0 n (b i) x) +
      ∑ i, ∑ j, c i * c j * (localDiff m θ0 n (b i) x * localDiff m θ0 n (b j) x) := by
    intro x
    simp only [localRem]
    set f := localDiff m θ0 n h x
    set u : ι → ℝ := fun i => localDiff m θ0 n (b i) x
    have hS : (∑ i, c i * u i) ^ 2 = ∑ i, ∑ j, c i * c j * (u i * u j) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hS2 : f * ∑ i, c i * u i = ∑ i, c i * (f * u i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    show (f - ∑ i, c i * u i) ^ 2 = _
    rw [sub_sq, hS, ← hS2]
    ring
  have hint : ∀ g k, MemLp (localDiff m θ0 n g) 2 P → MemLp (localDiff m θ0 n k) 2 P →
      Integrable (fun x => localDiff m θ0 n g x * localDiff m θ0 n k x) P :=
    fun g k hg hk => hg.integrable_mul hk
  simp_rw [hpt]
  rw [integral_add, integral_sub, integral_const_mul, integral_finsetSum, integral_finsetSum]
  · simp only [a]
    congr 1
    · congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (integral_const_mul (c i) _).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hint _ _ (hbi i) (hbi j)).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (integral_const_mul (c i * c j) _).symm
  · exact fun i _ => integrable_finsetSum _ fun j _ => (hint _ _ (hbi i) (hbi j)).const_mul _
  · exact fun i _ => (hint _ _ hh (hbi i)).const_mul _
  · exact hint _ _ hh hh
  · exact (integrable_finsetSum _ fun i _ => (hint _ _ hh (hbi i)).const_mul _).const_mul _
  · exact (hint _ _ hh hh).sub
      ((integrable_finsetSum _ fun i _ => (hint _ _ hh (hbi i)).const_mul _).const_mul _)
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint _ _ (hbi i) (hbi j)).const_mul _

end Marginal

/-! ### Uniform convergence on compacta and (3.2.21) -/

section Remainder

variable {ι : Type*} [Fintype ι]

omit [IsProbabilityMeasure P] in
theorem memLp_localRem (m : E → 𝒳 → ℝ) (θ0 : E) (b : OrthonormalBasis ι ℝ E) {n : ℕ} {h : E}
    (hh : MemLp (localDiff m θ0 n h) 2 P) (hbi : ∀ i, MemLp (localDiff m θ0 n (b i)) 2 P) :
    MemLp (localRem m θ0 b n h) 2 P := by
  have : localRem m θ0 b n h =
      localDiff m θ0 n h - ∑ i, fun x => ⟪b i, h⟫ * localDiff m θ0 n (b i) x := by
    funext x
    simp [localRem, Finset.sum_apply]
  rw [this]
  exact hh.sub (memLp_finsetSum' _ fun i _ => (hbi i).const_mul _)

/-- `𝔾ₙ(√n(m_{θ₀+h/√n} − m_θ₀) − h'ṁ_{n,θ₀}) = 𝔾ₙ(√n(m_{θ₀+h/√n} − m_θ₀)) − h'𝔾ₙṁ_{n,θ₀}`. -/
theorem empProc_localRem (m : E → 𝒳 → ℝ) (θ0 : E) (b : OrthonormalBasis ι ℝ E) {n : ℕ} {h : E}
    (hh : MemLp (localDiff m θ0 n h) 2 P) (hbi : ∀ i, MemLp (localDiff m θ0 n (b i)) 2 P)
    (y : Fin n → 𝒳) :
    empProc P (localRem m θ0 b n h) y =
      empProc P (localDiff m θ0 n h) y - ⟪h, localScore P m θ0 b y⟫ := by
  have hfun : localRem m θ0 b n h =
      localDiff m θ0 n h - ∑ i, fun x => ⟪b i, h⟫ * localDiff m θ0 n (b i) x := by
    funext x
    simp [localRem, Finset.sum_apply]
  have hi : ∀ i, Integrable (fun x => ⟪b i, h⟫ * localDiff m θ0 n (b i) x) P := fun i =>
    ((hbi i).integrable one_le_two).const_mul _
  rw [hfun, empProc_sub (hh.integrable one_le_two) (integrable_finsetSum' _ fun i _ => hi i),
    empProc_finset_sum P Finset.univ (fun i _ => hi i), localScore, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [empProc_const_mul, real_inner_smul_right, real_inner_comm]
  ring

/-- `𝔾ₙṁ_{n,θ₀} = O*_P(1)` under the covariance condition (`P(ṁ_{n,θ₀})ᵢ² → ⟪Σbᵢ, bᵢ⟫`),
by Chebyshev's inequality. -/
theorem boundedOuterProb_norm_localScore (m : E → 𝒳 → ℝ) (θ0 : E) (b : OrthonormalBasis ι ℝ E)
    {δ0 : ℝ} (hδ0 : 0 < δ0)
    (h2 : ∀ θ, ‖θ - θ0‖ < δ0 → MemLp (fun x => m θ x - m θ0 x) 2 P) (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫)) :
    BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun _n y => ‖localScore P m θ0 b y‖ := by
  refine boundedOuterProb_norm_of_inner b fun j => ?_
  have hl := hcov (b j) 0
  simp only [localDiff_zero, Pi.zero_apply, sub_zero] at hl
  refine boundedOuterProb_of_le_div_sq (B := ⟪S (b j), b j⟫ + 1) ?_
  filter_upwards [hl.eventually (Iic_mem_nhds (lt_add_one _)),
    eventually_memLp_localDiff m θ0 hδ0 h2 1] with n hn hm K hK
  have hbj := hm (b j) (by rw [b.orthonormal.1 j])
  have heq : ∀ y : Fin n → 𝒳, ⟪b j, localScore P m θ0 b y⟫ =
      empProc P (localDiff m θ0 n (b j)) y := fun y => by
    rw [localScore, b.orthonormal.inner_right_fintype]
  simp_rw [heq]
  refine (measure_lt_abs_empProc_le hbj n hK).trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hn (by positivity)

variable [FiniteDimensional ℝ E]

/-- **The remainder process tends to zero uniformly on compacta** (proof of Theorem 3.2.22,
p. 412): if `h ↦ 𝔾ₙ(√n(m_{θ₀+h/√n} − m_θ₀))` is asymptotically uniformly equicontinuous in
probability on `{‖h‖ ≤ K}` (the book: asymptotically tight, by Theorem 2.11.24 or 2.11.25) and
the covariance condition holds, then
`sup_{‖h‖ ≤ K} |𝔾ₙ(√n(m_{θ₀+h/√n} − m_θ₀)) − h'𝔾ₙṁ_{n,θ₀}| → 0` in outer probability.
The book combines asymptotic tightness with marginal convergence to zero; here a finite
`τ`-net of the ball, Chebyshev's inequality at the net points
(`tendsto_integral_localRem_sq`), the equicontinuity, and `𝔾ₙṁ_{n,θ₀} = O*_P(1)` for the
linear part are combined directly. -/
theorem tendsto_measure_exists_lt_abs_localRem (m : E → 𝒳 → ℝ) (θ0 : E)
    (b : OrthonormalBasis ι ℝ E) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (h2 : ∀ θ, ‖θ - θ0‖ < δ0 → MemLp (fun x => m θ x - m θ0 x) 2 P) (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (K : ℝ) (X : ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ n y (h : Metric.closedBall (0 : E) K), X n y h = empProc P (localDiff m θ0 n h) y)
    (haec : AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P) X atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {y | ∃ h : E, ‖h‖ ≤ K ∧
      ε < |empProc P (localDiff m θ0 n h) y - ⟪h, localScore P m θ0 b y⟫|}) atTop (𝓝 0) := by
  classical
  refine tendsto_of_forall_eventually_le fun e he => ?_
  have he3 : 0 < e / 3 := by positivity
  obtain ⟨KB, hKB⟩ := boundedOuterProb_norm_localScore m θ0 b hδ0 h2 S hcov (e / 3) he3
  set B : ℝ := max KB 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  obtain ⟨τ1, hτ1, hlim⟩ := haec (ε / 3) (e / 3) (by positivity) he3
  have hA := eventually_lt_of_limsup_lt hlim
  set τ : ℝ := min τ1 (ε / (3 * (B + 1))) with hτdef
  have hτ : 0 < τ := lt_min hτ1 (by positivity)
  obtain ⟨t, hts, htf, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_closedBall (0 : E) K).totallyBounded τ hτ
  set N : ℕ := htf.toFinset.card with hN
  set e' : ℝ := e / 3 / (N + 1) with he'
  have he'0 : 0 < e' := by positivity
  have hC : ∀ j ∈ t, ∀ᶠ n in atTop, Measure.pi (fun _ : Fin n => P)
      {y | ε / 3 < |empProc P (localRem m θ0 b n j) y|} ≤ ENNReal.ofReal e' := by
    intro j _
    have hl := tendsto_integral_localRem_sq m θ0 b hδ0 h2 S hcov j
    filter_upwards [hl.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < e' * (ε / 3) ^ 2)),
      eventually_memLp_localDiff m θ0 hδ0 h2 (max ‖j‖ 1)] with n hn hm
    have hmr := memLp_localRem m θ0 b (hm j (le_max_left _ _))
      fun i => hm (b i) (by rw [b.orthonormal.1 i]; exact le_max_right _ _)
    refine (measure_lt_abs_empProc_le hmr n (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    exact hn
  filter_upwards [hA, hKB, (eventually_all_finite htf).2 hC,
    eventually_memLp_localDiff m θ0 hδ0 h2 (max K 1)] with n hAn hBn hCn hMn
  set μn := Measure.pi (fun _ : Fin n => P)
  set A := {y : Fin n → 𝒳 | ∃ s t : Metric.closedBall (0 : E) K, dist s t < τ1 ∧
    ε / 3 < |X n y s - X n y t|}
  set Bs := {y : Fin n → 𝒳 | KB < |‖localScore P m θ0 b y‖|}
  set C := ⋃ j ∈ htf.toFinset, {y : Fin n → 𝒳 | ε / 3 < |empProc P (localRem m θ0 b n j) y|}
  have hbi : ∀ i, MemLp (localDiff m θ0 n (b i)) 2 P := fun i =>
    hMn (b i) (by rw [b.orthonormal.1 i]; exact le_max_right _ _)
  have hsub : {y | ∃ h : E, ‖h‖ ≤ K ∧
      ε < |empProc P (localDiff m θ0 n h) y - ⟪h, localScore P m θ0 b y⟫|} ⊆ A ∪ Bs ∪ C := by
    rintro y ⟨h, hhK, hlt⟩
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨hnA, hnB⟩, hnC⟩ := hnot
    have hhb : h ∈ Metric.closedBall (0 : E) K := mem_closedBall_zero_iff.2 hhK
    obtain ⟨j, hjt, hj⟩ := mem_iUnion₂.1 (hcover hhb)
    have hjb := hts hjt
    have hjK : ‖j‖ ≤ K := mem_closedBall_zero_iff.1 hjb
    have hdist : dist h j < τ := hj
    -- the three bounds
    have h1 : |X n y ⟨h, hhb⟩ - X n y ⟨j, hjb⟩| ≤ ε / 3 := by
      by_contra h1
      exact hnA ⟨⟨h, hhb⟩, ⟨j, hjb⟩, lt_of_lt_of_le hdist (min_le_left _ _), not_le.1 h1⟩
    have h2' : ‖localScore P m θ0 b y‖ ≤ B := by
      by_contra h2'
      exact hnB (show KB < |‖localScore P m θ0 b y‖| by
        rw [abs_norm]; exact lt_of_le_of_lt (le_max_left _ _) (not_le.1 h2'))
    have h3 : |empProc P (localRem m θ0 b n j) y| ≤ ε / 3 := by
      by_contra h3
      exact hnC (mem_iUnion₂.2 ⟨j, htf.mem_toFinset.2 hjt, not_le.1 h3⟩)
    rw [hX, hX] at h1
    rw [empProc_localRem m θ0 b (hMn j (hjK.trans (le_max_left _ _))) hbi] at h3
    have h4 : |⟪h - j, localScore P m θ0 b y⟫| < ε / 3 := by
      have hτB : τ * B < ε / 3 := by
        have : τ ≤ ε / (3 * (B + 1)) := min_le_right _ _
        calc τ * B ≤ ε / (3 * (B + 1)) * B := mul_le_mul_of_nonneg_right this hB0
          _ < ε / 3 := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
      calc |⟪h - j, localScore P m θ0 b y⟫| ≤ ‖h - j‖ * ‖localScore P m θ0 b y‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ τ * B := by
            rw [← dist_eq_norm]
            exact mul_le_mul hdist.le h2' (norm_nonneg _) hτ.le
        _ < ε / 3 := hτB
    have hsplit : empProc P (localDiff m θ0 n h) y - ⟪h, localScore P m θ0 b y⟫ =
        (empProc P (localDiff m θ0 n h) y - empProc P (localDiff m θ0 n j) y) +
          (empProc P (localDiff m θ0 n j) y - ⟪j, localScore P m θ0 b y⟫) -
            ⟪h - j, localScore P m θ0 b y⟫ := by
      rw [inner_sub_left]
      ring
    rw [hsplit] at hlt
    have := abs_add_three (empProc P (localDiff m θ0 n h) y - empProc P (localDiff m θ0 n j) y)
      (empProc P (localDiff m θ0 n j) y - ⟪j, localScore P m θ0 b y⟫)
      (-⟪h - j, localScore P m θ0 b y⟫)
    rw [abs_neg, ← sub_eq_add_neg] at this
    linarith
  calc μn _ ≤ μn (A ∪ Bs ∪ C) := measure_mono hsub
    _ ≤ μn A + μn Bs + μn C :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) := by
        refine add_le_add (add_le_add hAn.le hBn) ?_
        calc μn C ≤ ∑ j ∈ htf.toFinset, μn
                {y | ε / 3 < |empProc P (localRem m θ0 b n j) y|} :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ _j ∈ htf.toFinset, ENNReal.ofReal e' :=
                Finset.sum_le_sum fun j hj => hCn j (htf.mem_toFinset.1 hj)
            _ = ENNReal.ofReal (N * e') := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (e / 3) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [he', mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_add he3.le he3.le, ← ENNReal.ofReal_add (by positivity) he3.le]
        ring_nf

/-- **Theorem 3.2.22, (3.2.21)**, with asymptotic equicontinuity of the localized processes as a
hypothesis (pp. 411–412). Let `X₁, …, Xₙ` be i.i.d. `P`, `E` a
finite-dimensional inner product space with orthonormal basis `b`, `m_θ − m_θ₀ ∈ L₂(P)` near
`θ₀`, and suppose:
* (the second display of Theorem 3.2.22 along `δ = n^{-1/2}`, for a linear zero-mean Gaussian
  `G` with `E(G(g) − G(h))² = ⟪Σ(g − h), g − h⟫`)
  `P(√n(m_{θ₀+g/√n} − m_{θ₀+h/√n}))² → ⟪Σ(g − h), g − h⟫` for all `g, h`;
* (asymptotic tightness, which the book derives from the first display and (3.2.8) or (3.2.9)
  by Theorem 2.11.24 or 2.11.25) for every `K` the processes
  `h ↦ 𝔾ₙ(√n(m_{θ₀+h/√n} − m_θ₀))` on `{‖h‖ ≤ K}` are asymptotically uniformly equicontinuous
  in probability.
Then (3.2.21) holds with `(ṁ_{n,θ₀})ᵢ = √n(m_{θ₀+bᵢ/√n} − m_θ₀)` for every
`θ̃ₙ = θ₀ + O*_P(n^{-1/2})`:
`𝔾ₙ(√n(m_θ̃ₙ − m_θ₀)) = √n(θ̃ₙ − θ₀)'𝔾ₙṁ_{n,θ₀} + o*_P(1)`. -/
theorem tendstoZero_localRem (m : E → 𝒳 → ℝ) (θ0 : E) (b : OrthonormalBasis ι ℝ E) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (h2 : ∀ θ, ‖θ - θ0‖ < δ0 → MemLp (fun x => m θ x - m θ0 x) 2 P)
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (haec : ∀ K, AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P) (X K)
      atTop)
    (θt : ∀ n, (Fin n → 𝒳) → E)
    (hθt : BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => Real.sqrt n * ‖θt n y - θ0‖) :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P) fun n y =>
      empProc P (fun x => Real.sqrt n * (m (θt n y) x - m θ0 x)) y -
        ⟪Real.sqrt n • (θt n y - θ0), localScore P m θ0 b y⟫ := by
  intro ε hε
  refine tendsto_of_forall_eventually_le fun e he => ?_
  obtain ⟨K, hK⟩ := hθt (e / 2) (by positivity)
  set K' : ℝ := max K 0
  have hC := eventually_le_ofReal_of_tendsto (tendsto_measure_exists_lt_abs_localRem m θ0 b hδ0
    h2 S hcov K' (X K') (hX K') (haec K') hε) (e := e / 2) (by positivity)
  filter_upwards [hK, hC, eventually_ge_atTop 1] with n h1 h2' hn
  refine le_trans (measure_mono (t := {y | K < |Real.sqrt n * ‖θt n y - θ0‖|} ∪
    {y | ∃ h : E, ‖h‖ ≤ K' ∧
      ε < |empProc P (localDiff m θ0 n h) y - ⟪h, localScore P m θ0 b y⟫|}) ?_)
    ((measure_union_le _ _).trans ((add_le_add h1 h2').trans
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf; exact le_rfl)))
  intro y hy
  by_cases hbig : K < |Real.sqrt n * ‖θt n y - θ0‖|
  · exact Or.inl hbig
  refine Or.inr ⟨Real.sqrt n • (θt n y - θ0), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    rw [not_lt, abs_mul, abs_norm] at hbig
    exact hbig.trans (le_max_left _ _)
  · rw [localDiff_sqrt_smul m θ0 _ hn]
    exact hy

end Remainder

/-! ### Theorem 3.2.22 -/

section Theorem3222

variable {ι : Type*} [Fintype ι]

/-- `O*_P(1)` depends only on the values for large `n`. -/
theorem BoundedOuterProb.congr_eventually {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ} (h : BoundedOuterProb μ X)
    (hXY : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) : BoundedOuterProb μ Y := by
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K, ?_⟩
  filter_upwards [hK, hXY] with n hn hn'
  simp_rw [← hn']
  exact hn

omit [IsProbabilityMeasure P] in
/-- With `Mₙ(θ) = ℙₙ m_θ`, `M(θ) = P m_θ`, `rₙ = √n` and `Zₙ = 𝔾ₙṁ_{n,θ₀}`,
`√n · linRem = 𝔾ₙ(√n(m_θ − m_θ₀)) − √n(θ − θ₀)'Zₙ`, the remainder of (3.2.21). -/
theorem sqrt_mul_linRem_empirical_eq {m : E → 𝒳 → ℝ} (hint : ∀ θ, Integrable (m θ) P) {n : ℕ}
    (y : Fin n → 𝒳) (θ0 θ Z : E) :
    Real.sqrt n * linRem (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (fun θ => ∫ x, m θ x ∂P) θ0 Z
        (Real.sqrt n) θ =
      empProc P (fun x => Real.sqrt n * (m θ x - m θ0 x)) y -
        ⟪Real.sqrt n • (θ - θ0), Z⟫ := by
  rw [linRem, empProc_const_mul, empProc_eq_sqrt_mul (f := fun x => m θ x - m θ0 x),
    real_inner_smul_left, integral_sub (hint θ) (hint θ0), Finset.sum_sub_distrib]
  ring

variable [FiniteDimensional ℝ E]

/-- **Theorem 3.2.22, second assertion**, with asymptotic equicontinuity and the `√n`-rate as
hypotheses (p. 412), through Theorem 3.2.16 (last assertion,
`tendstoZero_linearization_of_rate`). Under the hypotheses of `tendstoZero_localRem`, with
`m_θ ∈ L₁(P)`, `Θ` a neighbourhood of `θ₀`, and the two-term expansion
`P m_{θ₀+h} = P m_θ₀ + ½ h'Vh + o(‖h‖²)` (`V` symmetric, `h'Vh ≤ −c‖h‖²`, right inverse `V⁻¹`):
every `θ̂ₙ ∈ Θ` with `√n(θ̂ₙ − θ₀) = O*_P(1)` and `ℙₙ m_θ̂ₙ ≥ sup_Θ ℙₙ m_θ − o_P(n⁻¹)` satisfies
`√n(θ̂ₙ − θ₀) = −V⁻¹𝔾ₙṁ_{n,θ₀} + o*_P(1)`.

The `√n`-rate is a hypothesis: the book (p. 412) obtains it from Theorem 3.2.5 (or 3.2.10);
in the library it follows from Corollary 3.2.6 (`boundedOuterProb_rate_mul_dist_iid`) given a
modulus bound `E*‖𝔾ₙ‖_{𝓜_δ} ≲ δ`, which the book derives from (3.2.8) by Theorem 2.14.1. Under
the bracketing condition (3.2.9) both the rate and the equicontinuity are derived in
`tendstoZero_sqrt_mul_sub_add_localScore_of_bracketing`. -/
theorem tendstoZero_sqrt_mul_sub_add_localScore (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0)
    (m : E → 𝒳 → ℝ) (hint : ∀ θ, Integrable (m θ) P) (b : OrthonormalBasis ι ℝ E) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (h2 : ∀ θ, ‖θ - θ0‖ < δ0 → MemLp (fun x => m θ x - m θ0 x) 2 P)
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (haec : ∀ K, AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P) (X K)
      atTop)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E) (hVinv : ∀ z, V (Vinv z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ∀ n, (Fin n → 𝒳) → E) (hθhΘ : ∀ n y, θh n y ∈ Θ)
    (hrate : BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => Real.sqrt n * ‖θh n y - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {y | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i) + η / n < (n : ℝ)⁻¹ * ∑ i, m θ (y i)}) atTop (𝓝 0)) :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P) fun n y =>
      ‖Real.sqrt n • (θh n y - θ0) + Vinv (localScore P m θ0 b y)‖ := by
  set r : ℕ → ℝ := fun n => Real.sqrt (max (n : ℝ) 1) with hrdef
  have hr : ∀ n, 0 < r n := fun n => Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hreq : ∀ n : ℕ, 1 ≤ n → r n = Real.sqrt n := fun n hn => by
    simp only [hrdef, max_eq_left (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  have hrev : ∀ θt : ∀ n, (Fin n → 𝒳) → E, ∀ᶠ n in atTop, ∀ y,
      r n * ‖θt n y - θ0‖ = Real.sqrt n * ‖θt n y - θ0‖ := fun θt => by
    filter_upwards [eventually_ge_atTop 1] with n hn y
    rw [hreq n hn]
  have h := tendstoZero_linearization_of_rate (μ := fun n => Measure.pi fun _ : Fin n => P)
    Θ θ0 hΘ (fun n y θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (fun θ => ∫ x, m θ x ∂P)
    V hV hc hVneg Vinv hVinv hTaylor r hr tendsto_sqrt_max_one
    (fun n y => localScore P m θ0 b y)
    (boundedOuterProb_norm_localScore m θ0 b hδ0 h2 S hcov) ?_ θh hθhΘ
    (hrate.congr_eventually (by
      filter_upwards [hrev θh] with n hn y
      exact (hn y).symm)) ?_
  · refine h.congr_eventually ?_
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    rw [hreq n hn]
  · intro θt _ hθt
    have hR := tendstoZero_localRem m θ0 b hδ0 h2 S hcov X hX haec θt
      (hθt.congr_eventually (hrev θt))
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hR η hη)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measure_mono fun y hy => ?_
    simp only [mem_ofPred_eq] at hy ⊢
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [hreq n hn] at hy
    rw [← sqrt_mul_linRem_empirical_eq hint y θ0 (θt n y), abs_mul, abs_of_pos hs]
    have hrate' : (Real.sqrt n)⁻¹ ≤ linRate θ0 (Real.sqrt n) (θt n y) := by
      simp only [linRate]
      have : 0 ≤ Real.sqrt n * ‖θt n y - θ0‖ ^ 2 := by positivity
      linarith [norm_nonneg (θt n y - θ0)]
    have h1 : η * (Real.sqrt n)⁻¹ < |linRem (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i))
        (fun θ => ∫ x, m θ x ∂P) θ0 (localScore P m θ0 b y) (Real.sqrt n) (θt n y)| :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrate' hη.le) hy
    rw [← div_eq_mul_inv, div_lt_iff₀ hs] at h1
    linarith
  · intro η hη
    refine (hnear η hη).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hreq n hn, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Theorem 3.2.22, (3.2.21), under the hypotheses of Theorem 2.11.24** (p. 412: "can be
shown to be asymptotically tight by application of Theorem 2.11.24"): the equicontinuity
hypothesis of `tendstoZero_localRem` holds when, for every `K`, the localized classes
`{√n(m_{θ₀+h/√n} − m_θ₀) : ‖h‖ ≤ K}` satisfy the hypotheses of Theorem 2.11.24
(`ChangingClassUniformEntropy`). The book derives those from the entropy condition (3.2.8)
relative to envelopes `M_δ` with `P*M_δ² ≤ δ²`, `P*M_δ²{M_δ > η} = o(δ²)` and the first display
of Theorem 3.2.22; that derivation is not formalized. The analogous derivation from the
bracketing condition (3.2.9) is `tendstoZero_localRem_of_bracketing`. -/
theorem tendstoZero_localRem_of_changingClassUniformEntropy (m : E → 𝒳 → ℝ) (θ0 : E)
    (b : OrthonormalBasis ι ℝ E) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (h2 : ∀ θ, ‖θ - θ0‖ < δ0 → MemLp (fun x => m θ x - m θ0 x) 2 P) (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (hcond : ∀ K : ℝ, ChangingClassUniformEntropy P
      (fun n (h : Metric.closedBall (0 : E) K) => localDiff m θ0 n h))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (θt : ∀ n, (Fin n → 𝒳) → E)
    (hθt : BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => Real.sqrt n * ‖θt n y - θ0‖) :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P) fun n y =>
      empProc P (fun x => Real.sqrt n * (m (θt n y) x - m θ0 x)) y -
        ⟪Real.sqrt n • (θt n y - θ0), localScore P m θ0 b y⟫ := by
  refine tendstoZero_localRem m θ0 b hδ0 h2 S hcov X hX (fun K => ?_) θt hθt
  obtain ⟨F, hFm, hfF, hFb, hLind, hJ⟩ := (hcond K).exists_envelope
  exact asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy P (hcond K).measurable
    hFm hfF hFb hLind (hcond K).L2 hJ (hcond K).separable (hcond K).measurable_signedSup
    fun n y h => by rw [hX]; rfl

end Theorem3222

end EmpiricalProcess.MEstimators
