/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LocalMinimax
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The local asymptotic minimax theorem for an incomplete index space

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.5 (p. 563) with Example 3.12.6
(p. 565), for an arbitrary real inner product space `H` of local directions. The set-up,
`minimaxRisk` and the step (a) and step (b) results are those of
`EmpiricalProcess.Statistics.LocalMinimax`, whose versions of the theorem assume `H` complete
(`lintegral_le_minimaxRisk`, `minimax_of_measurable`) or finite-dimensional
(`minimax_of_measurable_of_finiteDimensional`).

An incomplete `H` arises when the local parameter set is a dense, non-closed subspace of a
Hilbert space, for instance the bounded scores in `L²₀(P)`, the only directions along which the
perturbed experiments are defined. The theorems below quantify over `h ∈ H` only, and the
bound `E ℓ(G)` involves the Gaussian `G` with `b(G) ~ N(0, ‖b ∘ κ̇‖²)`, the norm being that
of `b ∘ κ̇` as a functional on `H` (equal to the norm of its continuous extension to the
closure).

## Main results

* `lintegral_le_minimaxRisk_general`: **Theorem 3.12.5** for an arbitrary inner product space
  `H`, a separable normed space `B`, measurable `rₙ(Tₙ − κₙ(0))` and every subconvex loss `ℓ`:
  `E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))`. With `B' = B*` this contains
  Example 3.12.6.
* `minimax_of_measurable_general`: the same in the shape of `MinimaxTheoremStatement`
  (`IsKappaGaussian` limit, `τ(B')`-subconvex `ℓ`), without the hypothesis that `μ` is a
  probability measure (it follows from the Gaussian marginals).
* `lintegral_cylinderLoss_le_minimaxRisk`: step (a) of the proof, including its final limit
  "along finite-dimensional subspaces of `H`" (p. 564), for losses
  `∑ᵢ wᵢ 1{βᵢy ∉ Kᵢ}` (`cylinderLoss`), with no separability or completeness of `B`.
* `exists_orthonormal_tendsto_sum_sq`: for continuous linear `A : H → F` into a
  finite-dimensional space there are finite orthonormal families `hₙ` in `H` with
  `∑ⱼ (b A hₙ,ⱼ)² → ‖b ∘ A‖²` for every `b ∈ F*`, i.e. the covariance of `A` restricted to the
  finite-dimensional subspaces `span hₙ` converges to the covariance of `A` on `H`.
* `weakConv_linComb_of_tendsto_sum_sq`: finite-dimensional Gaussian laws `∑ⱼ AⱼVₙ,ⱼ`,
  `A ~ N(0, I)`, whose covariances converge pointwise on `F*` converge weakly to the Gaussian
  with the limit covariance (Lévy's continuity theorem).

## Deviations from the book

* The book ends step (a) by "taking the limit along finite-dimensional subspaces of `H`"
  (p. 564). Here the limit runs along a sequence of finite-dimensional subspaces `span hₙ ⊆ H`
  built in the completion `Ĥ` of `H`: the Riesz representers in `Ĥ` of the functionals
  `b ∘ βᵢ ∘ κ̇` span a finite-dimensional subspace, whose orthonormal basis is approximated by
  elements of the dense subspace `H` (`exists_orthonormal_tendsto_sum_sq`). A sequence is used
  because Lévy's continuity theorem is applied along `ℕ`. The limit is taken in law: the
  finite-dimensional Gaussians `(βᵢ(∑ⱼ Aⱼκ̇(hₙ,ⱼ)))ᵢ` converge weakly to `(βᵢ(G))ᵢ`
  (`weakConv_linComb_of_tendsto_sum_sq`), and the portmanteau theorem for the lower
  semicontinuous loss `∑ᵢ wᵢ 1{yᵢ ∉ Kᵢ}` passes the bound of step (a) to the limit. Neither
  Anderson's lemma nor monotonicity in the subspace is needed for this step.
* The other deviations are those of `EmpiricalProcess.Statistics.LocalMinimax`, including:
  measurability of `rₙ(Tₙ − κₙ(0))` into a separable `B` replaces asymptotic
  `B'`-measurability, every subconvex loss is allowed, and completeness of `B` and tightness of
  `G` are not used.

## Not formalized

* The general case (Theorem 3.12.5 as stated) is
  `minimaxTheoremStatement` in `EmpiricalProcess.Statistics.LocalMinimaxAsymptotic`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

open Minimax

section Approximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The Riesz representers in the completion `Ĥ` of `H` of the functionals `b ∘ A`,
`b ∈ F*`, depend linearly on `b`. -/
theorem Minimax.exists_riesz_completion (A : H →L[ℝ] F) :
    ∃ R : StrongDual ℝ F →ₗ[ℝ] UniformSpace.Completion H,
      ∀ b (h : H), ⟪R b, (h : UniformSpace.Completion H)⟫_ℝ = b (A h) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set A' : UniformSpace.Completion H →L[ℝ] F := A.fromCompletion
  have hA' : ∀ h : H, A' h = A h := fun h => A.fromCompletion_apply_coe h
  refine ⟨{ toFun := fun b => (InnerProductSpace.toDual ℝ _).symm (b.comp A')
            map_add' := fun b c => by simp [ContinuousLinearMap.add_comp]
            map_smul' := fun c b => by simp [ContinuousLinearMap.smul_comp] },
    fun b h => ?_⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, hA']

/-- **Finite-dimensional subspaces exhaust the limit covariance.** For a continuous linear map
`A : H → F` from an inner product space (not necessarily complete) into a finite-dimensional
normed space, there are finite orthonormal families `hₙ = (hₙ,₁, …, hₙ,ₖₙ)` in `H` with
`∑ⱼ (b A hₙ,ⱼ)² → ‖b ∘ A‖²` for every `b ∈ F*`. Equivalently, the covariance
`b ↦ ‖(b ∘ A)|_{Fₙ}‖²` of `A` restricted to `Fₙ = span hₙ` (`OrthonormalBasis.norm_dual`)
converges, simultaneously for all `b`, to the covariance `b ↦ ‖b ∘ A‖²` of `A` on `H`. For a
single functional this is `tendsto_norm_comp_subtypeL` along the net of all finite-dimensional
subspaces; here one sequence serves every `b`.

Proof: the representers `y_b ∈ Ĥ` of `b ∘ A` (`exists_riesz_completion`) lie in a
finite-dimensional subspace `W`; approximate an orthonormal basis `e` of `W` within `1/(n+1)`
by `xₙ ⊆ H` and take an orthonormal basis `hₙ` of `span xₙ`. Then
`‖b ∘ A‖ ≥ ‖(b ∘ A)|_{span xₙ}‖ ≥ ⟨y_b, x⟩/‖x‖ → ‖y_b‖ ≥ ‖b ∘ A‖` for the approximants
`x = ∑ⱼ ⟨eⱼ, y_b⟩ xₙ,ⱼ` of `y_b`. -/
theorem exists_orthonormal_tendsto_sum_sq (A : H →L[ℝ] F) :
    ∃ (k : ℕ → ℕ) (hs : ∀ n, Fin (k n) → H), (∀ n, Orthonormal ℝ (hs n)) ∧
      ∀ b : StrongDual ℝ F, Tendsto (fun n => ∑ j, (b (A (hs n j))) ^ 2) atTop
        (𝓝 (‖b.comp A‖ ^ 2)) := by
  obtain ⟨R, hR⟩ := exists_riesz_completion A
  set W := LinearMap.range R
  have : FiniteDimensional ℝ W := LinearMap.finiteDimensional_range R
  set e := stdOrthonormalBasis ℝ W
  have happrox : ∀ (n : ℕ) (j : Fin (Module.finrank ℝ W)), ∃ x : H,
      dist (e j : UniformSpace.Completion H) (x : UniformSpace.Completion H) < 1 / (n + 1) :=
    fun n j => UniformSpace.Completion.denseRange_coe.exists_dist_lt _ (by positivity)
  choose x hx using happrox
  set S : ℕ → Submodule ℝ H := fun n => Submodule.span ℝ (range (x n))
  have : ∀ n, FiniteDimensional ℝ (S n) := fun n =>
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  refine ⟨fun n => Module.finrank ℝ (S n), fun n j => ((stdOrthonormalBasis ℝ (S n)) j : H),
    fun n => (stdOrthonormalBasis ℝ (S n)).orthonormal.comp_linearIsometry (S n).subtypeₗᵢ,
    fun b => ?_⟩
  have hsum : ∀ n, ∑ j, (b (A ((stdOrthonormalBasis ℝ (S n)) j : H))) ^ 2 =
      ‖(b.comp A).comp (S n).subtypeL‖ ^ 2 := fun n => by
    rw [(stdOrthonormalBasis ℝ (S n)).norm_dual]
    rfl
  simp_rw [hsum]
  refine Tendsto.pow ?_ 2
  -- notation: `Ĥ` is the completion, `y = R b` the representer of `b ∘ A`
  obtain ⟨y, hyR⟩ : ∃ y, y = R b := ⟨_, rfl⟩
  have hRy : ∀ h : H, ⟪y, (h : UniformSpace.Completion H)⟫_ℝ = b (A h) := fun h => by
    rw [hyR, hR]
  have hfy : ‖b.comp A‖ ≤ ‖y‖ := by
    refine (b.comp A).opNorm_le_bound (norm_nonneg _) fun h => ?_
    rw [ContinuousLinearMap.comp_apply, ← hRy h, Real.norm_eq_abs,
      ← UniformSpace.Completion.norm_coe h]
    exact abs_real_inner_le_norm _ _
  have hNle : ∀ n, ‖(b.comp A).comp (S n).subtypeL‖ ≤ ‖b.comp A‖ := fun n =>
    ((b.comp A).comp (S n).subtypeL).opNorm_le_bound (norm_nonneg _) fun v =>
      ((b.comp A).le_opNorm v).trans_eq (by rw [Submodule.norm_coe])
  by_cases hy : y = 0
  · have hf : ‖b.comp A‖ = 0 := le_antisymm (by simpa [hy] using hfy) (norm_nonneg _)
    have : ∀ n, ‖(b.comp A).comp (S n).subtypeL‖ = 0 := fun n =>
      le_antisymm ((hNle n).trans hf.le) (ContinuousLinearMap.opNorm_nonneg _)
    simp_rw [this, hf]
    exact tendsto_const_nhds
  -- the approximants of `y` in the subspaces `S n`
  have hyW : y ∈ W := hyR ▸ LinearMap.mem_range_self R b
  obtain ⟨c, hc⟩ : ∃ c : Fin (Module.finrank ℝ W) → ℝ,
      c = fun j => ⟪(e j : UniformSpace.Completion H), y⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨xs, hxs⟩ : ∃ xs : ℕ → H, xs = fun n => ∑ j, c j • x n j := ⟨_, rfl⟩
  have hxsS : ∀ n, xs n ∈ S n := fun n => by
    rw [hxs]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hyrepr : ∑ j, c j • (e j : UniformSpace.Completion H) = y := by
    have h2 := congrArg Subtype.val (e.sum_repr' ⟨y, hyW⟩)
    simpa [hc, Submodule.coe_inner] using h2
  have hxj : ∀ j, Tendsto (fun n => (x n j : UniformSpace.Completion H)) atTop
      (𝓝 (e j : UniformSpace.Completion H)) := by
    intro j
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hx n j).le
  have hconv : Tendsto (fun n => (xs n : UniformSpace.Completion H)) atTop (𝓝 y) := by
    have : ∀ n, (xs n : UniformSpace.Completion H) =
        ∑ j, c j • (x n j : UniformSpace.Completion H) := fun n => by
      rw [hxs, ← UniformSpace.Completion.coe_toComplL (S := ℝ), map_sum]
      simp
    simp_rw [this]
    rw [← hyrepr]
    exact tendsto_finsetSum _ fun j _ => (hxj j).const_smul (c j)
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hlim : Tendsto (fun n => ⟪y, (xs n : UniformSpace.Completion H)⟫_ℝ /
      ‖(xs n : UniformSpace.Completion H)‖) atTop (𝓝 ‖y‖) := by
    have := ((tendsto_const_nhds (x := y)).inner hconv).div hconv.norm hny
    rwa [real_inner_self_eq_norm_sq, sq, mul_div_assoc, div_self hny, mul_one] at this
  have hpos : ∀ᶠ n in atTop, 0 < ‖(xs n : UniformSpace.Completion H)‖ :=
    hconv.norm.eventually (lt_mem_nhds (norm_pos_iff.2 hy))
  have hlow : ∀ᶠ n in atTop, ⟪y, (xs n : UniformSpace.Completion H)⟫_ℝ /
      ‖(xs n : UniformSpace.Completion H)‖ ≤ ‖(b.comp A).comp (S n).subtypeL‖ := by
    filter_upwards [hpos] with n hn
    rw [div_le_iff₀ hn, hRy, UniformSpace.Completion.norm_coe]
    have h1 := ((b.comp A).comp (S n).subtypeL).le_opNorm ⟨xs n, hxsS n⟩
    exact (Real.le_norm_self _).trans h1
  have hNy : Tendsto (fun n => ‖(b.comp A).comp (S n).subtypeL‖) atTop (𝓝 ‖y‖) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow
      (Eventually.of_forall fun n => (hNle n).trans hfy)
  have hfeq : ‖b.comp A‖ = ‖y‖ := le_antisymm hfy (le_of_tendsto' hNy hNle)
  rwa [hfeq]

end Approximation

section WeakLimit

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The characteristic function of a law on `F`, read in Euclidean coordinates, is that of a
real law. -/
theorem Minimax.charFun_map_toEuclidean {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {Z : Ω → F} (hZ : Measurable Z) (t : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) :
    charFun (ν.map fun ω => toEuclidean (Z ω)) t =
      charFun (ν.map fun ω => ((InnerProductSpace.toDualMap ℝ _ t).comp
        (toEuclidean : F ≃L[ℝ] _).toContinuousLinearMap) (Z ω)) 1 := by
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_eq_charFun_map_one,
    Measure.map_map (by fun_prop) (by fun_prop : Measurable fun ω => toEuclidean (Z ω))]
  rfl

/-- **Convergence of finite-dimensional Gaussian laws.** Let `Y` be a random element of a
finite-dimensional normed space `F` with `b(Y) ~ N(0, v(b))` for every `b ∈ F*`, and let
`Vₙ = (Vₙ,₁, …, Vₙ,ₖₙ)` be vectors in `F` with `∑ⱼ (b Vₙ,ⱼ)² → v(b)` for every `b`. Then
`∑ⱼ Aⱼ Vₙ,ⱼ ⇝ Y` for `A ~ Nₖₙ(0, I)`. The proof is Lévy's continuity theorem in Euclidean
coordinates. -/
theorem weakConv_linComb_of_tendsto_sum_sq {k : ℕ → ℕ} (V : ∀ n, Fin (k n) → F)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {Y : Ω' → F} (hY : Measurable Y)
    (v : StrongDual ℝ F → ℝ≥0)
    (hYlaw : ∀ b : StrongDual ℝ F, μ.map (fun ω => b (Y ω)) = gaussianReal 0 (v b))
    (hV : ∀ b : StrongDual ℝ F, Tendsto (fun n => ∑ j, (b (V n j)) ^ 2) atTop (𝓝 (v b))) :
    WeakConv (fun n => stdNormalPi (k n)) (fun n => linComb (V n)) atTop (μ.map Y) := by
  have hμ := isProbabilityMeasure_of_map_eq_gaussianReal hY hYlaw
  set φ : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) := toEuclidean with hφdef
  have hZm : ∀ n, Measurable fun u => φ (linComb (V n) u) := fun n =>
    φ.continuous.measurable.comp (measurable_linComb _)
  have hYm : Measurable fun ω => φ (Y ω) := φ.continuous.measurable.comp hY
  have hφ : WeakConv (fun n => stdNormalPi (k n)) (fun n u => φ (linComb (V n) u)) atTop
      (μ.map fun ω => φ (Y ω)) := by
    rw [weakConv_iff_tendstoInDistribution hZm hYm]
    refine TendstoInDistribution.of_tendsto_charFun (fun n => (hZm n).aemeasurable)
      hYm.aemeasurable fun t => ?_
    rw [hφdef, charFun_map_toEuclidean _ hY]
    simp_rw [charFun_map_toEuclidean _ (measurable_linComb _)]
    set b := (InnerProductSpace.toDualMap ℝ _ t).comp
      (toEuclidean : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F))).toContinuousLinearMap
    have hlin : ∀ n, (fun u => b (linComb (V n) u)) = fun u => ∑ j, b (V n j) * u j := by
      intro n
      funext u
      simp [linComb, map_sum, map_smul, mul_comm]
    simp_rw [hlin, map_stdNormalPi_sum_mul, hYlaw b, charFun_gaussianReal]
    have hc : Continuous fun s : ℝ => Complex.exp (((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
        (s : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2) := by
      exact (continuous_const.sub ((Complex.continuous_ofReal.mul continuous_const).div_const 2)).cexp
    have hs : Tendsto (fun n => (((∑ j, b (V n j) ^ 2).toNNReal : ℝ≥0) : ℝ)) atTop
        (𝓝 (v b : ℝ)) := by
      simp_rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact hV b
    exact (hc.tendsto _).comp hs
  have := hφ.map φ.symm.continuous
  rw [Measure.map_map φ.symm.continuous.measurable hYm] at this
  convert this using 2 with n
  · funext u
    simp
  · funext ω
    simp

end WeakLimit

section Cylinder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

omit [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- A coordinate of `∑ⱼ uⱼ Vⱼ` in a product space. -/
theorem Minimax.linComb_pi_apply {ι : Type*} [Fintype ι] (β : ι → B →L[ℝ] E) {k : ℕ}
    (W : Fin k → B) (u : Fin k → ℝ) (i : ι) :
    linComb (fun j => ContinuousLinearMap.pi β (W j)) u i = linComb (fun j => β i (W j)) u := by
  simp [linComb, Finset.sum_apply]

/-- **Theorem 3.12.5, step (a), with the limit along finite-dimensional subspaces** (p. 564,
last sentence of step (a)), for an arbitrary inner product space `H`. For a loss of the form
`ℓ(y) = ∑ᵢ wᵢ 1{βᵢy ∉ Kᵢ}` (`cylinderLoss`) with `βᵢ : B → E` continuous linear into a
finite-dimensional space and `Kᵢ` compact, convex and symmetric,
`E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))` for every measurable `G` with
`b(G) ~ N(0, ‖b ∘ κ̇‖²)`, `b ∈ B*`.

The finite orthonormal families of `exists_orthonormal_tendsto_sum_sq` (for
`A = (β₁, …, β_r) ∘ κ̇`) make the finite-dimensional Gaussians
`(βᵢ(∑ⱼ Aⱼκ̇(hₙ,ⱼ)))ᵢ` converge weakly to `(βᵢ(G))ᵢ`
(`weakConv_linComb_of_tendsto_sum_sq`); the portmanteau theorem for the lower semicontinuous
loss (`WeakConv.lintegral_le_liminf_of_lsc`) then passes the bound of
`lintegral_le_minimaxRisk_cylinder` for each family to the limit. Neither completeness nor
separability of `B` is used. -/
theorem lintegral_cylinderLoss_le_minimaxRisk {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B}
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B} (hGm : Measurable G)
    (hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (β : ι → B →L[ℝ] E) {K : ι → Set E}
    (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i))
    (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i) :
    ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ ≤ minimaxRisk P κ r T (cylinderLoss w β K) := by
  have hμ := isProbabilityMeasure_of_map_eq_gaussianReal hGm hGlaw
  set βp : B →L[ℝ] (ι → E) := ContinuousLinearMap.pi β with hβp
  obtain ⟨k, hs, hon, hconv⟩ := exists_orthonormal_tendsto_sum_sq (βp.comp κdot)
  set f : (ι → E) → ℝ≥0∞ := fun x => ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1 (x i) with hf
  have hlsc : LowerSemicontinuous f := by
    refine lowerSemicontinuous_sum fun i _ => ?_
    have hopen : IsOpen {x : ι → E | x i ∈ (K i)ᶜ} :=
      (hKc i).isClosed.isOpen_compl.preimage (continuous_apply i)
    have : (fun x : ι → E => (w i : ℝ≥0∞) * (K i)ᶜ.indicator (1 : E → ℝ≥0∞) (x i)) =
        fun x => (w i : ℝ≥0∞) * {x : ι → E | x i ∈ (K i)ᶜ}.indicator 1 x := by
      funext x
      by_cases hx : x i ∈ K i <;> simp [hx]
    rw [this]
    exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
      (hopen.lowerSemicontinuous_indicator (by simp)) fun _ _ hab => mul_le_mul_right hab _
  have hY : Measurable fun ω => βp (G ω) := βp.continuous.measurable.comp hGm
  have hW := weakConv_linComb_of_tendsto_sum_sq (fun n j => (βp.comp κdot) (hs n j)) hY
    (fun b => ‖b.comp (βp.comp κdot)‖₊ ^ 2) (fun b => hGlaw (b.comp βp))
    (fun b => by simpa using hconv b)
  have h1 := hW.lintegral_le_liminf_of_lsc hlsc
  rw [lintegral_map hlsc.measurable hY] at h1
  refine h1.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
  have h2 := lintegral_le_minimaxRisk_cylinder hAN hRP hZ w β hKc hKv hKs (hon n)
  refine le_trans (le_of_eq ?_) h2
  refine lintegral_congr fun u => ?_
  simp only [hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← linComb_pi_apply β (fun j => κdot (hs n j)) u i]
  rfl

end Cylinder

section Theorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.5 (local asymptotic minimax theorem) for an arbitrary inner product space
`H`** (p. 563), with Example 3.12.6 (p. 565). Let the experiments `(𝒳ₙ, Pₙ,ₕ : h ∈ H)` be
asymptotically normal, the parameters `κₙ(h)` regular with derivative `κ̇ : H → B` continuous
linear into a separable normed space, and `G` a measurable map with `b(G) ~ N(0, ‖b ∘ κ̇‖²)`
for every `b ∈ B*`. Then for every subconvex `ℓ` and every estimator sequence with
`rₙ(Tₙ − κₙ(0))` measurable, `sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h))) ≥ E ℓ(G)`,
the first supremum over finite `I ⊆ H` (`minimaxRisk`). No regularity of `Tₙ` is assumed.

This is `lintegral_le_minimaxRisk` without completeness of `H`; the other hypotheses are the
same; the deviations from the book are those listed in the module docstring. The proof is step (b)
(`lintegral_le_minimaxRisk_of_cylinder`) with step (a) from
`lintegral_cylinderLoss_le_minimaxRisk`. -/
theorem lintegral_le_minimaxRisk_general [SecondCountableTopology B]
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B}
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B} (hGm : Measurable G)
    (hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤
      minimaxRisk P κ r T (fun y => ENNReal.ofReal (ℓ y)) :=
  lintegral_le_minimaxRisk_of_cylinder hGm (fun _ _ w _ β _ hKc hKv hKs =>
    lintegral_cylinderLoss_le_minimaxRisk hAN hRP hZ hGm hGlaw w β hKc hKv hKs) hℓ

/-- **Theorem 3.12.5** in the form of `MinimaxTheoremStatement` (p. 563) for an arbitrary inner
product space `H`, a separable `B` and measurable `rₙ(Tₙ − κₙ(0))`: for every
`τ(B')`-subconvex `ℓ`, `E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))`. This is
`minimax_of_measurable` without completeness of `H` and without the redundant hypothesis that
`μ` is a probability measure (it follows from `hG`). -/
theorem minimax_of_measurable_general [SecondCountableTopology B]
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {B' : Submodule ℝ (B →L[ℝ] ℝ)} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {G : Ω' → B} {ℓ : B → ℝ} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hG : IsKappaGaussian κdot G μ)
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I,
      ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n h))) ∂P n h) atTop := by
  have := hP
  exact lintegral_le_minimaxRisk_general hAN hRP hZ hG.1 hG.2.2 hℓ.subconvex

end Theorem

end EmpiricalProcess
