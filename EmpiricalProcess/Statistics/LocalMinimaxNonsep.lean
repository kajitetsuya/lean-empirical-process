/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LocalMinimaxIncomplete
import EmpiricalProcess.Statistics.ConvolutionLimitPoints

/-!
# The local asymptotic minimax theorem for nonseparable `B`

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.5 (p. 563), its proof (pp. 563–565) and
Example 3.12.6 (p. 565), for a nonseparable normed space `B`. The set-up and `minimaxRisk` are
those of `EmpiricalProcess.Statistics.LocalMinimax`; the versions there and in
`EmpiricalProcess.Statistics.LocalMinimaxIncomplete` assume `B` separable and
`rₙ(Tₙ − κₙ(0))` Borel measurable.

## Main results

* `lintegral_le_minimaxRisk_of_isTight`, `minimax_of_isTight`: **Theorem 3.12.5** for any
  inner product space `H`, any normed space `B`, any subspace `B' ⊆ B*`, a tight Gaussian `G`,
  estimators with every `b(rₙ(Tₙ − κₙ(0)))`, `b ∈ B'`, measurable, and every
  `τ(B')`-subconvex loss.
* `minimax_of_isTight_of_measurable`: **Example 3.12.6** for nonseparable `B`: Borel
  measurable `rₙ(Tₙ − κₙ(0))`, every subconvex loss.
* `lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp`: step (a) for statistics whose
  finite-dimensional projections are measurable.
* `lintegral_le_minimaxRisk_of_cylinder_of_isSeparable`: step (b) on a separable set carrying
  the law of `G`.
* `exists_mem_abs_le_lt_of_notMem`, `exists_seq_abs_le_iff_of_isSeparable`: Hahn–Banach for
  `τ(B')`-closed convex symmetric sets, with separating functionals in `B'`, and its countable
  form on a separable set.
* Non-vacuity examples: the Gaussian shift on `ℝ`, and its image in the nonseparable space
  `ℕ →ᵇ ℝ` of bounded sequences along the constant sequence `e = 1`.

## Deviations from the book

* Measurability: each `b(rₙ(Tₙ − κₙ(0)))`, `b ∈ B'`, is measurable for every `n`, not only
  asymptotically. This is stronger than the book's asymptotic `B'`-measurability (it implies
  it: `asymptoticallyMeasurableFor_of_measurable_comp`), so in this respect the theorem is
  weaker than the book's; it is much weaker than Borel measurability into a nonseparable `B`.
* `B'` need not separate the points of `B`. (When it does not, a `τ(B')`-subconvex `ℓ` is
  constant on the cosets of `⋂_{b ∈ B'} ker b`; for `B' = 0`, `ℓ` is constant.) Neither `B`
  nor `H` need be complete.
* Step (b) intersects over a countable family on a separable set of full `G`-measure, obtained
  from the tightness of `G`, as the book does on "the support of `G`".

## Asymptotically `B'`-measurable estimators

* Estimators that are only asymptotically `B'`-measurable (`AsymptoticallyMeasurableFor`), and
  `MinimaxTheoremStatement` in full, are in `EmpiricalProcess.Statistics.LocalMinimaxAsymptotic`
  (`minimax_of_asymptoticallyMeasurableFor`, `minimaxTheoremStatement`). There step (a) replaces
  the non-measurable finite-dimensional statistics by measurable approximations and applies
  `lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp`; step (b) is the one here.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

open Minimax

section StepA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.5, step (a), for weakly measurable statistics in any normed space `B`**
(pp. 563–564). For a loss `ℓ(y) = ∑ᵢ wᵢ 1{βᵢy ∉ Kᵢ}` (`cylinderLoss`) with `βᵢ : B → E`
continuous linear into a finite-dimensional space and `Kᵢ` compact, convex and symmetric,
`E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))` for every `G` with
`b(G) ~ N(0, ‖b ∘ κ̇‖²)`, `b ∈ B*`, and an arbitrary inner product space `H`.

Only the finite-dimensional statistics `βᵢ(rₙ(Tₙ − κₙ(0)))` and `βᵢ(G)` are assumed
measurable: neither `rₙ(Tₙ − κₙ(0))` nor `G` need be Borel measurable into `B`, and `B` need
not be separable or complete. The proof transports the problem to the finite-dimensional space
`Eᶥ` through `y ↦ (βᵢy)ᵢ` and applies `lintegral_cylinderLoss_le_minimaxRisk` there. The book's
step (a) assumes asymptotic `B'`-measurability of `Tₙ` instead. -/
theorem lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B}
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (β : ι → B →L[ℝ] E) {K : ι → Set E}
    (hZ : ∀ n i, Measurable fun x => β i (r n (T n x - κ n 0)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B}
    (hGm : ∀ i, Measurable fun ω => β i (G ω))
    (hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i))
    (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i) :
    ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ ≤ minimaxRisk P κ r T (cylinderLoss w β K) := by
  set βp : B →L[ℝ] (ι → E) := ContinuousLinearMap.pi β with hβp
  have hloss : ∀ y : B, cylinderLoss w (fun i => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => E) i) K (βp y) = cylinderLoss w β K y := fun y => by
    simp [cylinderLoss, hβp]
  have hβm : Measurable fun ω => βp (G ω) := measurable_pi_iff.2 hGm
  have key := lintegral_cylinderLoss_le_minimaxRisk (B := ι → E) (E := E) hAN
    (κ := fun n h => βp (r n (κ n h))) (κdot := βp.comp κdot) (r := fun _ => LinearMap.id)
    (fun h => by
      refine ((βp.continuous.tendsto _).comp (hRP h)).congr fun n => ?_
      simp [map_sub])
    (T := fun n x => βp (r n (T n x)))
    (fun n => by
      have hm : Measurable fun x => βp (r n (T n x - κ n 0)) :=
        measurable_pi_iff.2 fun i => hZ n i
      convert hm using 2 with x
      simp [map_sub])
    (G := fun ω => βp (G ω)) hβm
    (fun b => by
      have := hGlaw (b.comp βp)
      simpa [ContinuousLinearMap.comp_assoc] using this)
    w (fun i => ContinuousLinearMap.proj i) hKc hKv hKs
  simp only [hloss] at key
  refine key.trans (le_of_eq ?_)
  unfold minimaxRisk
  congr 1
  funext I
  congr 1
  funext n
  congr 1
  funext h
  congr 1
  funext _
  congr 1
  funext x
  rw [LinearMap.id_apply, ← map_sub, ← map_sub, hloss]

end StepA

section Separation

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- `τ(B')` (p. 563) is the topology induced by `y ↦ (b'y)_{b' ∈ B'}` into the product
`ℝ^{B'}`. -/
theorem weakTopology_eq_induced (B' : Submodule ℝ (B →L[ℝ] ℝ)) :
    weakTopology B' =
      TopologicalSpace.induced (fun y (b : B') => (b : B →L[ℝ] ℝ) y) inferInstance := by
  rw [weakTopology, iInf_subtype']
  show _ = TopologicalSpace.induced _ (⨅ i, TopologicalSpace.induced _ _)
  rw [induced_iInf]
  simp only [induced_compose]
  rfl

/-- **Separation in `τ(B')`** (proof of Theorem 3.12.5, step (b), p. 565): a `τ(B')`-closed,
convex, symmetric set `C` and a point `x ∉ C` are separated by some `b ∈ B'`:
`|b y| ≤ u` on `C` and `b x > u`. A basic `τ(B')`-neighbourhood of `x` missing `C` involves
finitely many `b'₁, …, b'ₖ ∈ B'`; Hahn–Banach in `ℝᵏ` separates `(b'ⱼx)ⱼ` from the closure of
the image of `C`, and the separating functional is a linear combination of the `b'ⱼ`, hence in
`B'`. No completeness of `B` is used, and `B'` need not separate points. -/
theorem exists_mem_abs_le_lt_of_notMem (B' : Submodule ℝ (B →L[ℝ] ℝ)) {C : Set B}
    (hCc : IsClosed[weakTopology B'] C) (hCv : Convex ℝ C) (hCs : ∀ y ∈ C, -y ∈ C) {x : B}
    (hx : x ∉ C) : ∃ b ∈ B', ∃ u : ℝ, (∀ y ∈ C, |b y| ≤ u) ∧ u < b x := by
  classical
  rw [weakTopology_eq_induced] at hCc
  obtain ⟨t, ht, hpre⟩ := isClosed_induced_iff.1 hCc
  set Φ : B → (B' → ℝ) := fun y b => (b : B →L[ℝ] ℝ) y with hΦ
  have hΦx : Φ x ∈ tᶜ := fun h => hx (hpre ▸ h)
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 ht.isOpen_compl (Φ x) hΦx
  set φ : B →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun a : I => ((a : B') : B →L[ℝ] ℝ)
    with hφ
  set U : Set (I → ℝ) := {v | ∀ a : I, v a ∈ u a} with hU
  have hUo : IsOpen U := by
    have : U = ⋂ a : I, (fun v : I → ℝ => v a) ⁻¹' u a := by ext; simp [hU]
    rw [this]
    exact isOpen_iInter_of_finite fun a => (hu a a.2).1.preimage (continuous_apply a)
  have hφx : φ x ∈ U := fun a => (hu a a.2).2
  have hdisj : ∀ y ∈ C, φ y ∉ U := by
    intro y hy hyU
    have h1 : Φ y ∈ (I : Set B').pi u := fun a ha => hyU ⟨a, ha⟩
    have h2 : Φ y ∈ t := by
      rw [← hpre] at hy
      exact hy
    exact hIu h1 h2
  have hxD : φ x ∉ closure (φ '' C) := by
    intro h
    obtain ⟨_, hyU, y, hy, rfl⟩ := mem_closure_iff.1 h U hUo hφx
    exact hdisj y hy hyU
  obtain ⟨f, v, hfD, hfx⟩ := geometric_hahn_banach_closed_point
    ((hCv.linear_image φ.toLinearMap).closure) isClosed_closure hxD
  have hle : ∀ y ∈ C, f (φ y) < v := fun y hy =>
    hfD _ (subset_closure ⟨y, hy, rfl⟩)
  refine ⟨f.comp φ, ?_, v, fun y hy => abs_le.2 ⟨?_, (hle y hy).le⟩, hfx⟩
  · have heq : f.comp φ = ∑ a : I, f (Pi.single a 1) • ((a : B') : B →L[ℝ] ℝ) := by
      ext y
      have hy : φ y = ∑ a : I, ((a : B') : B →L[ℝ] ℝ) y • Pi.single a 1 := by
        ext j
        simp [hφ, Finset.sum_apply, Pi.single_apply]
      simp only [ContinuousLinearMap.comp_apply, hy, map_sum, map_smul, smul_eq_mul,
        FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [heq]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ a.1.2
  · have := hle (-y) (hCs y hy)
    rw [map_neg, map_neg] at this
    simp only [ContinuousLinearMap.comp_apply]
    linarith

/-- **Hahn–Banach and Lindelöf on a separable set** (proof of Theorem 3.12.5, step (b),
p. 565): for a `τ(B')`-closed, convex, symmetric `C` and a separable set `S` there are
`bₙ ∈ B'` and reals `cₙ` with `C ⊆ ⋂ₙ {|bₙy| ≤ cₙ}` and `C ∩ S = ⋂ₙ {|bₙy| ≤ cₙ} ∩ S`. This
is the book's passage to a countable subfamily "on the support of `G`", here on any separable
`S`; `exists_seq_abs_le_iff` is the case `S = B` separable and `B' = B*` (norm-closed `C`). -/
theorem exists_seq_abs_le_iff_of_isSeparable (B' : Submodule ℝ (B →L[ℝ] ℝ)) {C : Set B}
    (hCc : IsClosed[weakTopology B'] C) (hCv : Convex ℝ C) (hCs : ∀ y ∈ C, -y ∈ C)
    {S : Set B} (hS : TopologicalSpace.IsSeparable S) :
    ∃ (b : ℕ → StrongDual ℝ B) (c : ℕ → ℝ), (∀ n, b n ∈ B') ∧
      (∀ y ∈ C, ∀ n, |b n y| ≤ c n) ∧ ∀ y ∈ S, y ∉ C → ∃ n, c n < |b n y| := by
  classical
  have hsep : ∀ x : {x : B // x ∈ S ∧ x ∉ C}, ∃ f ∈ B', ∃ u : ℝ,
      (∀ y ∈ C, |f y| ≤ u) ∧ u < f x := fun x =>
    exists_mem_abs_le_lt_of_notMem B' hCc hCv hCs x.2.2
  choose f hfB u hfu hfx using hsep
  have := hS.separableSpace
  set O : {x : B // x ∈ S ∧ x ∉ C} → Set S := fun x => {y : S | u x < |f x y|} with hO
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O fun x =>
    isOpen_lt continuous_const (continuous_abs.comp ((f x).continuous.comp continuous_subtype_val))
  have hcover : ∀ y ∈ S, y ∉ C → ∃ x ∈ T, u x < |f x y| := by
    intro y hyS hyC
    have : (⟨y, hyS⟩ : S) ∈ ⋃ x, O x :=
      mem_iUnion.2 ⟨⟨y, hyS, hyC⟩, lt_of_lt_of_le (hfx _) (le_abs_self _)⟩
    rw [← hTU] at this
    simpa [hO] using this
  rcases T.eq_empty_or_nonempty with hT | hT
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => Submodule.zero_mem _, fun y _ n => by simp,
      fun y hyS hyC => ?_⟩
    obtain ⟨x, hx, -⟩ := hcover y hyS hyC
    simp [hT] at hx
  · obtain ⟨φ, hφ⟩ := hTc.exists_eq_range hT
    refine ⟨fun n => f (φ n), fun n => u (φ n), fun n => hfB _, fun y hy n => hfu _ y hy,
      fun y hyS hyC => ?_⟩
    obtain ⟨x, hx, hxy⟩ := hcover y hyS hyC
    rw [hφ] at hx
    obtain ⟨n, rfl⟩ := hx
    exact ⟨n, hxy⟩

end Separation

section StepB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

omit [MeasurableSpace B] [BorelSpace B] in
/-- The `l`-th coordinate of `boxMap b m` is `b l`. -/
theorem Minimax.proj_comp_boxMap (b : ℕ → StrongDual ℝ B) (m : ℕ) (l : Fin m) :
    (ContinuousLinearMap.proj l).comp (boxMap b m) = b l := by
  ext y
  simp [boxMap]

omit [NormedSpace ℝ B] in
/-- A measurable map with a tight law takes values almost surely in a separable (indeed
`σ`-compact) set. -/
theorem exists_isSeparable_ae_mem_of_isTight {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {G : Ω' → B} (hGm : Measurable G) (hGt : IsTightMeasureSet {μ.map G}) :
    ∃ S : Set B, TopologicalSpace.IsSeparable S ∧ ∀ᵐ ω ∂μ, G ω ∈ S := by
  have hc : ∀ m : ℕ, ∃ K : Set B, IsCompact K ∧
      μ.map G Kᶜ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m => by
    obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hGt
      (ENNReal.ofReal (1 / ((m : ℝ) + 1))) (by simp; positivity)
    exact ⟨K, hK, hle _ rfl⟩
  choose K hK hKle using hc
  refine ⟨⋃ m, K m, TopologicalSpace.IsSeparable.iUnion fun m => (hK m).isSeparable, ?_⟩
  have hSm : MeasurableSet (⋃ m, K m) := MeasurableSet.iUnion fun m => (hK m).isClosed.measurableSet
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : μ.map G (⋃ m, K m)ᶜ = 0 := le_antisymm (ge_of_tendsto' hlim fun m =>
    (measure_mono (compl_subset_compl.2 (subset_iUnion K m))).trans (hKle m)) bot_le
  rw [Measure.map_apply hGm hSm.compl] at h0
  refine ae_iff.2 (le_antisymm (le_of_eq_of_le ?_ h0.le) bot_le)
  congr 1

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- **Theorem 3.12.5, step (b), for nonseparable `B`** (pp. 564–565): the minimax bound for
every `τ(B')`-subconvex loss from the bound for the losses of step (a) whose coordinate
functionals lie in `B'` (hypothesis `hcyl`), when `G` is measurable and takes values almost
surely in a separable set `S`. As in the book, `ℓ` is approximated from below by the dyadic
`ℓ_r`, and each event `{ℓ > c}` by `sup_M 1{(b₁y, …, b_My) ∉ box}` with `bₙ ∈ B'`; the countable
family comes from `exists_seq_abs_le_iff_of_isSeparable` and is exact on `S`, hence almost
surely at `G`. `ℓ_r → ℓ` with Fatou's lemma replaces the monotonicity `ℓ_r ↑ ℓ`. Compared with
`lintegral_le_minimaxRisk_of_cylinder`, `B` need not be separable and `ℓ` need only be
`τ(B')`-subconvex. -/
theorem lintegral_le_minimaxRisk_of_cylinder_of_isSeparable (B' : Submodule ℝ (B →L[ℝ] ℝ))
    {P : ∀ n, H → Measure (𝒳 n)} {κ : ∀ _ : ℕ, H → B} {r : ℕ → B →ₗ[ℝ] B}
    {T : ∀ n, 𝒳 n → B} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B}
    (hGm : Measurable G) {S : Set B} (hS : TopologicalSpace.IsSeparable S)
    (hGS : ∀ᵐ ω ∂μ, G ω ∈ S)
    (hcyl : ∀ (ι : Type) [Fintype ι] (w : ι → ℝ≥0) (m : ℕ) (β : ι → B →L[ℝ] (Fin m → ℝ))
      (K : ι → Set (Fin m → ℝ)), (∀ i (l : Fin m), (ContinuousLinearMap.proj l).comp (β i) ∈ B') →
      (∀ i, IsCompact (K i)) → (∀ i, Convex ℝ (K i)) → (∀ i, ∀ y ∈ K i, -y ∈ K i) →
      ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ ≤ minimaxRisk P κ r T (cylinderLoss w β K))
    {ℓ : B → ℝ} (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤
      minimaxRisk P κ r T (fun y => ENNReal.ofReal (ℓ y)) := by
  classical
  set mm := minimaxRisk P κ r T (fun y => ENNReal.ofReal (ℓ y)) with hmm
  have hℓm : Measurable ℓ := hℓ.subconvex.lowerSemicontinuous.measurable
  -- step 1: the dyadic approximations
  have hstep : ∀ q : ℕ, ∫⁻ ω, ENNReal.ofReal (dyadicStep q (ℓ (G ω))) ∂μ ≤ mm := by
    intro q
    set Sq := Finset.Icc (1 : ℕ) (4 ^ q)
    have hC : ∀ i : ℕ, ∃ (b : ℕ → StrongDual ℝ B) (c : ℕ → ℝ), (∀ n, b n ∈ B') ∧
        (∀ y, ℓ y ≤ (i : ℝ) / 2 ^ q → ∀ n, |b n y| ≤ c n) ∧
        ∀ y ∈ S, ¬ ℓ y ≤ (i : ℝ) / 2 ^ q → ∃ n, c n < |b n y| := fun i =>
      exists_seq_abs_le_iff_of_isSeparable B' (hℓ.2 _).1 (hℓ.2 _).2.1 (hℓ.2 _).2.2 hS
    choose b c hbB hbc hcb using hC
    set w : Sq → ℝ≥0 := fun _ => ((2 ^ q : ℝ)⁻¹).toNNReal
    set L : ℕ → B → ℝ≥0∞ := fun M => cylinderLoss w (fun i : Sq => boxMap (b i) M)
      (fun i : Sq => boxSet (c i) M) with hL
    have h2 : (0 : ℝ) < 2 ^ q := by positivity
    have hlt : ∀ (i : ℕ) (y : B), (i : ℝ) < 2 ^ q * ℓ y ↔ ¬ ℓ y ≤ (i : ℝ) / 2 ^ q := by
      intro i y
      rw [not_le, div_lt_iff₀ h2, mul_comm]
    have hdy : ∀ y, ENNReal.ofReal (dyadicStep q (ℓ y)) =
        ∑ i : Sq, (w i : ℝ≥0∞) * (if ¬ ℓ y ≤ (i : ℝ) / 2 ^ q then 1 else 0) := by
      intro y
      rw [ofReal_dyadicStep, ← Finset.sum_coe_sort Sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, hlt]
      rfl
    have hLle : ∀ M y, L M y ≤ ENNReal.ofReal (dyadicStep q (ℓ y)) := by
      intro M y
      rw [hdy]
      simp only [hL, cylinderLoss]
      refine Finset.sum_le_sum fun i _ => ?_
      gcongr (w i : ℝ≥0∞) * ?_
      by_cases hy : boxMap (b i) M y ∈ (boxSet (c i) M)ᶜ
      · have : ¬ ℓ y ≤ (i : ℝ) / 2 ^ q := by
          intro hle
          rw [mem_compl_iff, boxMap_mem_boxSet_iff] at hy
          exact hy fun l => hbc i y hle l
        rw [Set.indicator_of_mem hy]
        simp [this]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    have hmono : Monotone L := by
      intro M M' hMM' y
      simp only [hL, cylinderLoss]
      refine Finset.sum_le_sum fun i _ => ?_
      gcongr (w i : ℝ≥0∞) * ?_
      by_cases hy : boxMap (b i) M y ∈ (boxSet (c i) M)ᶜ
      · have hy' : boxMap (b i) M' y ∈ (boxSet (c i) M')ᶜ := by
          rw [mem_compl_iff, boxMap_mem_boxSet_iff] at hy ⊢
          push Not at hy ⊢
          obtain ⟨l, hl⟩ := hy
          exact ⟨Fin.castLE hMM' l, by simpa using hl⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
        exact le_rfl
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    have hsup : ∀ y ∈ S, ENNReal.ofReal (dyadicStep q (ℓ y)) ≤ ⨆ M, L M y := by
      intro y hyS
      have hev : ∀ i : Sq, ∀ᶠ M in atTop,
          (if ¬ ℓ y ≤ (i : ℝ) / 2 ^ q then (1 : ℝ≥0∞) else 0) ≤
            (boxSet (c i) M)ᶜ.indicator 1 (boxMap (b i) M y) := by
        intro i
        by_cases h : ¬ ℓ y ≤ (i : ℝ) / 2 ^ q
        · obtain ⟨n, hn⟩ := hcb i y hyS h
          filter_upwards [eventually_gt_atTop n] with M hM
          have hy : boxMap (b i) M y ∈ (boxSet (c i) M)ᶜ := by
            rw [mem_compl_iff, boxMap_mem_boxSet_iff]
            push Not
            exact ⟨⟨n, hM⟩, hn⟩
          rw [Set.indicator_of_mem hy]
          simp [h]
        · exact Eventually.of_forall fun M => by simp [h]
      obtain ⟨M, hM⟩ := (eventually_all.2 hev).exists
      rw [hdy]
      refine le_iSup_of_le M ?_
      simp only [hL, cylinderLoss]
      exact Finset.sum_le_sum fun i _ => by gcongr; exact hM i
    have hLm : ∀ M, Measurable fun ω => L M (G ω) := by
      intro M
      simp only [hL, cylinderLoss]
      exact Finset.measurable_sum _ fun i _ => Measurable.const_mul (by
        exact (measurable_one.indicator
          (isCompact_boxSet (c i) M).isClosed.measurableSet.compl).comp
            ((boxMap (b i) M).continuous.measurable.comp hGm)) _
    calc ∫⁻ ω, ENNReal.ofReal (dyadicStep q (ℓ (G ω))) ∂μ
        ≤ ∫⁻ ω, ⨆ M, L M (G ω) ∂μ := lintegral_mono_ae (hGS.mono fun ω hω => hsup _ hω)
      _ = ⨆ M, ∫⁻ ω, L M (G ω) ∂μ := lintegral_iSup hLm fun M M' h ω => hmono h _
      _ ≤ mm := by
        refine iSup_le fun M => ?_
        refine (hcyl Sq w M _ _ (fun i l => by rw [proj_comp_boxMap]; exact hbB i l)
          (fun i => isCompact_boxSet _ _) (fun i => convex_boxSet _ _)
          (fun i y hy => neg_mem_boxSet hy)).trans ?_
        refine minimaxRisk_mono fun y => (hLle M y).trans ?_
        exact ENNReal.ofReal_le_ofReal (dyadicStep_le q (hℓ.1 y))
  -- step 2: `ℓ_r → ℓ` and Fatou's lemma
  have hmeas : ∀ q, Measurable fun ω => ENNReal.ofReal (dyadicStep q (ℓ (G ω))) := fun q =>
    ENNReal.measurable_ofReal.comp ((dyadicStep_mono q).measurable.comp (hℓm.comp hGm))
  calc ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ
      = ∫⁻ ω, liminf (fun q => ENNReal.ofReal (dyadicStep q (ℓ (G ω)))) atTop ∂μ := by
        refine lintegral_congr fun ω => ?_
        exact ((ENNReal.tendsto_ofReal (tendsto_dyadicStep (hℓ.1 _))).liminf_eq).symm
    _ ≤ liminf (fun q => ∫⁻ ω, ENNReal.ofReal (dyadicStep q (ℓ (G ω))) ∂μ) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ mm := liminf_le_of_frequently_le' (Frequently.of_forall hstep)

end StepB

section Theorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.5 (local asymptotic minimax theorem) for nonseparable `B`** (p. 563).
Let `H` be any real inner product space, `B` any real normed space with its Borel σ-field,
and `B'` any subspace of `B*`. Let the experiments be asymptotically normal, the parameters
regular, and `G` a Borel measurable map with tight law and `b(G) ~ N(0, ‖b ∘ κ̇‖²)` for every
`b ∈ B*`. If every `b(rₙ(Tₙ − κₙ(0)))`, `b ∈ B'`, is measurable, then for every
`τ(B')`-subconvex `ℓ`,
`E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))` (`minimaxRisk`).

Deviations from the book: measurability of each `b(rₙ(Tₙ − κₙ(0)))`, `b ∈ B'`, for every `n`,
not only asymptotically, replaces asymptotic `B'`-measurability (it implies it,
`asymptoticallyMeasurableFor_of_measurable_comp`, so the theorem is weaker than the book's in
this respect; but `rₙ(Tₙ − κₙ(0))` itself need not be Borel measurable, as for coordinatewise
measurable maps into `ℓ^∞(T)` with `B'` spanned by the coordinate evaluations); `B'` need not
separate points of `B` (when it does not, a `τ(B')`-subconvex `ℓ` is constant on the cosets of
`⋂_{b ∈ B'} ker b`; for `B' = 0`, `ℓ` is constant); `B` need not be complete;
no regularity of `Tₙ` is assumed. The proof reduces to the separable set carrying the tight
law of `G` (`exists_isSeparable_ae_mem_of_isTight`), with step (a) from
`lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp` and step (b) from
`lintegral_le_minimaxRisk_of_cylinder_of_isSeparable`. -/
theorem lintegral_le_minimaxRisk_of_isTight (B' : Submodule ℝ (B →L[ℝ] ℝ))
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B}
    (hZ : ∀ n, ∀ b ∈ B', Measurable fun x => b (r n (T n x - κ n 0)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B} (hGm : Measurable G)
    (hGt : IsTightMeasureSet {μ.map G})
    (hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    {ℓ : B → ℝ} (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤
      minimaxRisk P κ r T (fun y => ENNReal.ofReal (ℓ y)) := by
  obtain ⟨S, hS, hGS⟩ := exists_isSeparable_ae_mem_of_isTight hGm hGt
  refine lintegral_le_minimaxRisk_of_cylinder_of_isSeparable B' hGm hS hGS
    (fun ι _ w m β K hβ hKc hKv hKs => ?_) hℓ
  exact lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp hAN hRP w β
    (fun n i => measurable_pi_iff.2 fun l => hZ n _ (hβ i l))
    (fun i => (β i).continuous.measurable.comp hGm) hGlaw hKc hKv hKs

/-- **Theorem 3.12.5** (p. 563) in the shape of `MinimaxTheoremStatement` for nonseparable `B`:
`lintegral_le_minimaxRisk_of_isTight` with `G` as in `IsKappaGaussian`. It differs from
`MinimaxTheoremStatement` only in the measurability hypothesis: each `b(rₙ(Tₙ − κₙ(0)))`,
`b ∈ B'`, is measurable for every `n`, in place of asymptotic `B'`-measurability of
`rₙ(Tₙ − κₙ(0))` (a stronger hypothesis, see `asymptoticallyMeasurableFor_of_measurable_comp`).
The hypothesis that `B'` separates points is not used (when it fails, `ℓ` is constant on the
cosets of `⋂_{b ∈ B'} ker b`), and the hypothesis that `μ` is a probability measure is omitted
because it follows from the Gaussian marginals. -/
theorem minimax_of_isTight {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {B' : Submodule ℝ (B →L[ℝ] ℝ)} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {G : Ω' → B} {ℓ : B → ℝ} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hG : IsKappaGaussian κdot G μ)
    (hZ : ∀ n, ∀ b ∈ B', Measurable fun x => b (r n (T n x - κ n 0)))
    (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I,
      ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n h))) ∂P n h) atTop := by
  have := hP
  exact lintegral_le_minimaxRisk_of_isTight B' hAN hRP hZ hG.1 hG.2.1 hG.2.2 hℓ

/-- **Example 3.12.6 for nonseparable `B`** (p. 565): if `rₙ(Tₙ − κₙ(0))` is Borel measurable
into an arbitrary normed space `B` and `G` is as in `IsKappaGaussian` (tight), the minimax bound
holds for every subconvex `ℓ` (`B' = B*`, `weakSubconvex_top_iff_subconvex`). The book states
the example for separable Banach `B`. -/
theorem minimax_of_isTight_of_measurable {P : ∀ n, H → Measure (𝒳 n)}
    (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {G : Ω' → B} {ℓ : B → ℝ} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hG : IsKappaGaussian κdot G μ)
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) (hℓ : Subconvex ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I,
      ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n h))) ∂P n h) atTop :=
  minimax_of_isTight (B' := ⊤) hP hAN hRP hG
    (fun n b _ => b.continuous.measurable.comp (hZ n))
    (weakSubconvex_top_iff_subconvex.2 hℓ)

omit [MeasurableSpace B] [BorelSpace B] in
/-- Measurability of every `b(Zₙ)`, `b ∈ B'`, for every `n` implies asymptotic
`B'`-measurability (p. 563): then `E* f(Zₙ) = E_* f(Zₙ)` for every
`f = g(b'₁·, …, b'ₖ·)`. It relates the hypothesis of `minimax_of_isTight` to that of
`MinimaxTheoremStatement`. -/
theorem asymptoticallyMeasurableFor_of_measurable_comp {B' : Submodule ℝ (B →L[ℝ] ℝ)}
    {μ : ∀ n, Measure (𝒳 n)} [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, 𝒳 n → B}
    (hZ : ∀ n, ∀ b ∈ B', Measurable (fun x => b (Z n x))) :
    AsymptoticallyMeasurableFor B' μ Z := by
  intro k b hb g
  refine tendsto_const_nhds.congr fun n => ?_
  have hm : Measurable fun x => g fun j => b j (Z n x) :=
    g.continuous.measurable.comp (measurable_pi_iff.2 fun j => hZ n (b j) (hb j))
  rw [outerExp_eq_integral (isBoundedMap_comp g _) hm,
    innerExp_eq_integral (isBoundedMap_comp g _) hm, sub_self]

end Theorem

section Example

/-- The standard normal law on `ℝ` is the Gaussian element of `IsKappaGaussian` for
`κ̇ = id`. -/
theorem isKappaGaussian_id_gaussianReal :
    IsKappaGaussian (ContinuousLinearMap.id ℝ ℝ) (id : ℝ → ℝ) (gaussianReal 0 1) := by
  refine ⟨measurable_id, by rw [Measure.map_id]; exact isTightMeasureSet_singleton, fun b => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, b = ContinuousLinearMap.toSpanSingleton ℝ c :=
    ⟨b 1, ContinuousLinearMap.ext_ring (by simp)⟩
  have hfun : (fun ω : ℝ => ContinuousLinearMap.toSpanSingleton ℝ c (id ω)) =
      fun ω => c * ω := by
    funext ω
    simp [mul_comm]
  rw [hfun, gaussianReal_map_const_mul, mul_zero, mul_one, ContinuousLinearMap.comp_id]
  congr 1
  ext
  simp [Real.norm_eq_abs, sq_abs]

/-- The absolute value on `ℝ` is subconvex. -/
theorem subconvex_abs : Subconvex (fun y : ℝ => |y|) := by
  refine ⟨fun y => abs_nonneg y, fun c => ⟨isClosed_le continuous_abs continuous_const, ?_,
    fun y hy => by simpa using hy⟩⟩
  have : {y : ℝ | |y| ≤ c} = Icc (-c) c := by ext y; simp [abs_le]
  rw [this]
  exact convex_Icc _ _

/-- Non-vacuity of `minimax_of_isTight_of_measurable`: in the Gaussian shift experiments
`Pₙ,ₕ = N(h, 1)` on `ℝ` (`asymptoticallyNormal_gaussianShift`) with `κₙ(h) = h`, `rₙ = id`,
`Tₙ(x) = x` and `ℓ = |·|`, the local minimax risk is at least `E|N(0, 1)| > 0`. -/
example : 0 < ∫⁻ ω, ENNReal.ofReal |ω| ∂gaussianReal 0 1 ∧
    ∫⁻ ω, ENNReal.ofReal |ω| ∂gaussianReal 0 1 ≤ ⨆ I : Finset ℝ, liminf (fun _n : ℕ => ⨆ h ∈ I,
      ∫⁻ x, ENNReal.ofReal |(LinearMap.id : ℝ →ₗ[ℝ] ℝ) (x - h)| ∂gaussianReal h 1) atTop := by
  refine ⟨?_, ?_⟩
  · have hm : Measurable fun ω : ℝ => ENNReal.ofReal |ω| :=
      ENNReal.measurable_ofReal.comp continuous_abs.measurable
    rw [lintegral_pos_iff_support hm]
    have hsupp : Function.support (fun ω : ℝ => ENNReal.ofReal |ω|) = {0}ᶜ := by
      ext ω
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos,
        mem_compl_iff, mem_singleton_iff]
    rw [hsupp]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
    rw [measure_compl (measurableSet_singleton 0) (by simp), Real.volume_singleton,
      Real.volume_univ] at this
    simp at this
  · exact minimax_of_isTight_of_measurable (P := fun (_ : ℕ) (h : ℝ) => gaussianReal h 1)
      (κ := fun _ h => h) (r := fun _ => LinearMap.id) (T := fun _ x => x)
      (fun _ _ => inferInstance) asymptoticallyNormal_gaussianShift
      (fun h => by simp) isKappaGaussian_id_gaussianReal
      (fun _ => by simpa using measurable_id') subconvex_abs

/-- The tight Gaussian `G(ω) = ω e` in a normed space, for `ω ~ N(0, 1)`. -/
theorem isKappaGaussian_smul_gaussianReal {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] (e : B) :
    IsKappaGaussian (ContinuousLinearMap.toSpanSingleton ℝ e) (fun ω : ℝ => ω • e)
      (gaussianReal 0 1) := by
  have hc : Continuous fun ω : ℝ => ω • e := continuous_id.smul continuous_const
  refine ⟨hc.measurable, ?_, fun b => ?_⟩
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := gaussianReal 0 1)) ε hε
    refine ⟨(fun ω : ℝ => ω • e) '' K, hK.image hc, ?_⟩
    rintro _ rfl
    rw [Measure.map_apply hc.measurable (hK.image hc).isClosed.measurableSet.compl]
    exact (measure_mono (s := (fun ω : ℝ => ω • e) ⁻¹' ((fun ω : ℝ => ω • e) '' K)ᶜ) (t := Kᶜ)
      fun ω hω hωK => hω ⟨ω, hωK, rfl⟩).trans (hle _ rfl)
  · have hfun : (fun ω : ℝ => b (ω • e)) = fun ω => b e * ω := by
      funext ω
      rw [map_smul, smul_eq_mul, mul_comm]
    have hn : b.comp (ContinuousLinearMap.toSpanSingleton ℝ e) =
        ContinuousLinearMap.toSpanSingleton ℝ (b e) :=
      ContinuousLinearMap.ext_ring (by simp)
    rw [hfun, gaussianReal_map_const_mul, mul_zero, mul_one, hn]
    congr 1
    ext
    simp [Real.norm_eq_abs, sq_abs]

/-- The norm of a normed space is subconvex. -/
theorem subconvex_norm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Subconvex (fun y : B => ‖y‖) := by
  refine ⟨fun y => norm_nonneg y, fun c => ⟨isClosed_le continuous_norm continuous_const, ?_,
    fun y hy => by simpa using hy⟩⟩
  have : {y : B | ‖y‖ ≤ c} = Metric.closedBall 0 c := by ext y; simp
  rw [this]
  exact convex_closedBall _ _

/-- Non-vacuity of `minimax_of_isTight_of_measurable` in a nonseparable space: in
`ℕ →ᵇ ℝ` (bounded sequences with the supremum norm, with any Borel σ-field) let `e = 1`,
`Pₙ,ₕ = N(h, 1)`, `κₙ(h) = h e`, `rₙ = id`, `Tₙ(x) = x e`, `G = ω e` with `ω ~ N(0, 1)` and
`ℓ = ‖·‖`. The local minimax risk is at least `E‖G‖ = E|N(0, 1)| > 0`. -/
example [MeasurableSpace (ℕ →ᵇ ℝ)] [BorelSpace (ℕ →ᵇ ℝ)] :
    0 < ∫⁻ ω, ENNReal.ofReal ‖ω • (1 : ℕ →ᵇ ℝ)‖ ∂gaussianReal 0 1 ∧
    ∫⁻ ω, ENNReal.ofReal ‖ω • (1 : ℕ →ᵇ ℝ)‖ ∂gaussianReal 0 1 ≤
      ⨆ I : Finset ℝ, liminf (fun _n : ℕ => ⨆ h ∈ I, ∫⁻ x, ENNReal.ofReal
        ‖(LinearMap.id : (ℕ →ᵇ ℝ) →ₗ[ℝ] (ℕ →ᵇ ℝ)) (x • (1 : ℕ →ᵇ ℝ) - h • 1)‖
          ∂gaussianReal h 1) atTop := by
  have he : ‖(1 : ℕ →ᵇ ℝ)‖ = 1 := by
    exact norm_one
  refine ⟨?_, ?_⟩
  · have hm : Measurable fun ω : ℝ => ENNReal.ofReal ‖ω • (1 : ℕ →ᵇ ℝ)‖ := by fun_prop
    rw [lintegral_pos_iff_support hm]
    have hsupp : Function.support (fun ω : ℝ => ENNReal.ofReal ‖ω • (1 : ℕ →ᵇ ℝ)‖) =
        {0}ᶜ := by
      ext ω
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, norm_smul, he,
        mul_one, Real.norm_eq_abs, abs_pos, mem_compl_iff, mem_singleton_iff]
    rw [hsupp]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
    rw [measure_compl (measurableSet_singleton 0) (by simp), Real.volume_singleton,
      Real.volume_univ] at this
    simp at this
  · exact minimax_of_isTight_of_measurable (P := fun (_ : ℕ) (h : ℝ) => gaussianReal h 1)
      (κ := fun _ h => h • (1 : ℕ →ᵇ ℝ)) (r := fun _ => LinearMap.id)
      (T := fun _ x => x • (1 : ℕ →ᵇ ℝ)) (G := fun ω : ℝ => ω • (1 : ℕ →ᵇ ℝ))
      (fun _ _ => inferInstance) asymptoticallyNormal_gaussianShift
      (fun h => by simp) (isKappaGaussian_smul_gaussianReal 1)
      (fun _ => by
        have hc : Continuous fun x : ℝ => x • (1 : ℕ →ᵇ ℝ) := continuous_id.smul continuous_const
        simpa using hc.measurable)
      subconvex_norm

end Example

end EmpiricalProcess
