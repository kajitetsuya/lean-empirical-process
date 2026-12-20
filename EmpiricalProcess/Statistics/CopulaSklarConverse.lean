/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CopulaSklar

/-!
# Every copula arises from a randomized probability integral transform (Problem 3.10.13 (ii))

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10,
Problem 3.10.13 (ii) (p. 547): for `(X, Y)` with distribution function `H` and marginals `F`, `G`,
every copula of `H` is the distribution function of `(U, V) = (F(X−) + A F{X}, G(Y−) + B G{Y})`
for suitable `A`, `B` such that `A` given `X` and `B` given `Y` are uniform.

## Setting and notation

As in `Statistics/CopulaSklar.lean`: `H` is the law `μ` of `(X, Y)` on `ℝ²`, `F` and `G` are the
distribution functions of its marginals, `F⁻¹` is the left-continuous quantile function, and the
randomized probability integral transform is `distribTransform ν x a = F(x−) + a F{x}`.
"`A` given `X` is uniform" is used in the equivalent form "`A` is independent of `X` and has the
uniform law `𝕌` on `[0, 1]`". A copula of `H` is a law `κ` on `ℝ²` with uniform marginals on
`[0, 1]` whose distribution function `C` satisfies `H(x, y) = C(F(x), G(y))` for all `x`, `y`.

## Main declarations

* `map_distribTransform_prod`: for `(X, A) ∼ ν ⊗ 𝕌`, `F(X−) + A F{X} ∼ 𝕌` (Problem 3.10.13 (i)
  as an equality of laws).
* `ae_sklarQuantile_distribTransform`: the identity `F⁻¹(F(X−) + A F{X}) = X` of the hint holds
  almost surely (it can fail pointwise, `cdfLeftQuantile_distribTransform_ne`).
* `map_sklarQuantile`: the quantile transformation `F⁻¹(U) ∼ ν` for `U ∼ 𝕌`.
* `map_sklarQuantile_sklarRandomizer`: the joint law in the hint. If `U`, `A'` are independent
  uniform, then `X = F⁻¹(U)` and `A = (U − F(X−)) / F{X}` (`A = A'` when `F{X} = 0`;
  `sklarRandomizer`) satisfy `(X, A) ∼ ν ⊗ 𝕌`.
* `distribTransform_sklarRandomizer`: `F(X−) + A F{X} = U` for every `U ∈ (0, 1)`.
* **Problem 3.10.13 (ii)**: `sklarSpace_spec` (the construction of the hint on the explicit space
  `sklarSpace κ = κ ⊗ 𝕌 ⊗ 𝕌`, with `X = sklarX μ`, `Y = sklarY μ`, `A = sklarA μ`,
  `B = sklarB μ`) and `exists_distribTransform_map_eq` (the existence statement): `(X, Y) ∼ μ`,
  `A` uniform and independent of `X`, `B` uniform and independent of `Y`, and
  `(F(X−) + A F{X}, G(Y−) + B G{Y}) ∼ κ`.
* Tools: `ext_of_Iic_prod_Iic` (finite measures on `ℝ²` are determined by their values on
  quadrants), `volume_restrict_Icc_zero_one_Iic`.
* Non-vacuity with atoms: `(X, Y) = (Z, Z)` with `Z` uniform on `{0, 1}` and the comonotone
  copula `M(u, v) = min(u, v)` (`comonotoneCopula`, `halfDiracDiag_real_eq_comonotoneCopula`); it
  exercises only the atomic branch of the randomizer.

## Deviations and remarks on the hint

* The copula `C` is represented by its law `κ`; `H = C(F, G)` is the hypothesis
  `μ((−∞, x] × (−∞, y]) = κ((−∞, F(x)] × (−∞, G(y)])`. The conclusion identifies the law of
  `(U, V)` with `κ`, which is stronger than identifying the distribution function.
* `F⁻¹` is replaced by `sklarQuantile`, which agrees with it on `(0, 1)` and is `0` elsewhere
  (`(U, V) ∈ (0, 1)²` almost surely).
* **Misprint in the hint** (p. 547): the hint writes `F⁻¹(V)` for `Y` twice (in "Similarly
  `F⁻¹(V) = Y`" and in `P(F⁻¹(U) ≤ x, F⁻¹(V) ≤ y)`) and defines `Y = F⁻¹(V)`; the marginal of
  `Y` is `G`, so `G⁻¹(V)` is meant. Here `Y = G⁻¹(V)`.
* The hint takes `A` "arbitrary uniform if `F{X} = 0`"; for `A` given `X` to be uniform, this
  auxiliary variable must be chosen uniform conditionally on `X`, for instance independent of
  `(U, V)` (with `A' = U` and `F` continuous, `A = F(X)` is a function of `X`). Here `A'` and `B'`
  are independent of `(U, V)` and of each other. The hint
  also leaves implicit that `(X, Y) ∼ H` and `U = F(X−) + A F{X}`; both are proved here.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- The uniform law on `[0, 1]`, as a measure on `ℝ`. -/
local notation "𝕌" => (volume.restrict (Icc (0 : ℝ) 1) : Measure ℝ)

section Tools

private theorem isProbabilityMeasure_unif_sklar : IsProbabilityMeasure 𝕌 :=
  ⟨by simp⟩

/-- `𝕌(−∞, a] = (a ∧ 1)⁺`, written as `ofReal (min a 1)`. -/
theorem volume_restrict_Icc_zero_one_Iic (a : ℝ) : 𝕌 (Iic a) = ENNReal.ofReal (min a 1) := by
  rw [Measure.restrict_apply measurableSet_Iic,
    show Iic a ∩ Icc 0 1 = Icc 0 (min a 1) by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto,
    Real.volume_Icc, sub_zero]

/-- Two finite measures on `ℝ²` that agree on all quadrants `(−∞, x] × (−∞, y]` are equal. -/
theorem ext_of_Iic_prod_Iic {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ x y, μ (Iic x ×ˢ Iic y) = ν (Iic x ×ˢ Iic y)) : μ = ν := by
  have hsp : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) :=
    ⟨fun n : ℕ => Iic (n : ℝ), fun n => mem_range_self _,
      iUnion_eq_univ_iff.2 fun x => ⟨⌈x⌉₊, mem_Iic.2 (Nat.le_ceil x)⟩⟩
  have hgen : (borel ℝ) = MeasurableSpace.generateFrom (range Iic) :=
    borel_eq_generateFrom_Iic ℝ
  have hR : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) := by
    rw [← hgen]; exact (BorelSpace.measurable_eq (α := ℝ))
  have hP : (inferInstance : MeasurableSpace (ℝ × ℝ)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) (range Iic) (range Iic)) := by
    rw [← generateFrom_prod_eq hsp hsp, ← hR]
  have hmono : ∀ n : ℕ,
      Iic (n : ℝ) ×ˢ Iic (n : ℝ) ⊆ Iic ((n + 1 : ℕ) : ℝ) ×ˢ Iic ((n + 1 : ℕ) : ℝ) :=
    fun n => prod_mono (Iic_subset_Iic.2 (by push_cast; linarith))
      (Iic_subset_Iic.2 (by push_cast; linarith))
  have hU : (⋃ n : ℕ, Iic (n : ℝ) ×ˢ Iic (n : ℝ)) = univ := by
    refine iUnion_eq_univ_iff.2 fun p => ⟨max ⌈p.1⌉₊ ⌈p.2⌉₊, ?_, ?_⟩
    · exact (Nat.le_ceil p.1).trans (by exact_mod_cast le_max_left _ _)
    · exact (Nat.le_ceil p.2).trans (by exact_mod_cast le_max_right _ _)
  refine ext_of_generate_finite _ hP (isPiSystem_Iic.prod isPiSystem_Iic) ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact h x y
  · rw [← hU, (monotone_nat_of_le_succ hmono).measure_iUnion,
      (monotone_nat_of_le_succ hmono).measure_iUnion]
    simp only [h]

end Tools

/-! ### The quantile and the randomizer of the hint -/

section Randomizer

/-- The left-continuous quantile `F⁻¹(u)` on `(0, 1)`, set to `0` outside `(0, 1)` (where the
infimum is not meaningful). -/
noncomputable def sklarQuantile (ν : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then cdfLeftQuantile (cdf ν) u else 0

/-- The randomizer of the hint to Problem 3.10.13 (ii): with `x = F⁻¹(u)`, it is
`(u − F(x−)) / F{x}` if `F{x} > 0` and the auxiliary value `a` otherwise. -/
noncomputable def sklarRandomizer (ν : Measure ℝ) (u a : ℝ) : ℝ :=
  if 0 < ν.real {sklarQuantile ν u} then
    (u - ν.real (Iio (sklarQuantile ν u))) / ν.real {sklarQuantile ν u}
  else a

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem sklarQuantile_of_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    sklarQuantile ν u = cdfLeftQuantile (cdf ν) u := by
  simp [sklarQuantile, hu]

omit [IsProbabilityMeasure ν] in
/-- The Galois connection: `F⁻¹(u) ≤ x ↔ u ≤ F(x)` for `u ∈ (0, 1)`. -/
theorem sklarQuantile_le_iff {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    sklarQuantile ν u ≤ x ↔ u ≤ cdf ν x := by
  rw [sklarQuantile_of_mem ν hu, ← not_lt, ← not_lt,
    cdf_lt_iff_lt_cdfLeftQuantile ν hu.1 hu.2]

theorem measurable_measureReal_Iio : Measurable fun x : ℝ => ν.real (Iio x) :=
  Monotone.measurable fun _ _ hxy => measureReal_mono (Iio_subset_Iio hxy)

theorem measurable_measureReal_singleton : Measurable fun x : ℝ => ν.real {x} := by
  have h : (fun x : ℝ => ν.real {x}) = fun x => cdf ν x - ν.real (Iio x) := by
    funext x; rw [← measureReal_Iio_add_singleton ν x]; ring
  rw [h]
  exact (monotone_cdf ν).measurable.sub (measurable_measureReal_Iio ν)

omit [IsProbabilityMeasure ν] in
theorem measurable_sklarQuantile : Measurable (sklarQuantile ν) := by
  refine measurable_of_Iic fun x => ?_
  have h : sklarQuantile ν ⁻¹' Iic x =
      (Ioo (0 : ℝ) 1 ∩ {u | u ≤ cdf ν x}) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ {_u | (0 : ℝ) ≤ x}) := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, sklarQuantile_le_iff ν hu]
    · simp [sklarQuantile, hu]
  rw [h]
  exact (measurableSet_Ioo.inter (measurableSet_le measurable_id measurable_const)).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

theorem measurable_sklarRandomizer :
    Measurable fun p : ℝ × ℝ => sklarRandomizer ν p.1 p.2 := by
  have hq : Measurable fun p : ℝ × ℝ => sklarQuantile ν p.1 :=
    (measurable_sklarQuantile ν).comp measurable_fst
  have hm : Measurable fun p : ℝ × ℝ => ν.real {sklarQuantile ν p.1} :=
    (measurable_measureReal_singleton ν).comp hq
  have hc : Measurable fun p : ℝ × ℝ => ν.real (Iio (sklarQuantile ν p.1)) :=
    (measurable_measureReal_Iio ν).comp hq
  refine Measurable.ite (measurableSet_lt measurable_const hm) ?_ measurable_snd
  exact (measurable_fst.sub hc).div hm

theorem measurable_distribTransform :
    Measurable fun p : ℝ × ℝ => distribTransform ν p.1 p.2 :=
  ((measurable_measureReal_Iio ν).comp measurable_fst).add
    (measurable_snd.mul ((measurable_measureReal_singleton ν).comp measurable_fst))

/-- **The randomizer reconstructs `u`**: `F(x−) + A F{x} = u` for `x = F⁻¹(u)` and
`A = sklarRandomizer ν u a`, for every `u ∈ (0, 1)` and every `a`. -/
theorem distribTransform_sklarRandomizer {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (a : ℝ) :
    distribTransform ν (sklarQuantile ν u) (sklarRandomizer ν u a) = u := by
  set x := sklarQuantile ν u with hx
  have hge : u ≤ cdf ν x := (sklarQuantile_le_iff ν hu x).1 le_rfl
  have hlt : ∀ y < x, cdf ν y < u := fun y hy =>
    not_le.1 fun h => absurd ((sklarQuantile_le_iff ν hu y).2 h) (not_le.2 hy)
  have hIio : ν.real (Iio x) ≤ u :=
    measureReal_Iio_le_of_forall_lt ν hu.1.le fun y hy => (hlt y hy).le
  have hs := measureReal_Iio_add_singleton ν x
  simp only [distribTransform, sklarRandomizer, ← hx]
  split_ifs with hm
  · field_simp; ring
  · have hm0 : ν.real {x} = 0 := le_antisymm (not_lt.1 hm) measureReal_nonneg
    rw [hm0] at hs ⊢
    linarith

omit [IsProbabilityMeasure ν] in
/-- For an atom `x = F⁻¹(u)`, `sklarRandomizer ν u a ≤ b ↔ u ≤ F(x−) + b F{x}`. -/
theorem sklarRandomizer_le_iff {u : ℝ} (hm : 0 < ν.real {sklarQuantile ν u}) (a b : ℝ) :
    sklarRandomizer ν u a ≤ b ↔ u ≤ distribTransform ν (sklarQuantile ν u) b := by
  simp only [sklarRandomizer, hm, ite_true, distribTransform]
  rw [div_le_iff₀ hm]
  constructor <;> intro h <;> linarith

end Randomizer

/-! ### The quantile transformation and the joint law of the hint -/

section Reconstruction

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- `U = F(X−) + A F{X}` has the uniform law on `[0, 1]` when `(X, A) ∼ ν ⊗ 𝕌`
(Problem 3.10.13 (i), as an equality of laws). -/
theorem map_distribTransform_prod :
    (ν.prod 𝕌).map (fun p : ℝ × ℝ => distribTransform ν p.1 p.2) = 𝕌 := by
  have := isProbabilityMeasure_unif_sklar
  set P := ν.prod 𝕌 with hP
  have hfst : P.map Prod.fst = ν := by simp [P]
  have hsnd : P.map Prod.snd = 𝕌 := by simp [P]
  have hreal : ∀ u ∈ Icc (0 : ℝ) 1,
      P.real {p : ℝ × ℝ | distribTransform ν p.1 p.2 ≤ u} = u := by
    intro u hu
    have := measureReal_distribTransform_le (P := P) measurable_fst measurable_snd
      (indepFun_prod measurable_id measurable_id) hsnd hu
    rwa [hfst] at this
  have hS : ∀ a, P {p : ℝ × ℝ | distribTransform ν p.1 p.2 ≤ a} =
      ENNReal.ofReal (min a 1) := by
    intro a
    rcases lt_or_ge a 0 with ha | ha
    · rw [ENNReal.ofReal_of_nonpos (by linarith [min_le_left a 1])]
      refine le_antisymm ?_ bot_le
      calc P {p : ℝ × ℝ | distribTransform ν p.1 p.2 ≤ a}
          ≤ P {p : ℝ × ℝ | distribTransform ν p.1 p.2 ≤ 0} :=
            measure_mono fun p (hp : distribTransform ν p.1 p.2 ≤ a) =>
              show distribTransform ν p.1 p.2 ≤ 0 from le_trans hp ha.le
        _ = ENNReal.ofReal (P.real {p : ℝ × ℝ | distribTransform ν p.1 p.2 ≤ 0}) :=
            by rw [ofReal_measureReal]
        _ = 0 := by rw [hreal 0 ⟨le_rfl, zero_le_one⟩, ENNReal.ofReal_zero]
    rcases le_or_gt a 1 with ha1 | ha1
    · rw [min_eq_left ha1, ← ofReal_measureReal, hreal a ⟨ha, ha1⟩]
    · rw [min_eq_right ha1.le, ENNReal.ofReal_one]
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞) = ENNReal.ofReal
            (P.real {p : ℝ × ℝ | distribTransform ν p.1 p.2 ≤ 1}) := by
            rw [hreal 1 ⟨zero_le_one, le_rfl⟩, ENNReal.ofReal_one]
        _ = P {p : ℝ × ℝ | distribTransform ν p.1 p.2 ≤ 1} := ofReal_measureReal
        _ ≤ _ := measure_mono fun p (hp : distribTransform ν p.1 p.2 ≤ 1) =>
              show distribTransform ν p.1 p.2 ≤ a from le_trans hp ha1.le
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply (measurable_distribTransform ν) measurableSet_Iic,
    volume_restrict_Icc_zero_one_Iic]
  exact hS a

/-- **The hint of Problem 3.10.13, almost surely**: `F⁻¹(F(X−) + A F{X}) = X` almost surely for
`(X, A) ∼ ν ⊗ 𝕌`. (Pointwise it can fail; see `cdfLeftQuantile_distribTransform_ne`.) -/
theorem ae_sklarQuantile_distribTransform :
    ∀ᵐ p ∂(ν.prod 𝕌), sklarQuantile ν (distribTransform ν p.1 p.2) = p.1 := by
  have := isProbabilityMeasure_unif_sklar
  set P := ν.prod 𝕌 with hP
  set N := ⋃ r : ℚ, {x : ℝ | (r : ℝ) < x ∧ cdf ν x ≤ cdf ν r} with hNdef
  have hN : ν N = 0 := measure_iUnion_null fun r => measure_setOf_lt_cdf_le_eq_zero ν r
  have hN' : ∀ᵐ p ∂P, p.1 ∉ N := by
    have h : ∀ᵐ x ∂(P.map Prod.fst), x ∉ N := by
      rw [show P.map Prod.fst = ν by simp [P]]
      exact measure_eq_zero_iff_ae_notMem.1 hN
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hA : ∀ᵐ p ∂P, p.2 ∈ Ioc (0 : ℝ) 1 :=
    ae_mem_Ioc_of_map_eq_uniform measurable_snd (by simp [P])
  have hU : ∀ᵐ p ∂P, distribTransform ν p.1 p.2 ∈ Ioo (0 : ℝ) 1 := by
    have h : ∀ᵐ y ∂(P.map fun p : ℝ × ℝ => distribTransform ν p.1 p.2),
        y ∈ Ioo (0 : ℝ) 1 := by
      rw [map_distribTransform_prod, ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ ({0, 1} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
      filter_upwards [h0] with y hy hmem
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
      exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hy.1), lt_of_le_of_ne hmem.2 hy.2⟩
    exact ae_of_ae_map (measurable_distribTransform ν).aemeasurable h
  filter_upwards [hN', hA, hU] with p hpN hpA hpU
  rw [sklarQuantile_of_mem ν hpU]
  rcases (measureReal_nonneg : 0 ≤ ν.real {p.1}).eq_or_lt with hm | hm
  · have hs := measureReal_Iio_add_singleton ν p.1
    have hdt : distribTransform ν p.1 p.2 = cdf ν p.1 := by
      simp only [distribTransform, ← hm]
      rw [← hm] at hs
      linarith
    rw [hdt]
    refine IsLeast.csInf_eq ⟨show cdf ν p.1 ≤ cdf ν p.1 from le_rfl,
      fun y (hy : cdf ν p.1 ≤ cdf ν y) => not_lt.1 fun hyx => hpN ?_⟩
    obtain ⟨r, hyr, hrx⟩ := exists_rat_btwn hyx
    exact mem_iUnion.2 ⟨r, hrx, le_trans hy (monotone_cdf ν hyr.le)⟩
  · exact cdfLeftQuantile_distribTransform_of_pos ν hm hpA

/-- **The quantile transformation**: `F⁻¹(U) ∼ ν` for `U` uniform on `[0, 1]`. -/
theorem map_sklarQuantile : Measure.map (sklarQuantile ν) 𝕌 = ν := by
  have := isProbabilityMeasure_unif_sklar
  rw [← map_distribTransform_prod ν,
    Measure.map_map (measurable_sklarQuantile ν) (measurable_distribTransform ν)]
  have h : (sklarQuantile ν ∘ fun p : ℝ × ℝ => distribTransform ν p.1 p.2) =ᵐ[ν.prod 𝕌]
      Prod.fst := ae_sklarQuantile_distribTransform ν
  rw [Measure.map_congr h]
  simp

/-- **The joint law in the hint of Problem 3.10.13 (ii)**: if `U` and `A'` are independent and
uniform on `[0, 1]`, then `X = F⁻¹(U)` and `A = (U − F(X−)) / F{X}` (`A = A'` if `F{X} = 0`) are
independent, with `X ∼ ν` and `A` uniform on `[0, 1]`. -/
theorem map_sklarQuantile_sklarRandomizer :
    (Measure.prod 𝕌 𝕌).map (fun p : ℝ × ℝ => (sklarQuantile ν p.1, sklarRandomizer ν p.1 p.2)) =
      ν.prod 𝕌 := by
  have := isProbabilityMeasure_unif_sklar
  have hΦ : Measurable fun p : ℝ × ℝ => (sklarQuantile ν p.1, sklarRandomizer ν p.1 p.2) :=
    ((measurable_sklarQuantile ν).comp measurable_fst).prodMk (measurable_sklarRandomizer ν)
  refine ext_of_Iic_prod_Iic fun x b => ?_
  rw [Measure.map_apply hΦ (measurableSet_Iic.prod measurableSet_Iic), Measure.prod_prod]
  set atom := {y : ℝ | 0 < ν.real {y}} with hatomdef
  have hatom : MeasurableSet atom :=
    measurableSet_lt measurable_const (measurable_measureReal_singleton ν)
  set S := {u : ℝ | sklarQuantile ν u ≤ x ∧ 0 < ν.real {sklarQuantile ν u} ∧
    u ≤ distribTransform ν (sklarQuantile ν u) b} with hSdef
  set T := sklarQuantile ν ⁻¹' (Iic x ∩ atomᶜ) with hTdef
  have hq := measurable_sklarQuantile ν
  have hSm : MeasurableSet S := by
    change MeasurableSet ({u | sklarQuantile ν u ≤ x} ∩
      ({u | 0 < ν.real {sklarQuantile ν u}} ∩
       {u | u ≤ distribTransform ν (sklarQuantile ν u) b}))
    refine (measurableSet_le hq measurable_const).inter
      ((measurableSet_lt measurable_const ((measurable_measureReal_singleton ν).comp hq)).inter
        (measurableSet_le measurable_id ?_))
    exact (measurable_distribTransform ν).comp (hq.prodMk measurable_const)
  have hTm : MeasurableSet T := hq (measurableSet_Iic.inter hatom.compl)
  have hset : (fun p : ℝ × ℝ => (sklarQuantile ν p.1, sklarRandomizer ν p.1 p.2)) ⁻¹'
      (Iic x ×ˢ Iic b) = S ×ˢ univ ∪ T ×ˢ Iic b := by
    ext ⟨u, a⟩
    simp only [mem_preimage, mem_prod, mem_Iic, mem_union, mem_univ, and_true, S, T,
      mem_inter_iff, mem_compl_iff, atom, mem_ofPred_eq]
    by_cases hm : 0 < ν.real {sklarQuantile ν u}
    · rw [sklarRandomizer_le_iff ν hm]; tauto
    · simp only [sklarRandomizer, hm, ite_false]; tauto
  have hdisj : Disjoint (S ×ˢ (univ : Set ℝ)) (T ×ˢ Iic b) := by
    refine disjoint_prod.2 (Or.inl (Set.disjoint_left.2 fun u hS hT => ?_))
    exact hT.2 hS.2.1
  have hSval : 𝕌 S = ν (Iic x ∩ atom) * 𝕌 (Iic b) := by
    conv_lhs => rw [← map_distribTransform_prod ν]
    rw [Measure.map_apply (measurable_distribTransform ν) hSm, ← Measure.prod_prod]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_sklarQuantile_distribTransform ν] with p hp
    simp only [mem_preimage, S, hp, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_Iic, atom]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      simp only [distribTransform] at h3
      exact le_of_mul_le_mul_right (by linarith) h2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, ?_⟩
      simp only [distribTransform]
      nlinarith
  have hTval : 𝕌 T = ν (Iic x ∩ atomᶜ) := by
    rw [hTdef, ← Measure.map_apply hq (measurableSet_Iic.inter hatom.compl), map_sklarQuantile]
  rw [hset, measure_union hdisj (hTm.prod measurableSet_Iic), Measure.prod_prod,
    Measure.prod_prod, measure_univ, mul_one, hSval, hTval, ← add_mul, ← Set.sdiff_eq,
    measure_inter_add_sdiff _ hatom]

end Reconstruction

/-! ### Problem 3.10.13 (ii) -/

section Converse

/-- The uniform law on `[0, 1]` lives on `(0, 1)`. -/
theorem ae_mem_Ioo_volume_restrict_Icc : ∀ᵐ y ∂𝕌, y ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have h0 : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ ({0, 1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
  filter_upwards [h0] with y hy hmem
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
  exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hy.1), lt_of_le_of_ne hmem.2 hy.2⟩

variable (μ κ : Measure (ℝ × ℝ))

/-- The probability space of the construction in the hint to Problem 3.10.13 (ii):
`ω = ((u, v), (a, b))` with `(u, v) ∼ κ` independent of two independent uniform variables. -/
noncomputable def sklarSpace : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := κ.prod (Measure.prod 𝕌 𝕌)

/-- `X = F⁻¹(U)`. -/
noncomputable def sklarX (ω : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := sklarQuantile (μ.map Prod.fst) ω.1.1

/-- `Y = G⁻¹(V)`. -/
noncomputable def sklarY (ω : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := sklarQuantile (μ.map Prod.snd) ω.1.2

/-- `A = (U − F(X−)) / F{X}`, or an independent uniform variable if `F{X} = 0`. -/
noncomputable def sklarA (ω : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  sklarRandomizer (μ.map Prod.fst) ω.1.1 ω.2.1

/-- `B = (V − G(Y−)) / G{Y}`, or an independent uniform variable if `G{Y} = 0`. -/
noncomputable def sklarB (ω : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  sklarRandomizer (μ.map Prod.snd) ω.1.2 ω.2.2

instance [IsProbabilityMeasure κ] : IsProbabilityMeasure (sklarSpace κ) := by
  have := isProbabilityMeasure_unif_sklar
  unfold sklarSpace; infer_instance

theorem measurable_sklarX : Measurable (sklarX μ) :=
  (measurable_sklarQuantile _).comp (measurable_fst.comp measurable_fst)

theorem measurable_sklarY : Measurable (sklarY μ) :=
  (measurable_sklarQuantile _).comp (measurable_snd.comp measurable_fst)

theorem measurable_sklarA [IsProbabilityMeasure μ] : Measurable (sklarA μ) := by
  have h : Measurable fun ω : (ℝ × ℝ) × (ℝ × ℝ) => (ω.1.1, ω.2.1) := by fun_prop
  exact (measurable_sklarRandomizer (μ.map Prod.fst)).comp h

theorem measurable_sklarB [IsProbabilityMeasure μ] : Measurable (sklarB μ) := by
  have h : Measurable fun ω : (ℝ × ℝ) × (ℝ × ℝ) => (ω.1.2, ω.2.2) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have h2 := (measurable_sklarRandomizer (μ.map Prod.snd)).comp h
  exact h2

variable {κ}

theorem map_fst_sklarSpace : (sklarSpace κ).map Prod.fst = κ := by
  have := isProbabilityMeasure_unif_sklar
  simp [sklarSpace]

/-- A law with uniform marginals lives on `(0, 1)²`. -/
theorem ae_mem_Ioo_prod_of_map_eq (hκ₁ : κ.map Prod.fst = 𝕌) (hκ₂ : κ.map Prod.snd = 𝕌) :
    ∀ᵐ z ∂κ, z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ z ∂κ, z.1 ∈ Ioo (0 : ℝ) 1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hκ₁ ▸ ae_mem_Ioo_volume_restrict_Icc)
  have h2 : ∀ᵐ z ∂κ, z.2 ∈ Ioo (0 : ℝ) 1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hκ₂ ▸ ae_mem_Ioo_volume_restrict_Icc)
  exact h1.and h2

theorem ae_mem_Ioo_sklarSpace (hκ₁ : κ.map Prod.fst = 𝕌) (hκ₂ : κ.map Prod.snd = 𝕌) :
    ∀ᵐ ω ∂(sklarSpace κ), ω.1.1 ∈ Ioo (0 : ℝ) 1 ∧ ω.1.2 ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ᵐ z ∂((sklarSpace κ).map Prod.fst), z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [map_fst_sklarSpace]; exact ae_mem_Ioo_prod_of_map_eq hκ₁ hκ₂
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- The law of `(X, A)`: `ν ⊗ 𝕌` (generic in the coordinate). -/
theorem map_sklarQuantile_sklarRandomizer_sklarSpace (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfg : (sklarSpace κ).map (fun ω => (f ω, g ω)) = Measure.prod 𝕌 𝕌) :
    (sklarSpace κ).map (fun ω => (sklarQuantile ν (f ω), sklarRandomizer ν (f ω) (g ω))) =
      ν.prod 𝕌 := by
  have hΦ : Measurable fun p : ℝ × ℝ => (sklarQuantile ν p.1, sklarRandomizer ν p.1 p.2) :=
    ((measurable_sklarQuantile ν).comp measurable_fst).prodMk (measurable_sklarRandomizer ν)
  rw [← map_sklarQuantile_sklarRandomizer ν, ← hfg, Measure.map_map hΦ (hf.prodMk hg)]
  rfl

theorem map_fst_fst_sklarSpace (hκ₁ : κ.map Prod.fst = 𝕌) :
    (sklarSpace κ).map (fun ω => (ω.1.1, ω.2.1)) = Measure.prod 𝕌 𝕌 := by
  have := isProbabilityMeasure_unif_sklar
  have h := Measure.map_prod_map κ (Measure.prod 𝕌 𝕌) (measurable_fst (α := ℝ) (β := ℝ))
    (measurable_fst (α := ℝ) (β := ℝ))
  rw [hκ₁] at h
  simp only [Measure.map_fst_prod, measure_univ, one_smul] at h
  rw [h]; rfl

theorem map_snd_snd_sklarSpace (hκ₂ : κ.map Prod.snd = 𝕌) :
    (sklarSpace κ).map (fun ω => (ω.1.2, ω.2.2)) = Measure.prod 𝕌 𝕌 := by
  have := isProbabilityMeasure_unif_sklar
  have h := Measure.map_prod_map κ (Measure.prod 𝕌 𝕌) (measurable_snd (α := ℝ) (β := ℝ))
    (measurable_snd (α := ℝ) (β := ℝ))
  rw [hκ₂] at h
  simp only [Measure.map_snd_prod, measure_univ, one_smul] at h
  rw [h]; rfl

end Converse

section ConverseMain

variable {μ κ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

/-- **Problem 3.10.13 (ii)** (p. 547), on the explicit space of the hint. Let `μ` be the law of
`(X, Y)` (distribution function `H`, marginal distribution functions `F`, `G`) and let `κ` be a
copula of `H`: a law on `ℝ²` with uniform marginals on `[0, 1]` whose distribution function `C`
satisfies `H(x, y) = C(F(x), G(y))`. On `Ω = ℝ² × ℝ²` with `(U, V) ∼ κ` independent of two
independent uniform variables `A'`, `B'`, put `X = F⁻¹(U)`, `Y = G⁻¹(V)`,
`A = (U − F(X−)) / F{X}` and `B = (V − G(Y−)) / G{Y}` (with `A = A'`, `B = B'` when `F{X} = 0`,
`G{Y} = 0`). Then `(X, Y) ∼ μ`, `A` is uniform and independent of `X`, `B` is uniform and
independent of `Y`, and `(F(X−) + A F{X}, G(Y−) + B G{Y}) ∼ κ`: the copula `C` arises as in
Problem 3.10.13 (i). -/
theorem sklarSpace_spec (hκ₁ : κ.map Prod.fst = 𝕌) (hκ₂ : κ.map Prod.snd = 𝕌)
    (hH : ∀ x y, μ.real (Iic x ×ˢ Iic y) =
      κ.real (Iic (cdf (μ.map Prod.fst) x) ×ˢ Iic (cdf (μ.map Prod.snd) y))) :
    (sklarSpace κ).map (fun ω => (sklarX μ ω, sklarY μ ω)) = μ ∧
    IndepFun (sklarX μ) (sklarA μ) (sklarSpace κ) ∧ (sklarSpace κ).map (sklarA μ) = 𝕌 ∧
    IndepFun (sklarY μ) (sklarB μ) (sklarSpace κ) ∧ (sklarSpace κ).map (sklarB μ) = 𝕌 ∧
    (sklarSpace κ).map (fun ω =>
      (distribTransform ((sklarSpace κ).map (sklarX μ)) (sklarX μ ω) (sklarA μ ω),
       distribTransform ((sklarSpace κ).map (sklarY μ)) (sklarY μ ω) (sklarB μ ω))) = κ := by
  have := isProbabilityMeasure_unif_sklar
  set P := sklarSpace κ with hP
  set ν₁ := μ.map Prod.fst with hν₁
  set ν₂ := μ.map Prod.snd with hν₂
  have hXA : P.map (fun ω => (sklarX μ ω, sklarA μ ω)) = ν₁.prod 𝕌 :=
    map_sklarQuantile_sklarRandomizer_sklarSpace ν₁ (f := fun ω => ω.1.1)
      (g := fun ω => ω.2.1) (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd) (map_fst_fst_sklarSpace hκ₁)
  have hYB : P.map (fun ω => (sklarY μ ω, sklarB μ ω)) = ν₂.prod 𝕌 :=
    map_sklarQuantile_sklarRandomizer_sklarSpace ν₂ (f := fun ω => ω.1.2)
      (g := fun ω => ω.2.2) (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd) (map_snd_snd_sklarSpace hκ₂)
  have hXAm := (measurable_sklarX μ).prodMk (measurable_sklarA μ)
  have hYBm := (measurable_sklarY μ).prodMk (measurable_sklarB μ)
  have hX : P.map (sklarX μ) = ν₁ := by
    have h := congrArg (Measure.map Prod.fst) hXA
    rw [Measure.map_map measurable_fst hXAm, Measure.map_fst_prod, measure_univ,
      one_smul] at h
    exact h
  have hA : P.map (sklarA μ) = 𝕌 := by
    have h := congrArg (Measure.map Prod.snd) hXA
    rw [Measure.map_map measurable_snd hXAm, Measure.map_snd_prod, measure_univ,
      one_smul] at h
    exact h
  have hY : P.map (sklarY μ) = ν₂ := by
    have h := congrArg (Measure.map Prod.fst) hYB
    rw [Measure.map_map measurable_fst hYBm, Measure.map_fst_prod, measure_univ,
      one_smul] at h
    exact h
  have hB : P.map (sklarB μ) = 𝕌 := by
    have h := congrArg (Measure.map Prod.snd) hYB
    rw [Measure.map_map measurable_snd hYBm, Measure.map_snd_prod, measure_univ,
      one_smul] at h
    exact h
  have hκIoo := ae_mem_Ioo_prod_of_map_eq hκ₁ hκ₂
  refine ⟨?_, ?_, hA, ?_, hB, ?_⟩
  · have hm : Measurable fun z : ℝ × ℝ => (sklarQuantile ν₁ z.1, sklarQuantile ν₂ z.2) :=
      ((measurable_sklarQuantile ν₁).comp measurable_fst).prodMk
        ((measurable_sklarQuantile ν₂).comp measurable_snd)
    rw [show (fun ω => (sklarX μ ω, sklarY μ ω)) =
        (fun z : ℝ × ℝ => (sklarQuantile ν₁ z.1, sklarQuantile ν₂ z.2)) ∘ Prod.fst from rfl,
      ← Measure.map_map hm measurable_fst, map_fst_sklarSpace]
    refine ext_of_Iic_prod_Iic fun x y => ?_
    rw [Measure.map_apply hm (measurableSet_Iic.prod measurableSet_Iic),
      ← ofReal_measureReal (μ := μ), hH x y, ofReal_measureReal]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hκIoo] with z hz
    simp only [mem_preimage, mem_prod, mem_Iic]
    rw [sklarQuantile_le_iff ν₁ hz.1, sklarQuantile_le_iff ν₂ hz.2]
  · refine (indepFun_iff_map_prod_eq_prod_map_map (measurable_sklarX μ).aemeasurable
      (measurable_sklarA μ).aemeasurable).2 ?_
    rw [hXA, hX, hA]
  · refine (indepFun_iff_map_prod_eq_prod_map_map (measurable_sklarY μ).aemeasurable
      (measurable_sklarB μ).aemeasurable).2 ?_
    rw [hYB, hY, hB]
  · rw [hX, hY]
    have h : (fun ω => (distribTransform ν₁ (sklarX μ ω) (sklarA μ ω),
        distribTransform ν₂ (sklarY μ ω) (sklarB μ ω))) =ᵐ[P] Prod.fst := by
      filter_upwards [ae_mem_Ioo_sklarSpace hκ₁ hκ₂] with ω hω
      exact Prod.ext (distribTransform_sklarRandomizer ν₁ hω.1 _)
        (distribTransform_sklarRandomizer ν₂ hω.2 _)
    rw [Measure.map_congr h, map_fst_sklarSpace]

/-- **Problem 3.10.13 (ii)** (p. 547): every copula of `H` arises as in Problem 3.10.13 (i).
If `κ` is a law on `ℝ²` with uniform marginals on `[0, 1]` whose distribution function `C`
satisfies `H = C(F, G)` for the distribution function `H` of `μ` with marginals `F`, `G`, then
there are a probability space and random variables `X`, `Y`, `A`, `B` with `(X, Y) ∼ μ`, `A`
independent of `X` and uniform, `B` independent of `Y` and uniform (that is, `A` given `X` and `B`
given `Y` are uniform), such that `(F(X−) + A F{X}, G(Y−) + B G{Y}) ∼ κ`. -/
theorem exists_distribTransform_map_eq (hκ₁ : κ.map Prod.fst = 𝕌)
    (hκ₂ : κ.map Prod.snd = 𝕌)
    (hH : ∀ x y, μ.real (Iic x ×ˢ Iic y) =
      κ.real (Iic (cdf (μ.map Prod.fst) x) ×ˢ Iic (cdf (μ.map Prod.snd) y))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y A B : Ω → ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧ Measurable A ∧ Measurable B ∧
      P.map (fun ω => (X ω, Y ω)) = μ ∧
      IndepFun X A P ∧ P.map A = 𝕌 ∧ IndepFun Y B P ∧ P.map B = 𝕌 ∧
      P.map (fun ω => (distribTransform (P.map X) (X ω) (A ω),
        distribTransform (P.map Y) (Y ω) (B ω))) = κ :=
  ⟨_, inferInstance, sklarSpace κ, sklarX μ, sklarY μ, sklarA μ, sklarB μ, inferInstance,
    measurable_sklarX μ, measurable_sklarY μ, measurable_sklarA μ, measurable_sklarB μ,
    sklarSpace_spec hκ₁ hκ₂ hH⟩

end ConverseMain

/-! ### Non-vacuity: a law with atoms and its comonotone copula -/

section Example

/-- The comonotone copula `M(u, v) = min(u, v)`: the law of `(U, U)` for `U` uniform. -/
noncomputable def comonotoneCopula : Measure (ℝ × ℝ) := Measure.map (fun u : ℝ => (u, u)) 𝕌

theorem measurable_diag_real : Measurable fun u : ℝ => (u, u) :=
  measurable_id.prodMk measurable_id

instance : IsProbabilityMeasure comonotoneCopula := by
  have := isProbabilityMeasure_unif_sklar
  unfold comonotoneCopula; infer_instance

theorem map_fst_comonotoneCopula : comonotoneCopula.map Prod.fst = 𝕌 := by
  rw [comonotoneCopula, Measure.map_map measurable_fst measurable_diag_real]
  exact Measure.map_id

theorem map_snd_comonotoneCopula : comonotoneCopula.map Prod.snd = 𝕌 := by
  rw [comonotoneCopula, Measure.map_map measurable_snd measurable_diag_real]
  exact Measure.map_id

/-- `M(a, b) = (min(a, b, 1))⁺`. -/
theorem comonotoneCopula_real (a b : ℝ) :
    comonotoneCopula.real (Iic a ×ˢ Iic b) = max (min (min a b) 1) 0 := by
  rw [measureReal_def, comonotoneCopula,
    Measure.map_apply measurable_diag_real (measurableSet_Iic.prod measurableSet_Iic),
    show (fun u : ℝ => (u, u)) ⁻¹' (Iic a ×ˢ Iic b) = Iic (min a b) by
      ext u; simp,
    volume_restrict_Icc_zero_one_Iic, ENNReal.toReal_ofReal']

/-- The law of `(Z, Z)`, `Z` uniform on `{0, 1}`, has the comonotone copula: `H = M(F, G)`,
although `F` and `G` jump. -/
theorem halfDiracDiag_real_eq_comonotoneCopula (x y : ℝ) :
    halfDiracDiag.real (Iic x ×ˢ Iic y) = comonotoneCopula.real
      (Iic (cdf (halfDiracDiag.map Prod.fst) x) ×ˢ Iic (cdf (halfDiracDiag.map Prod.snd) y)) := by
  rw [halfDiracDiag_real, comonotoneCopula_real, cdf_halfDiracDiag_fst, cdf_halfDiracDiag_snd]
  simp only [mem_prod, mem_Iic]
  by_cases h0x : (0 : ℝ) ≤ x <;> by_cases h1x : (1 : ℝ) ≤ x <;>
    by_cases h0y : (0 : ℝ) ≤ y <;> by_cases h1y : (1 : ℝ) ≤ y <;>
    first
    | (exfalso; linarith)
    | (simp [h0x, h1x, h0y, h1y]; norm_num)
    | simp [h0x, h1x, h0y, h1y]

/-- Non-vacuity of Problem 3.10.13 (ii) with atoms: for `(X, Y) = (Z, Z)`, `Z` uniform on
`{0, 1}`, and the comonotone copula `M(u, v) = min(u, v)` (one of the many copulas of this `H`),
the construction produces `(X, Y) ∼ H`, uniform randomizers independent of `X` and of `Y`, and
`(F(X−) + A F{X}, G(Y−) + B G{Y}) ∼ M`. This law is purely atomic, so only the branch
`F{X} > 0` of `sklarRandomizer` is used here; the branch `A = A'` (for `F{X} = 0`) is not
exercised by this example (it is covered by the general proofs). -/
example :
    (sklarSpace comonotoneCopula).map
        (fun ω => (sklarX halfDiracDiag ω, sklarY halfDiracDiag ω)) = halfDiracDiag ∧
    IndepFun (sklarX halfDiracDiag) (sklarA halfDiracDiag) (sklarSpace comonotoneCopula) ∧
    (sklarSpace comonotoneCopula).map (sklarA halfDiracDiag) = 𝕌 ∧
    IndepFun (sklarY halfDiracDiag) (sklarB halfDiracDiag) (sklarSpace comonotoneCopula) ∧
    (sklarSpace comonotoneCopula).map (sklarB halfDiracDiag) = 𝕌 ∧
    (sklarSpace comonotoneCopula).map (fun ω =>
      (distribTransform ((sklarSpace comonotoneCopula).map (sklarX halfDiracDiag))
          (sklarX halfDiracDiag ω) (sklarA halfDiracDiag ω),
        distribTransform ((sklarSpace comonotoneCopula).map (sklarY halfDiracDiag))
          (sklarY halfDiracDiag ω) (sklarB halfDiracDiag ω))) = comonotoneCopula :=
  sklarSpace_spec map_fst_comonotoneCopula map_snd_comonotoneCopula
    halfDiracDiag_real_eq_comonotoneCopula

end Example
end EmpiricalProcess
