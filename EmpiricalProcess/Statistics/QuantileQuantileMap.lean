/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuantileMap
import EmpiricalProcess.Statistics.CompositionPairMap

/-!
# The quantile–quantile map (Problem 3.10.4)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Problem 3.10.4 (p. 545): the quantile–quantile transformation `φ(F, G) = F ∘ G⁻¹` is claimed to
be Hadamard differentiable tangentially to `D[a, b] × C[a, b]` as a map `D(ℝ̄)² → D[a, b]`.

## Encoding

Functions on `ℝ` are elements of `ℓ^∞(ℝ)` (`LInf ℝ`); the levels form an arbitrary set `T ⊆ ℝ`
(the book: `[a, b]`), and `qqMap T (F, G) = (p ↦ F(G⁻¹(p)))` in `ℓ^∞(T)`, with the
left-continuous inverse `G⁻¹(p) = inf {x : G(x) ≥ p}` (`genInvLInf`). The perturbation of `F` is
the first coordinate, that of `G` the second.

## Main declarations

* `hadamardDiff_qqMap` — **Problem 3.10.4, corrected**: if `G` has the uniform expansion
  `G(x) = p + a_p(x − ξ_p) + o(|x − ξ_p|)` with `a_p ≥ a₀ > 0` and left separation (the
  hypotheses of `hadamardDiff_genInvLInf`, Lemma 3.10.21), and `F` is Fréchet differentiable
  uniformly along the quantiles `G⁻¹(T)` (the hypothesis of Lemma 3.10.28), then `qqMap T` is
  Hadamard differentiable at `(F, G)` tangentially to `UC(ℝ) × {β continuous at ξ(T), uniformly}`,
  with derivative `(α, β) ↦ α ∘ G⁻¹ − F'(G⁻¹)(β(ξ)/a)`. Proof: the chain rule (Lemma 3.10.3) for
  `(F, G) ↦ (G⁻¹, F) ↦ F ∘ G⁻¹` with Lemmas 3.10.21 and 3.10.28.
* `not_hadamardDiff_qqMap` — **book error**: the tangent set `D[a, b] × C[a, b]` is too large.
  For `F = G` the uniform distribution function on `[0, 1]`, the càdlàg direction
  `α = 2(1 − x) 1{1/2 ≤ x < 1}` for `F` and the continuous direction
  `β = 2 min(x, 1 − x) 1{0 ≤ x ≤ 1}` for `G`, the difference quotients at the level `1/2` converge
  along `t ↓ 0` to `1` in direction `(α, 0)`, to `−1` in direction `(0, β)` and to `−1` (not
  `0`) in direction `(α, β)`; so `φ` is not Hadamard differentiable at `(F, G)` tangentially to
  any set containing these three directions, for any domain containing the perturbed pairs
  `(F, G) + t(·, ·)`, `0 < t < 1/4`. These perturbed pairs are pairs of distribution functions
  (`dfPair_add_smul`), so the failure persists for the domain of distribution functions. The
  quotient in direction `(α, β)` sees the left limit `α(1/2−) = 0`, not `α(1/2) = 1`.

## Deviations

* Problem 3.10.4 has no hypotheses on `F`, `G`; the corrected form uses those of Lemmas 3.10.21
  and 3.10.28 (the book's application, empirical distribution functions of samples from
  continuous `F`, `G` with positive densities, has `α`, `β` continuous). The tangent set for the
  perturbation of `F` is `UC(ℝ)` (uniformly continuous bounded functions), as in Lemma 3.10.28.
* The limit distribution of `𝔽_m ∘ 𝔾_n⁻¹` mentioned in the problem is not formalized.
-/

namespace EmpiricalProcess

open Filter Topology Set Metric

/-- **The quantile–quantile map** `(F, G) ↦ F ∘ G⁻¹` on levels `T`, as a map
`ℓ^∞(ℝ) × ℓ^∞(ℝ) → ℓ^∞(T)` (Problem 3.10.4, p. 545). -/
noncomputable def qqMap (T : Set ℝ) (p : LInf ℝ × LInf ℝ) : LInf T :=
  compPairMap ((genInvLInf T p.2 : LInfV T ℝ), (p.1 : LInfV ℝ ℝ))

theorem qqMap_apply (T : Set ℝ) (p : LInf ℝ × LInf ℝ) (x : T) :
    qqMap T p x = p.1 (genInvLInf T p.2 x) := rfl

/-- The inner map `(F, G) ↦ (G⁻¹, F)`. -/
noncomputable def qqInner (T : Set ℝ) (p : LInf ℝ × LInf ℝ) : LInfV T ℝ × LInfV ℝ ℝ :=
  (genInvLInf T p.2, p.1)

/-- The derivative of the inner map, `(α, β) ↦ (−β(ξ)/a, α)`. -/
noncomputable def qqInnerDeriv (T : Set ℝ) (ξ a : ℝ → ℝ) (h : LInf ℝ × LInf ℝ) :
    LInfV T ℝ × LInfV ℝ ℝ :=
  (genInvDeriv T ξ a h.2, h.1)

section Positive

variable {T : Set ℝ} {ξ a : ℝ → ℝ} {a₀ : ℝ} {F G : LInf ℝ}

/-- The inner map `(F, G) ↦ (G⁻¹, F)` is Hadamard differentiable tangentially to
`UC(ℝ) × {β : continuous at ξ(T), uniformly}` under the hypotheses of Lemma 3.10.21 on `G`. -/
theorem hadamardDiff_qqInner (ha₀ : 0 < a₀) (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |G x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ p ∈ T, ∀ x, x ≤ ξ p - ε → G x + c ≤ p) :
    HadamardDiff (qqInner T) univ (F, G)
      (ucLInfV ℝ ℝ ×ˢ (unifContAtSubmodule (ξ '' T) : Set (LInf ℝ))) (qqInnerDeriv T ξ a) := by
  have hG := hadamardDiff_genInvLInf (A := G) ha₀ ha hexp hsep
  refine ⟨?_, ⟨fun x hx y hy => ?_, fun c x hx => ?_⟩, fun t h h₀ h₀D ht ht0 hh _ => ?_⟩
  · exact ((continuous_genInvDeriv ha₀ ha).comp continuous_snd).continuousOn.prodMk
      continuous_fst.continuousOn
  · simp only [qqInnerDeriv, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    rw [isLinearOn_genInvDeriv ha₀ ha univ |>.1 _ (mem_univ _) _ (mem_univ _)]
  · simp only [qqInnerDeriv, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
    rw [isLinearOn_genInvDeriv ha₀ ha univ |>.2 _ _ (mem_univ _)]
  · have h1 := hG.tendsto t (fun n => (h n).2) h₀.2 h₀D.2 ht ht0
      ((continuous_snd.tendsto _).comp hh) (fun _ => mem_univ _)
    have h2 : Tendsto (fun n => (t n)⁻¹ • ((F + t n • (h n).1) - F)) atTop (𝓝 h₀.1) := by
      refine ((continuous_fst.tendsto _).comp hh).congr fun n => ?_
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht n), one_smul]
      rfl
    refine (h1.prodMk_nhds h2).congr fun n => ?_
    simp only [qqInner, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.mk_sub_mk,
      Prod.smul_mk]

/-- **Problem 3.10.4, corrected** (van der Vaart and Wellner (2023), p. 545): under the uniform
expansion and left separation of `G` at the quantiles `ξ_p`, `p ∈ T` (Lemma 3.10.21), and uniform
Fréchet differentiability of `F` along `G⁻¹(T)` with derivatives `F'` (Lemma 3.10.28), the
quantile–quantile map `(F, G) ↦ F ∘ G⁻¹` is Hadamard differentiable at `(F, G)` tangentially to
`UC(ℝ) × {β : uniformly continuous at ξ(T)}`, with derivative
`(α, β) ↦ (p ↦ α(G⁻¹(p)) + F'(G⁻¹(p))(−β(ξ_p)/a_p))`. -/
theorem hadamardDiff_qqMap {F' : ℝ → ℝ →L[ℝ] ℝ} (ha₀ : 0 < a₀) (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |G x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ p ∈ T, ∀ x, x ≤ ξ p - ε → G x + c ≤ p)
    (hF : ∀ ε > 0, ∃ δ > 0, ∀ (x : T) (k : ℝ), ‖k‖ < δ →
      ‖F (genInvLInf T G x + k) - F (genInvLInf T G x) - F' (genInvLInf T G x) k‖ ≤ ε * ‖k‖) :
    HadamardDiff (qqMap T) univ (F, G)
      (ucLInfV ℝ ℝ ×ˢ (unifContAtSubmodule (ξ '' T) : Set (LInf ℝ)))
      (compPairDeriv (genInvLInf T G) F' ∘ qqInnerDeriv T ξ a) := by
  have hin := hadamardDiff_qqInner (F := F) ha₀ ha hexp hsep
  have hout := hadamardDiff_compPairMap (A := (genInvLInf T G : LInfV T ℝ)) (B := F) (B' := F') hF
  refine HadamardDiff.comp (hout.mono ?_) hin (mapsTo_univ _ _)
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨mem_univ _, hh.1⟩

end Positive

section Counterexample

/-- The uniform distribution function `U(x) = max(0, min(x, 1))` on `[0, 1]`. -/
noncomputable def unifCdfFun (x : ℝ) : ℝ := max 0 (min x 1)

/-- The càdlàg direction `α(x) = 2(1 − U(x)) 1{1/2 ≤ x}`, with a jump at `1/2`. -/
noncomputable def qqJumpFun (x : ℝ) : ℝ := if 1 / 2 ≤ x then 2 * (1 - unifCdfFun x) else 0

/-- The continuous direction `β(x) = 2 min(U(x), 1 − U(x))`. -/
noncomputable def qqTentFun (x : ℝ) : ℝ := 2 * min (unifCdfFun x) (1 - unifCdfFun x)

theorem unifCdfFun_mem (x : ℝ) : 0 ≤ unifCdfFun x ∧ unifCdfFun x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem monotone_unifCdfFun : Monotone unifCdfFun := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem abs_unifCdfFun_le (x : ℝ) : |unifCdfFun x| ≤ 1 := by
  rw [abs_of_nonneg (unifCdfFun_mem x).1]; exact (unifCdfFun_mem x).2

theorem abs_qqJumpFun_le (x : ℝ) : |qqJumpFun x| ≤ 2 := by
  have := unifCdfFun_mem x
  unfold qqJumpFun
  split_ifs
  · rw [abs_le]; constructor <;> nlinarith
  · simp

theorem abs_qqTentFun_le (x : ℝ) : |qqTentFun x| ≤ 2 := by
  have := unifCdfFun_mem x
  unfold qqTentFun
  rw [abs_le]
  constructor
  · have : 0 ≤ min (unifCdfFun x) (1 - unifCdfFun x) := le_min this.1 (by linarith)
    linarith
  · have := min_le_left (unifCdfFun x) (1 - unifCdfFun x)
    linarith

/-- `U`, `α`, `β` as elements of `ℓ^∞(ℝ)`. -/
noncomputable def unifCdfLInf : LInf ℝ := linfOfFun unifCdfFun
noncomputable def qqJumpLInf : LInf ℝ := linfOfFun qqJumpFun
noncomputable def qqTentLInf : LInf ℝ := linfOfFun qqTentFun

theorem unifCdfLInf_apply (x : ℝ) : unifCdfLInf x = unifCdfFun x :=
  linfOfFun_apply abs_unifCdfFun_le x
theorem qqJumpLInf_apply (x : ℝ) : qqJumpLInf x = qqJumpFun x :=
  linfOfFun_apply abs_qqJumpFun_le x
theorem qqTentLInf_apply (x : ℝ) : qqTentLInf x = qqTentFun x :=
  linfOfFun_apply abs_qqTentFun_le x

/-- The single level `1/2`. -/
noncomputable abbrev qqHalf : Set ℝ := {1 / 2}

/-- The point `1/2` of `qqHalf`. -/
noncomputable def qqHalfPt : qqHalf := ⟨1 / 2, rfl⟩

theorem qqMap_half_apply (p : LInf ℝ × LInf ℝ) :
    qqMap qqHalf p qqHalfPt = p.1 (genInv p.2 (1 / 2)) := by
  rw [qqMap_apply, genInvLInf, linfOfFun_apply (M := |genInv p.2 (1 / 2)|)]
  · rfl
  · rintro ⟨q, hq⟩
    simp only [mem_singleton_iff] at hq
    subst hq
    exact le_rfl

/-- The generalized inverse of `U + t β` at `1/2`, for `0 ≤ t`: `1/(2(1 + 2t))`. -/
theorem genInv_unif_add_tent {t : ℝ} (ht : 0 ≤ t) :
    genInv (fun x => unifCdfFun x + t * qqTentFun x) (1 / 2) = 1 / (2 * (1 + 2 * t)) := by
  have hpos : 0 < 1 + 2 * t := by linarith
  set ξ := 1 / (2 * (1 + 2 * t)) with hξ
  have hξ0 : 0 < ξ := by positivity
  have hξ1 : ξ ≤ 1 / 2 := by
    rw [hξ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hval : ∀ x, 0 ≤ x → x ≤ 1 / 2 → unifCdfFun x + t * qqTentFun x = (1 + 2 * t) * x := by
    intro x hx0 hx1
    have hU : unifCdfFun x = x := by
      unfold unifCdfFun; rw [min_eq_left (by linarith), max_eq_right hx0]
    unfold qqTentFun
    rw [hU, min_eq_left (by linarith)]
    ring
  refine genInv_eq_of ?_ fun x hx => ?_
  · rw [hval ξ hξ0.le hξ1, hξ]
    field_simp
    norm_num
  · by_cases hx0 : 0 ≤ x
    · rw [hval x hx0 (by linarith)]
      calc (1 + 2 * t) * x < (1 + 2 * t) * ξ := by gcongr
        _ = 1 / 2 := by rw [hξ]; field_simp
    · push Not at hx0
      have hU : unifCdfFun x = 0 := by
        unfold unifCdfFun; rw [max_eq_left (by linarith [min_le_left x 1])]
      unfold qqTentFun
      rw [hU]
      norm_num

theorem genInv_unif : genInv unifCdfFun (1 / 2) = 1 / 2 := by
  have := genInv_unif_add_tent (le_refl 0)
  simp only [zero_mul, add_zero] at this
  convert this using 2
  norm_num

/-- The quotient in direction `(a • α, b • β)` (`a, b ∈ {0, 1}`) at level `1/2`. -/
theorem qqMap_half_add_smul (a b t : ℝ) :
    qqMap qqHalf ((unifCdfLInf, unifCdfLInf) + t • (a • qqJumpLInf, b • qqTentLInf)) qqHalfPt =
      unifCdfFun (genInv (fun x => unifCdfFun x + t * (b * qqTentFun x)) (1 / 2)) +
        t * (a * qqJumpFun (genInv (fun x => unifCdfFun x + t * (b * qqTentFun x)) (1 / 2))) := by
  rw [qqMap_half_apply]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk]
  have e2 : ⇑(unifCdfLInf + t • b • qqTentLInf) =
      fun x => unifCdfFun x + t * (b * qqTentFun x) := by
    funext x
    rw [linf_add_smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, unifCdfLInf_apply,
      qqTentLInf_apply]
  rw [e2, linf_add_smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, unifCdfLInf_apply,
    qqJumpLInf_apply]

theorem tendsto_qq_seq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 5)) atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := this.comp (tendsto_add_atTop_nat 4)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
  ring_nf

theorem qq_seq_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 5) := by positivity

theorem qq_seq_lt (n : ℕ) : 1 / ((n : ℝ) + 5) < 1 / 4 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- **Book error in Problem 3.10.4** (van der Vaart and Wellner (2023), p. 545): the quantile–
quantile map is not Hadamard differentiable at `(U, U)` (`U` the uniform distribution function)
tangentially to any set `D₀` containing `(α, 0)`, `(0, β)` and `(α, β)`, with `α` the càdlàg
direction `qqJumpFun` (jump at `1/2`) and `β` the continuous direction `qqTentFun`, for any domain
`Dφ` containing the perturbed pairs `(U, U) + t h`, `0 < t < 1/4`, `h` among these directions.
Along `t ↓ 0` the difference quotients at level `1/2` tend to `1`, `−1` and `−1`, which
contradicts linearity of the derivative. The book's tangent set `D[a, b] × C[a, b]` contains such
directions. Stated for the single level set `T = {1/2}`; for any `T ∋ 1/2` the same argument
applies to the coordinate at `1/2` (that generalization is not formalized). -/
theorem not_hadamardDiff_qqMap {Dφ D₀ : Set (LInf ℝ × LInf ℝ)}
    (hD₀ : (qqJumpLInf, (0 : LInf ℝ)) ∈ D₀ ∧ ((0 : LInf ℝ), qqTentLInf) ∈ D₀ ∧
      (qqJumpLInf, qqTentLInf) ∈ D₀)
    (hDφ : ∀ t : ℝ, 0 < t → t < 1 / 4 → ∀ a b : ℝ, a ∈ ({0, 1} : Set ℝ) →
      b ∈ ({0, 1} : Set ℝ) →
        (unifCdfLInf, unifCdfLInf) + t • (a • qqJumpLInf, b • qqTentLInf) ∈ Dφ)
    (φ' : LInf ℝ × LInf ℝ → LInf qqHalf) :
    ¬ HadamardDiff (qqMap qqHalf) Dφ (unifCdfLInf, unifCdfLInf) D₀ φ' := by
  intro hφ
  -- the limit of the quotients in direction `(a • α, b • β)` at the level `1/2`
  have key : ∀ a b : ℝ, a ∈ ({0, 1} : Set ℝ) → b ∈ ({0, 1} : Set ℝ) →
      (a • qqJumpLInf, b • qqTentLInf) ∈ D₀ →
      Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 5))⁻¹ *
        (qqMap qqHalf ((unifCdfLInf, unifCdfLInf) +
          (1 / ((n : ℝ) + 5)) • (a • qqJumpLInf, b • qqTentLInf)) qqHalfPt -
          qqMap qqHalf (unifCdfLInf, unifCdfLInf) qqHalfPt)) atTop
        (𝓝 (φ' (a • qqJumpLInf, b • qqTentLInf) qqHalfPt)) := by
    intro a b ha hb hmem
    have := hφ.tendsto (fun n : ℕ => 1 / ((n : ℝ) + 5))
      (fun _ => (a • qqJumpLInf, b • qqTentLInf)) _ hmem (fun n => (qq_seq_pos n).ne')
      tendsto_qq_seq tendsto_const_nhds
      (fun n => hDφ _ (qq_seq_pos n) (qq_seq_lt n) a b ha hb)
    have h2 := tendsto_apply_of_tendsto_linf this qqHalfPt
    refine h2.congr fun n => ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sub, Pi.sub_apply]
  have hbase : qqMap qqHalf (unifCdfLInf, unifCdfLInf) qqHalfPt = 1 / 2 := by
    rw [qqMap_half_apply]
    simp only
    have e : ⇑unifCdfLInf = unifCdfFun := funext unifCdfLInf_apply
    rw [e, genInv_unif]
    unfold unifCdfFun
    norm_num
  -- the three values
  have hJ := key 1 0 (by simp) (by simp) (by simpa using hD₀.1)
  have hT := key 0 1 (by simp) (by simp) (by simpa using hD₀.2.1)
  have hJT := key 1 1 (by simp) (by simp) (by simpa using hD₀.2.2)
  have vJ : ∀ n : ℕ, (1 / ((n : ℝ) + 5))⁻¹ * (qqMap qqHalf ((unifCdfLInf, unifCdfLInf) +
      (1 / ((n : ℝ) + 5)) • ((1 : ℝ) • qqJumpLInf, (0 : ℝ) • qqTentLInf)) qqHalfPt -
      qqMap qqHalf (unifCdfLInf, unifCdfLInf) qqHalfPt) = 1 := by
    intro n
    have ht := qq_seq_pos n
    rw [qqMap_half_add_smul, hbase]
    simp only [zero_mul, mul_zero, add_zero, one_mul]
    rw [genInv_unif]
    simp only [qqJumpFun, unifCdfFun]
    norm_num
    field_simp
  have vT : ∀ n : ℕ, (1 / ((n : ℝ) + 5))⁻¹ * (qqMap qqHalf ((unifCdfLInf, unifCdfLInf) +
      (1 / ((n : ℝ) + 5)) • ((0 : ℝ) • qqJumpLInf, (1 : ℝ) • qqTentLInf)) qqHalfPt -
      qqMap qqHalf (unifCdfLInf, unifCdfLInf) qqHalfPt) =
        -1 / (1 + 2 * (1 / ((n : ℝ) + 5))) := by
    intro n
    have ht := qq_seq_pos n
    rw [qqMap_half_add_smul, hbase]
    simp only [zero_mul, mul_zero, add_zero, one_mul]
    rw [genInv_unif_add_tent ht.le]
    have h0 : 0 ≤ 1 / (2 * (1 + 2 * (1 / ((n : ℝ) + 5)))) := by positivity
    have h1 : 1 / (2 * (1 + 2 * (1 / ((n : ℝ) + 5)))) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 0 < 1 / ((n : ℝ) + 5) := ht
      linarith
    simp only [unifCdfFun]
    rw [min_eq_left h1, max_eq_right h0]
    field_simp
    ring
  have vJT : ∀ n : ℕ, (1 / ((n : ℝ) + 5))⁻¹ * (qqMap qqHalf ((unifCdfLInf, unifCdfLInf) +
      (1 / ((n : ℝ) + 5)) • ((1 : ℝ) • qqJumpLInf, (1 : ℝ) • qqTentLInf)) qqHalfPt -
      qqMap qqHalf (unifCdfLInf, unifCdfLInf) qqHalfPt) =
        -1 / (1 + 2 * (1 / ((n : ℝ) + 5))) := by
    intro n
    have ht := qq_seq_pos n
    rw [qqMap_half_add_smul, hbase]
    simp only [one_mul]
    rw [genInv_unif_add_tent ht.le]
    have h0 : 0 ≤ 1 / (2 * (1 + 2 * (1 / ((n : ℝ) + 5)))) := by positivity
    have h1 : 1 / (2 * (1 + 2 * (1 / ((n : ℝ) + 5)))) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 0 < 1 / ((n : ℝ) + 5) := ht
      linarith
    have hlt : ¬ (1 / 2 ≤ 1 / (2 * (1 + 2 * (1 / ((n : ℝ) + 5))))) := by
      rw [not_le, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : 0 < 1 / ((n : ℝ) + 5) := ht
      linarith
    simp only [qqJumpFun, hlt, ↓reduceIte, mul_zero, add_zero, unifCdfFun]
    rw [min_eq_left h1, max_eq_right h0]
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => -1 / (1 + 2 * (1 / ((n : ℝ) + 5)))) atTop (𝓝 (-1)) := by
    have := ((tendsto_qq_seq.const_mul 2).const_add 1)
    have h := this.inv₀ (by norm_num)
    simp only [mul_zero, add_zero, inv_one] at h
    have h' := h.const_mul (-1)
    simp only [mul_one] at h'
    refine h'.congr fun n => ?_
    ring
  have eJ : φ' (qqJumpLInf, 0) qqHalfPt = 1 := by
    have := hJ.congr vJ
    simp only [one_smul, zero_smul] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have eT : φ' (0, qqTentLInf) qqHalfPt = -1 := by
    have := hT.congr vT
    simp only [one_smul, zero_smul] at this
    exact tendsto_nhds_unique this hlim
  have eJT : φ' (qqJumpLInf, qqTentLInf) qqHalfPt = -1 := by
    have := hJT.congr vJT
    simp only [one_smul] at this
    exact tendsto_nhds_unique this hlim
  have hadd := hφ.isLinearOn.1 _ hD₀.1 _ hD₀.2.1
  simp only [Prod.mk_add_mk, add_zero, zero_add] at hadd
  have := congrArg (fun z : LInf qqHalf => z qqHalfPt) hadd
  simp only [FunLike.coe_add, Pi.add_apply, eJ, eT, eJT] at this
  norm_num at this

/-- The perturbed pairs of `not_hadamardDiff_qqMap` are pairs of distribution functions on
`[0, 1]`: nondecreasing, with values in `[0, 1]`, for `0 ≤ t ≤ 1/2` and `a, b ∈ [0, 1]`. -/
theorem dfPair_add_smul {t a b : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (Monotone fun x => unifCdfFun x + t * (a * qqJumpFun x)) ∧
      (∀ x, 0 ≤ unifCdfFun x + t * (a * qqJumpFun x) ∧
        unifCdfFun x + t * (a * qqJumpFun x) ≤ 1) ∧
      (Monotone fun x => unifCdfFun x + t * (b * qqTentFun x)) ∧
      (∀ x, 0 ≤ unifCdfFun x + t * (b * qqTentFun x) ∧
        unifCdfFun x + t * (b * qqTentFun x) ≤ 1) := by
  have hta : 0 ≤ t * a := mul_nonneg ht0 ha0
  have hta1 : t * a ≤ 1 / 2 := by nlinarith
  have htb : 0 ≤ t * b := mul_nonneg ht0 hb0
  have htb1 : t * b ≤ 1 / 2 := by nlinarith
  have hU2 : ∀ x, 1 / 2 ≤ x → 1 / 2 ≤ unifCdfFun x := fun x hx => by
    unfold unifCdfFun
    exact le_max_of_le_right (le_min hx (by norm_num))
  have hU3 : ∀ x, x < 1 / 2 → unifCdfFun x ≤ 1 / 2 := fun x hx => by
    unfold unifCdfFun
    exact max_le (by norm_num) ((min_le_left _ _).trans hx.le)
  refine ⟨fun x y hxy => ?_, fun x => ?_, fun x y hxy => ?_, fun x => ?_⟩
  · have hm := monotone_unifCdfFun hxy
    have hx := unifCdfFun_mem x
    have hy := unifCdfFun_mem y
    simp only [qqJumpFun]
    by_cases hx2 : 1 / 2 ≤ x
    · have hy2 : 1 / 2 ≤ y := hx2.trans hxy
      simp only [hx2, hy2, ↓reduceIte]
      nlinarith
    · simp only [hx2, ↓reduceIte]
      by_cases hy2 : 1 / 2 ≤ y
      · simp only [hy2, ↓reduceIte]
        have := hU3 x (not_le.1 hx2)
        have := hU2 y hy2
        nlinarith
      · simp only [hy2, ↓reduceIte]
        linarith
  · have hx := unifCdfFun_mem x
    simp only [qqJumpFun]
    split_ifs with hx2
    · constructor <;> nlinarith
    · simp only [mul_zero, add_zero]; exact hx
  · have hm := monotone_unifCdfFun hxy
    have hx := unifCdfFun_mem x
    have hy := unifCdfFun_mem y
    simp only [qqTentFun]
    -- `u ↦ u + 2tb min(u, 1 − u)` is the minimum of two nondecreasing affine maps
    have e : ∀ u : ℝ, u + t * (b * (2 * min u (1 - u))) =
        min ((1 + 2 * (t * b)) * u) ((1 - 2 * (t * b)) * u + 2 * (t * b)) := by
      intro u
      rcases le_total u (1 - u) with h | h
      · rw [min_eq_left h, min_eq_left (by nlinarith)]; ring
      · rw [min_eq_right h, min_eq_right (by nlinarith)]; ring
    rw [e, e]
    exact min_le_min (by nlinarith) (by nlinarith)
  · have hx := unifCdfFun_mem x
    simp only [qqTentFun]
    have h1 : 0 ≤ min (unifCdfFun x) (1 - unifCdfFun x) := le_min hx.1 (by linarith)
    have h2 := min_le_left (unifCdfFun x) (1 - unifCdfFun x)
    have h3 := min_le_right (unifCdfFun x) (1 - unifCdfFun x)
    constructor
    · nlinarith
    · nlinarith

theorem genInvLInf_half_unifCdfLInf (x : qqHalf) : genInvLInf qqHalf unifCdfLInf x = 1 / 2 := by
  have e : ⇑unifCdfLInf = unifCdfFun := funext unifCdfLInf_apply
  obtain ⟨q, hq⟩ := x
  simp only [mem_singleton_iff] at hq
  subst hq
  rw [genInvLInf, linfOfFun_apply (M := 1 / 2)]
  · show genInv unifCdfLInf (1 / 2) = 1 / 2
    rw [e, genInv_unif]
  · rintro ⟨q, hq⟩
    simp only [mem_singleton_iff] at hq
    subst hq
    show |genInv unifCdfLInf (1 / 2)| ≤ 1 / 2
    rw [e, genInv_unif, abs_of_pos (by norm_num)]

theorem unifCdfFun_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : unifCdfFun x = x := by
  unfold unifCdfFun; rw [min_eq_left h1, max_eq_right h0]

/-- Non-vacuity of `hadamardDiff_qqMap`: all hypotheses hold for `F = G = U` (the uniform
distribution function), the single level `1/2`, `ξ = id`, `a = 1` and `F' = id`. -/
example : HadamardDiff (qqMap qqHalf) univ (unifCdfLInf, unifCdfLInf)
    (ucLInfV ℝ ℝ ×ˢ (unifContAtSubmodule (id '' qqHalf) : Set (LInf ℝ)))
    (compPairDeriv (genInvLInf qqHalf unifCdfLInf) (fun _ => ContinuousLinearMap.id ℝ ℝ) ∘
      qqInnerDeriv qqHalf id fun _ => 1) := by
  have hU : ∀ x, unifCdfLInf x = unifCdfFun x := unifCdfLInf_apply
  refine hadamardDiff_qqMap (a₀ := 1) one_pos (fun _ _ => le_rfl) ?_ ?_ ?_
  · intro η hη
    refine ⟨1 / 4, by norm_num, fun p hp x hx => ?_⟩
    simp only [mem_singleton_iff] at hp
    subst hp
    have hx' := abs_lt.1 hx
    simp only [id] at hx'
    rw [hU, unifCdfFun_of_mem (by linarith) (by linarith)]
    simp only [id, one_mul, sub_self, abs_zero]
    positivity
  · intro ε hε
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun p hp x hx => ?_⟩
    simp only [mem_singleton_iff] at hp
    subst hp
    simp only [id] at hx
    rw [hU]
    unfold unifCdfFun
    have h1 := min_le_left ε (1 / 2)
    have h2 := min_le_right ε (1 / 2)
    rcases le_total x 0 with h | h
    · rw [max_eq_left (le_trans (min_le_left _ _) h)]; linarith
    · rw [max_eq_right (le_min h zero_le_one), min_eq_left (by linarith)]
      linarith
  · intro ε hε
    refine ⟨1 / 4, by norm_num, fun x k hk => ?_⟩
    rw [genInvLInf_half_unifCdfLInf, hU, hU, Real.norm_eq_abs] at *
    have hk' := abs_lt.1 hk
    rw [unifCdfFun_of_mem (by linarith) (by linarith), unifCdfFun_of_mem (by norm_num)
      (by norm_num)]
    simp only [ContinuousLinearMap.id_apply, add_sub_cancel_left, sub_self, abs_zero]
    positivity

end Counterexample

end EmpiricalProcess
