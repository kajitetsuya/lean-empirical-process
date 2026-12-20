/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.Poissonization
import EmpiricalProcess.Bootstrap.Inequality

/-!
# Poissonization of the empirical bootstrap

van der Vaart and Wellner (2023), Lemma 3.7.6 (p. 499).

## Statement

For fixed elements `x₁, …, xₙ` of a set `𝒳`, let `X̂₁, …, X̂ₖ` be an i.i.d. sample from
`ℙₙ = n⁻¹ ∑ᵢ δ_{xᵢ}`. Then for every class `𝓗` of functions `𝒳 → ℝ`,

  `E_X̂ ‖∑_{j ≤ k} (δ_{X̂ⱼ} − ℙₙ)‖_𝓗 ≤ 4 E_{N,N'} ‖∑_{i ≤ n} (Nᵢ − N'ᵢ) δ_{xᵢ}‖_𝓗`

for i.i.d. Poisson variables `N₁, N'₁, …, Nₙ, N'ₙ` with mean `k/(2n)`.

## Encoding

* The bootstrap sample is an index map `I : Fin k → Fin n` with the uniform law, and `E_X̂` is
  the uniform average `unifAvg` over such maps. Norms `‖F‖_𝓗 = sup_{h ∈ 𝓗} |F h|` are taken in
  `[0, ∞]` (`supAbs`); no measurability or boundedness of `𝓗` is assumed.
* The Poisson variables are indexed by `Fin n × Bool`, with `Nᵢ = N (i, true)` and
  `N'ᵢ = N (i, false)`, under the product law `Measure.pi fun _ => poissonMeasure (k / (2n))`.

## Main results

* `unifAvg_efronSum_le_poisson`: for every Poisson rate parameter `r ≥ 0`,
  `(1 − e^{−r}) E_X̂ ‖∑_{j ≤ k} (δ_{X̂ⱼ} − ℙₙ)‖_𝓗 ≤ 2 E ‖∑ᵢ (Nᵢ − N'ᵢ) δ_{xᵢ}‖_𝓗` with
  `Nᵢ, N'ᵢ` i.i.d. Poisson with mean `kr/(2n)`.
* `unifAvg_efronSum_le_four_mul_poisson`: **Lemma 3.7.6**, the case `r = 1`, with the book's
  constant `4 ≥ 2/(1 − e⁻¹)`.
* `lintegral_poisson_unifAvg_countVec`: **Poisson thinning**: if `N ~ Po(λ)` and, given `N`,
  `J₁, …, J_N` are uniform on a finite set `W` of size `d`, the counts
  `#{j ≤ N : Jⱼ = w}`, `w ∈ W`, are i.i.d. `Po(λ/d)`; stated as an identity of means of an
  arbitrary function of the counts. Its combinatorial core is
  `fiberCount_mul_prod_factorial` (the number of words with given letter counts is the
  multinomial coefficient).

## Proof

As in the book: symmetrization given the data (Lemma 2.3.1, `unifAvg_efronSum_le_two_mul`), Le
Cam's Poissonization lemma (Lemma 3.6.5, `leCam_poissonization`) for the i.i.d. processes
`Zⱼ = εⱼ δ_{X̂ⱼ}` on `Fin n × Bool`, and the thinning of a Poisson number of uniform draws from
the `2n` cells `(i, ±)`.

## Deviations from the book

* The general form `unifAvg_efronSum_le_poisson` allows any rate `r ≥ 0` in Le Cam's lemma and
  keeps the constant `2/(1 − e^{−r})`; the book's form is `r = 1` with `2/(1 − e⁻¹) ≤ 4`.
* The book's identity in law for the Poissonized sum is proved here as Poisson thinning by
  counting words with given letter counts.
* `n = 0` is allowed (both sides are then `0`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

/-! ### Counting words with given letter counts -/

section Counting

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The letter counts `w ↦ #{j : J j = w}` of a word `J : Fin m → W`. -/
def countVec {m : ℕ} (J : Fin m → W) (w : W) : ℕ := (univ.filter fun j => J j = w).card

/-- The number of words of length `m` with letter counts `c`. -/
def fiberCount (m : ℕ) (c : W → ℕ) : ℕ := ∑ J : Fin m → W, if countVec J = c then 1 else 0

theorem sum_countVec {m : ℕ} (J : Fin m → W) : ∑ w, countVec J w = m := by
  simp only [countVec]
  rw [← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ (J j))]
  simp

omit [Fintype W] in
theorem countVec_cons {m : ℕ} (w : W) (J : Fin m → W) :
    countVec (Fin.cons w J : Fin (m + 1) → W) = fun v => countVec J v + if w = v then 1 else 0 := by
  funext v
  simp only [countVec, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Regrouping a sum over a word by letters: `∑ⱼ F(Jⱼ) = ∑_w #{j : Jⱼ = w} F(w)`. -/
theorem sum_comp_eq_sum_countVec {m : ℕ} (J : Fin m → W) (F : W → ℝ) :
    ∑ j, F (J j) = ∑ w, (countVec J w : ℝ) * F w := by
  rw [← Finset.sum_fiberwise' univ J F]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, countVec]

theorem fiberCount_eq_zero {m : ℕ} {c : W → ℕ} (hc : ∑ w, c w ≠ m) : fiberCount m c = 0 := by
  refine Finset.sum_eq_zero fun J _ => ite_eq_right_iff.2 fun h => absurd ?_ hc
  rw [← h]
  exact sum_countVec J

theorem fiberCount_succ (m : ℕ) (c : W → ℕ) :
    fiberCount (m + 1) c =
      ∑ w, if c w = 0 then 0 else fiberCount m (Function.update c w (c w - 1)) := by
  rw [fiberCount, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => W),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, countVec_cons]
  split_ifs with hw
  · refine Finset.sum_eq_zero fun J _ => (ite_eq_right_iff.2 fun h => ?_)
    have := congrFun h w
    simp [hw] at this
  · rw [fiberCount]
    refine Finset.sum_congr rfl fun J _ => if_congr ?_ rfl rfl
    constructor
    · intro h
      funext v
      have := congrFun h v
      by_cases hv : v = w
      · subst hv; simp at this; simp; omega
      · simp [Ne.symm hv] at this; simp [hv, this]
    · intro h
      funext v
      by_cases hv : v = w
      · subst hv; rw [h]; simp; omega
      · rw [h]; simp [hv, Ne.symm hv]

/-- **The multinomial count**: the number of words of length `m` with letter counts `c`
(`∑_w c w = m`) times `∏_w (c w)!` is `m!`. -/
theorem fiberCount_mul_prod_factorial (m : ℕ) :
    ∀ c : W → ℕ, ∑ w, c w = m → fiberCount m c * ∏ w, (c w)! = m ! := by
  induction m with
  | zero =>
    intro c hc
    have hc0 : c = 0 := funext fun w => (Finset.sum_eq_zero_iff.1 hc) w (mem_univ w)
    subst hc0
    have : ∀ J : Fin 0 → W, countVec J = 0 := fun J => funext fun w => by simp [countVec]
    simp [fiberCount, this]
  | succ m ih =>
    intro c hc
    rw [fiberCount_succ, Finset.sum_mul]
    have hterm : ∀ w, (if c w = 0 then 0 else fiberCount m (Function.update c w (c w - 1))) *
        ∏ v, (c v)! = c w * m ! := by
      intro w
      split_ifs with hw
      · simp [hw]
      · have hsum : ∑ v, Function.update c w (c w - 1) v = m := by
          rw [Finset.sum_update_of_mem (mem_univ w), ← Finset.add_sum_erase _ _ (mem_univ w)]
            at *
          rw [Finset.sdiff_singleton_eq_erase]
          omega
        have hprod : ∏ v, (c v)! = c w * ∏ v, (Function.update c w (c w - 1) v)! := by
          have h1 : (fun v => (Function.update c w (c w - 1) v)!) =
              Function.update (fun v => (c v)!) w ((c w - 1)!) := by
            funext v
            by_cases hv : v = w
            · subst hv; simp
            · simp [hv]
          rw [h1, Finset.prod_update_of_mem (mem_univ w), Finset.sdiff_singleton_eq_erase,
            ← Finset.mul_prod_erase _ _ (mem_univ w), ← mul_assoc,
            Nat.mul_factorial_pred hw]
        rw [hprod, mul_left_comm, ih _ hsum]
    rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.sum_mul, hc, Nat.factorial_succ]

end Counting

/-! ### Poisson thinning -/

section Thinning

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]

/-- The real form of the thinning identity for one vector of counts. -/
theorem poisson_mul_fiberCount_eq (lam : ℝ≥0) (c : W → ℕ) :
    (Real.exp (-lam) * lam ^ (∑ w, c w) / (∑ w, c w)!) *
        (((Fintype.card W : ℝ) ^ (∑ w, c w))⁻¹ * fiberCount (∑ w, c w) c) =
      ∏ w, (Real.exp (-((lam / Fintype.card W : ℝ≥0) : ℝ)) *
        ((lam / Fintype.card W : ℝ≥0) : ℝ) ^ c w / (c w)!) := by
  set m := ∑ w, c w with hm
  set d := Fintype.card W with hd
  have hd0 : (d : ℝ) ≠ 0 := by
    rw [hd]; exact_mod_cast Fintype.card_ne_zero
  have hfc : (fiberCount m c : ℝ) * ∏ w, ((c w)! : ℝ) = (m ! : ℝ) := by
    exact_mod_cast fiberCount_mul_prod_factorial m c hm.symm
  have hprod0 : ∏ w, ((c w)! : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => by positivity
  have hm0 : (m ! : ℝ) ≠ 0 := by positivity
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← hd, ← Real.exp_natCast_mul, Finset.prod_pow_eq_pow_sum, ← hm, NNReal.coe_div,
    NNReal.coe_natCast]
  have hexp : (d : ℝ) * -((lam : ℝ) / d) = -lam := by field_simp
  rw [hexp, div_pow]
  have hfc' : (fiberCount m c : ℝ) = m ! / ∏ w, ((c w)! : ℝ) := by
    rw [eq_div_iff hprod0, hfc]
  rw [hfc']
  field_simp

/-- **Poisson thinning** (the identity in law used in the proof of Lemma 3.7.6, p. 499): if
`N ~ Po(λ)` and, given `N = m`, the word `J ∈ W^m` is uniform, then the letter counts are
i.i.d. `Po(λ/#W)`: for every `G : (W → ℕ) → [0, ∞]`,
`∑_m Po(λ){m} E_J G(counts(J)) = E G(N_w : w ∈ W)` with `N_w` i.i.d. `Po(λ/#W)`. -/
theorem lintegral_poisson_unifAvg_countVec (lam : ℝ≥0) (G : (W → ℕ) → ℝ≥0∞) :
    ∫⁻ m, (unifAvg fun J : Fin m → W => G (countVec J)) ∂poissonMeasure lam =
      ∫⁻ c, G c ∂Measure.pi fun _ : W => poissonMeasure (lam / Fintype.card W) := by
  set d := Fintype.card W with hd
  set coef : ℕ → (W → ℕ) → ℝ≥0∞ := fun m c =>
    ((d : ℝ≥0∞) ^ m)⁻¹ * fiberCount m c * poissonMeasure lam {m} with hcoef
  have hsum : ∀ m, (unifAvg fun J : Fin m → W => G (countVec J)) * poissonMeasure lam {m} =
      ∑' c, coef m c * G c := by
    intro m
    have h1 : ∑ J : Fin m → W, G (countVec J) = ∑' c, (fiberCount m c : ℝ≥0∞) * G c := by
      have : ∀ J : Fin m → W, G (countVec J) =
          ∑' c, if countVec J = c then G c else 0 := fun J => by
        have h : ∀ c, (if countVec J = c then G c else 0) =
            if c = countVec J then G (countVec J) else 0 := fun c => by
          by_cases hc : c = countVec J
          · simp [hc]
          · simp [hc, Ne.symm hc]
        simp_rw [h]
        rw [tsum_ite_eq]
      simp_rw [this]
      rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine tsum_congr fun c => ?_
      rw [fiberCount, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs <;> simp
    rw [unifAvg, h1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun c => ?_
    rw [hcoef, Fintype.card_fun, Fintype.card_fin, ← hd, Nat.cast_pow]
    ring
  have hcoef_c : ∀ c : W → ℕ, ∑' m, coef m c =
      ∏ w, poissonMeasure (lam / d) {c w} := by
    intro c
    rw [tsum_eq_single (∑ w, c w) fun m hm => by
      simp [hcoef, fiberCount_eq_zero (Ne.symm hm)]]
    simp only [hcoef, poissonMeasure_singleton]
    rw [← ENNReal.ofReal_prod_of_nonneg fun w _ => by positivity,
      ← poisson_mul_fiberCount_eq lam c, ← hd]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    ring
  rw [lintegral_countable', lintegral_countable']
  simp_rw [hsum]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun c => ?_
  rw [ENNReal.tsum_mul_right, hcoef_c, Measure.pi_singleton, mul_comm]

end Thinning

/-! ### Uniform laws on finite sets -/

section Uniform

variable {W : Type*} [Fintype W] [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- The uniform law `#W⁻¹ ∑_w δ_w` on a finite set. -/
noncomputable def unifMeasure (W : Type*) [Fintype W] [MeasurableSpace W] : Measure W :=
  (Fintype.card W : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (unifMeasure W) := by
  constructor
  rw [unifMeasure, Measure.smul_apply, Measure.count_univ, smul_eq_mul,
    ENat.card_eq_coe_fintype_card]
  simp [ENNReal.inv_mul_cancel]

omit [Nonempty W] in
theorem unifMeasure_singleton (w : W) : unifMeasure W {w} = (Fintype.card W : ℝ≥0∞)⁻¹ := by
  rw [unifMeasure, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

/-- Integrals over the product of uniform laws are uniform averages. -/
theorem lintegral_pi_unifMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → W) → ℝ≥0∞) :
    ∫⁻ x, f x ∂Measure.pi (fun _ : ι => unifMeasure W) = unifAvg f := by
  rw [lintegral_fintype, unifAvg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.pi_singleton]
  simp only [unifMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Nat.cast_pow, ENNReal.inv_pow]
  ring

end Uniform

/-! ### Symmetrization given the data -/

section Symmetrization

variable {𝒳 : Type*} {n : ℕ}

/-- **Symmetrization given the data** (Lemma 2.3.1, p. 172, with `Φ(x) = x`, applied to `ℙₙ`), for
`k` draws: `E_I ‖∑_{j ≤ k} (δ_{x_{I j}} − ℙₙ)‖_𝓗 ≤ 2 E_I E_e ‖∑_{j ≤ k} eⱼ δ_{x_{I j}}‖_𝓗`. -/
theorem unifAvg_efronSum_le_two_mul (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (k : ℕ) (hn : 0 < n) :
    (unifAvg fun I : Fin k → Fin n => supAbs 𝓗 fun h =>
        ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i))) ≤
      2 * unifAvg fun I : Fin k → Fin n => unifAvg fun e : Fin k → Bool =>
        supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (x (I j)) := by
  have : Nonempty (Fin k → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  set N := Fintype.card (Fin k → Fin n) with hN_def
  have hN : (N : ℝ) ≠ 0 := by
    rw [hN_def]
    exact_mod_cast Fintype.card_ne_zero
  set D : (Fin k → Fin n) → (Fin k → Fin n) → (𝒳 → ℝ) → ℝ :=
    fun I J h => ∑ j, (h (x (I j)) - h (x (J j))) with hD
  set S1 : (Fin k → Fin n) → (Fin k → Bool) → ℝ≥0∞ :=
    fun I e => supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (x (I j)) with hS1
  have hmarg : ∀ (h : 𝒳 → ℝ) (j : Fin k),
      (N : ℝ)⁻¹ * ∑ J : Fin k → Fin n, h (x (J j)) = (n : ℝ)⁻¹ * ∑ i, h (x i) := by
    intro h j
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have := card_mul_sum_eq_sum_sum_update j (fun J : Fin k → Fin n => h (x (J j)))
    simp only [Function.update_self, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    rw [← hN_def] at this
    field_simp
    linarith
  have hcent : ∀ I (h : 𝒳 → ℝ), ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i)) =
      (N : ℝ)⁻¹ * ∑ J, D I J h := by
    intro I h
    have hc : ∑ J : Fin k → Fin n, D I J h =
        ∑ j, ∑ J : Fin k → Fin n, (h (x (I j)) - h (x (J j))) := by
      simp only [hD]
      exact Finset.sum_comm
    conv_rhs => rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← hmarg h j, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have hstep : ∀ I, (supAbs 𝓗 fun h =>
      ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i))) ≤
      unifAvg (fun J => supAbs 𝓗 (D I J)) := by
    intro I
    simp_rw [hcent I]
    rw [supAbs_const_mul, abs_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos
      (by positivity), ENNReal.ofReal_natCast]
    exact mul_le_mul_right (supAbs_sum_le _ _) _
  have hswap : ∀ e : Fin k → Bool,
      unifAvg (fun I => unifAvg fun J => supAbs 𝓗 (D I J)) ≤ 2 * unifAvg (fun I => S1 I e) := by
    intro e
    let swf : (Fin k → Fin n) × (Fin k → Fin n) → (Fin k → Fin n) × (Fin k → Fin n) :=
      fun p => (fun j => if e j then p.1 j else p.2 j, fun j => if e j then p.2 j else p.1 j)
    have hswf : Function.Involutive swf := by
      rintro ⟨I, J⟩
      ext j <;> by_cases h : e j <;> simp [swf, h]
    let sw : Equiv.Perm ((Fin k → Fin n) × (Fin k → Fin n)) :=
      ⟨swf, swf, hswf.leftInverse, hswf.rightInverse⟩
    rw [← unifAvg_prod (fun p => supAbs 𝓗 (D p.1 p.2)), ← unifAvg_comp_perm sw]
    calc unifAvg (fun p => supAbs 𝓗 (D (sw p).1 (sw p).2))
        ≤ unifAvg (fun p : (Fin k → Fin n) × (Fin k → Fin n) => S1 p.1 e + S1 p.2 e) := by
          refine unifAvg_mono fun p => ?_
          have : D (sw p).1 (sw p).2 = fun h => ∑ j, boolSign (e j) * h (x (p.1 j)) +
              (-1) * ∑ j, boolSign (e j) * h (x (p.2 j)) := by
            funext h
            simp only [hD, sw, swf, Equiv.coe_fn_mk]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : e j <;> simp [hj] <;> ring
          rw [this]
          refine (supAbs_add_le _ _).trans ?_
          rw [supAbs_const_mul]
          simp [hS1]
      _ = 2 * unifAvg (fun I => S1 I e) := by
          rw [unifAvg_add, unifAvg_prod (fun p : (Fin k → Fin n) × (Fin k → Fin n) => S1 p.1 e),
            unifAvg_prod (fun p : (Fin k → Fin n) × (Fin k → Fin n) => S1 p.2 e)]
          simp only [unifAvg_const]
          rw [two_mul]
  calc (unifAvg fun I : Fin k → Fin n => supAbs 𝓗 fun h =>
        ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i)))
      ≤ unifAvg (fun I => unifAvg (fun J => supAbs 𝓗 (D I J))) := unifAvg_mono hstep
    _ = unifAvg (fun e : Fin k → Bool =>
          unifAvg (fun I => unifAvg fun J => supAbs 𝓗 (D I J))) := by rw [unifAvg_const]
    _ ≤ unifAvg (fun e => 2 * unifAvg (fun I => S1 I e)) := unifAvg_mono hswap
    _ = _ := by
        rw [unifAvg_const_mul, unifAvg_comm]

end Symmetrization

/-! ### Lemma 3.7.6 -/

section Main

variable {𝒳 : Type*} {n : ℕ}

/-- `‖F‖_𝓗` as a supremum over the subtype `𝓗`. -/
theorem supAbs_eq_iSup_enorm (𝓗 : Set (𝒳 → ℝ)) (F : (𝒳 → ℝ) → ℝ) :
    supAbs 𝓗 F = ⨆ t : 𝓗, ‖F t.1‖ₑ := by
  rw [supAbs, iSup_subtype']
  simp [Real.eNorm_eq_ofReal_abs]

/-- The signed processes `Z_{(i, b)}(h) = ±h(xᵢ)` of the symmetrized bootstrap sample. -/
noncomputable def signedPointProc (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) :
    Fin n × Bool → 𝓗 → ℝ :=
  fun w t => boolSign w.2 * t.1 (x w.1)

/-- The sum of `m` signed processes as an average over words. -/
theorem piSumOuterMean_signedPointProc [NeZero n] (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (m : ℕ) :
    piSumOuterMean (unifMeasure (Fin n × Bool)) (signedPointProc 𝓗 x) (Fin m) =
      unifAvg fun J : Fin m → Fin n × Bool =>
        supAbs 𝓗 fun h => ∑ j, boolSign (J j).2 * h (x (J j).1) := by
  rw [piSumOuterMean, outerLIntegral_of_measurable (measurable_of_countable _),
    lintegral_pi_unifMeasure]
  congr 1
  funext J
  rw [supAbs_eq_iSup_enorm]
  rfl

/-- Regrouping the signed sum of a word by cells:
`∑ⱼ ±h(x_{Jⱼ}) = ∑ᵢ (#{j : Jⱼ = (i, +)} − #{j : Jⱼ = (i, −)}) h(xᵢ)`. -/
theorem sum_boolSign_eq_sum_countVec {m : ℕ} (J : Fin m → Fin n × Bool) (h : 𝒳 → ℝ)
    (x : Fin n → 𝒳) :
    ∑ j, boolSign (J j).2 * h (x (J j).1) =
      ∑ i, ((countVec J (i, true) : ℝ) - countVec J (i, false)) * h (x i) := by
  rw [sum_comp_eq_sum_countVec J (fun w => boolSign w.2 * h (x w.1)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [boolSign]
  norm_num
  ring

/-- The Rademacher processes `±h(xᵢ)` under the uniform law on `Fin n × Bool` are centred. -/
theorem integral_signedPointProc [NeZero n] (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (t : 𝓗) :
    ∫ w, signedPointProc 𝓗 x w t ∂unifMeasure (Fin n × Bool) = 0 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [signedPointProc, boolSign, measureReal_def, unifMeasure_singleton, smul_eq_mul]
  norm_num

/-- **Poissonization of the empirical bootstrap, general rate** (Lemma 3.7.6, p. 499, and its
proof, with Le Cam's lemma at rate `r`): for data `x₁, …, xₙ`, any class `𝓗`, `k ≥ 0` and
`r ≥ 0`,
`(1 − e^{−r}) E_X̂ ‖∑_{j ≤ k} (δ_{X̂ⱼ} − ℙₙ)‖_𝓗 ≤ 2 E ‖∑ᵢ (Nᵢ − N'ᵢ) δ_{xᵢ}‖_𝓗`,
where `X̂₁, …, X̂ₖ` is an i.i.d. sample from `ℙₙ` (a uniform index map `I : Fin k → Fin n`) and
`Nᵢ = N (i, true)`, `N'ᵢ = N (i, false)` are i.i.d. Poisson with mean `kr/(2n)`. -/
theorem unifAvg_efronSum_le_poisson (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (k : ℕ) (r : ℝ≥0) :
    ENNReal.ofReal (1 - Real.exp (-r)) * (unifAvg fun I : Fin k → Fin n =>
        supAbs 𝓗 fun h => ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i))) ≤
      2 * ∫⁻ N, supAbs 𝓗 (fun h => ∑ i, ((N (i, true) : ℝ) - N (i, false)) * h (x i))
        ∂Measure.pi fun _ : Fin n × Bool => poissonMeasure (k * r / (2 * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ I : Fin k → Fin 0, (supAbs 𝓗 fun h =>
        ∑ j, (h (x (I j)) - ((0 : ℕ) : ℝ)⁻¹ * ∑ i, h (x i))) = 0 := by
      intro I
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [supAbs]
      · exact (I ⟨0, hk⟩).elim0
    have hL : (unifAvg fun I : Fin k → Fin 0 => supAbs 𝓗 fun h =>
        ∑ j, (h (x (I j)) - ((0 : ℕ) : ℝ)⁻¹ * ∑ i, h (x i))) = 0 := by
      rw [show (fun I : Fin k → Fin 0 => supAbs 𝓗 fun h =>
          ∑ j, (h (x (I j)) - ((0 : ℕ) : ℝ)⁻¹ * ∑ i, h (x i))) = fun _ => 0 from funext h0]
      simp [unifAvg]
    rw [hL, mul_zero]
    exact zero_le
  have : NeZero n := ⟨hn.ne'⟩
  set P := unifMeasure (Fin n × Bool)
  set Z := signedPointProc 𝓗 x
  set G : (Fin n × Bool → ℕ) → ℝ≥0∞ :=
    fun c => supAbs 𝓗 (fun h => ∑ i, ((c (i, true) : ℝ) - c (i, false)) * h (x i)) with hG
  have hZi : ∀ t, Integrable (fun w => Z w t) P := fun t => Integrable.of_finite
  have hZ0 : ∀ t, ∫ w, Z w t ∂P = 0 := integral_signedPointProc 𝓗 x
  have hsym : (unifAvg fun I : Fin k → Fin n => unifAvg fun e : Fin k → Bool =>
      supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (x (I j))) = piSumOuterMean P Z (Fin k) := by
    rw [piSumOuterMean_signedPointProc, ← unifAvg_comp_equiv
      (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin n) (fun _ => Bool)).symm,
      unifAvg_prod]
    rfl
  have hword : ∀ m, piSumOuterMean P Z (Fin m) =
      unifAvg fun J : Fin m → Fin n × Bool => G (countVec J) := by
    intro m
    rw [piSumOuterMean_signedPointProc]
    congr 1
    funext J
    simp only [hG]
    congr 1
    funext h
    exact sum_boolSign_eq_sum_countVec J h x
  have hrate : (k * r / Fintype.card (Fin n × Bool) : ℝ≥0) = k * r / (2 * n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  calc ENNReal.ofReal (1 - Real.exp (-r)) * (unifAvg fun I : Fin k → Fin n =>
        supAbs 𝓗 fun h => ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i)))
      ≤ ENNReal.ofReal (1 - Real.exp (-r)) * (2 * piSumOuterMean P Z (Fin k)) := by
        rw [← hsym]
        exact mul_le_mul_right (unifAvg_efronSum_le_two_mul 𝓗 x k hn) _
    _ = 2 * (ENNReal.ofReal (1 - Real.exp (-r)) * piSumOuterMean P Z (Fin k)) := by ring
    _ ≤ 2 * ∫⁻ m, piSumOuterMean P Z (Fin m) ∂poissonMeasure (k * r) :=
        mul_le_mul_right (leCam_poissonization P Z hZi hZ0 r k) _
    _ = 2 * ∫⁻ c, G c ∂Measure.pi fun _ : Fin n × Bool =>
          poissonMeasure (k * r / Fintype.card (Fin n × Bool)) := by
        simp_rw [hword]
        rw [lintegral_poisson_unifAvg_countVec]
    _ = _ := by rw [hrate]

theorem half_le_one_sub_exp_neg_one : (2 : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (1 - Real.exp (-1)) := by
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_le_exp 1
    norm_num at this ⊢
    linarith
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Lemma 3.7.6** (van der Vaart and Wellner (2023), p. 499): for fixed elements
`x₁, …, xₙ` of a set `𝒳`, an i.i.d. sample `X̂₁, …, X̂ₖ` from `ℙₙ` (a uniform index map
`I : Fin k → Fin n`) and every class `𝓗` of functions `𝒳 → ℝ`,
`E_X̂ ‖∑_{j ≤ k} (δ_{X̂ⱼ} − ℙₙ)‖_𝓗 ≤ 4 E ‖∑ᵢ (Nᵢ − N'ᵢ) δ_{xᵢ}‖_𝓗`
for i.i.d. Poisson variables `Nᵢ = N (i, true)`, `N'ᵢ = N (i, false)` with mean `k/(2n)`.
No measurability of `𝓗` is needed, and `n = 0` is allowed. -/
theorem unifAvg_efronSum_le_four_mul_poisson (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (k : ℕ) :
    (unifAvg fun I : Fin k → Fin n =>
        supAbs 𝓗 fun h => ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i))) ≤
      4 * ∫⁻ N, supAbs 𝓗 (fun h => ∑ i, ((N (i, true) : ℝ) - N (i, false)) * h (x i))
        ∂Measure.pi fun _ : Fin n × Bool => poissonMeasure (k / (2 * n)) := by
  set L := unifAvg fun I : Fin k → Fin n =>
    supAbs 𝓗 fun h => ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i))
  set R := ∫⁻ N, supAbs 𝓗 (fun h => ∑ i, ((N (i, true) : ℝ) - N (i, false)) * h (x i))
    ∂Measure.pi fun _ : Fin n × Bool => poissonMeasure (k / (2 * n))
  have h := unifAvg_efronSum_le_poisson 𝓗 x k 1
  simp only [mul_one, NNReal.coe_one] at h
  calc L = 2 * (2⁻¹ * L) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * (ENNReal.ofReal (1 - Real.exp (-1)) * L) :=
        mul_le_mul_right (mul_le_mul_left half_le_one_sub_exp_neg_one _) _
    _ ≤ 2 * (2 * R) := mul_le_mul_right h _
    _ = 4 * R := by rw [← mul_assoc]; norm_num

/-- Non-vacuity: Lemma 3.7.6 applies to any data and class, e.g. three real data points and
the class `{id}`. -/
example (x : Fin 3 → ℝ) := unifAvg_efronSum_le_four_mul_poisson ({id} : Set (ℝ → ℝ)) x 5

end Main

end EmpiricalProcess
