/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CompositionMap

/-!
# The composition map `(A, B) ↦ B ∘ A` (van der Vaart and Wellner (2023), Lemma 3.10.28)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.3 "Composition", p. 534: Lemma 3.10.28.

## Encoding

* `ℓ^∞(X, Y)` for a set `X` and a real normed space `Y` is `LInfV X Y = lp (fun _ : X => Y) ∞`
  (uniformly norm-bounded maps, supremum norm); `ℓ^∞(X) = LInfV X ℝ` is the library's `LInf X`.
  `Y` and `Z` are whole normed spaces (a representation restriction: the book allows subsets of
  normed spaces).
  The product `ℓ^∞(X, Y) × ℓ^∞(Y, Z)` carries the maximum norm (Mathlib's product norm), the
  book's norm `‖(A, B)‖ = sup ‖A(x)‖ ∨ sup ‖B(y)‖`.
* The composition map is `compPairMap (A, B) = B ∘ A`, on the whole space.
* The book's hypothesis "`B` is Fréchet differentiable uniformly in `y` in the range of `A`, with
  derivatives `B'_y` such that `y ↦ B'_y` is uniformly norm-bounded" is: for every `ε > 0` there
  is `δ > 0` with `‖B(A(x) + k) − B(A(x)) − B'_{A(x)} k‖ ≤ ε ‖k‖` for all `x ∈ X` and `‖k‖ < δ`.
  The book's bounded-derivative assumption is implied: `‖B'_{A(x)}‖ ≤ 1 + 4 ‖B‖ / δ₁` with `δ₁`
  the `δ` for `ε = 1`, since `B` is bounded (`norm_deriv_le_of_uniformFDeriv`).
* `UC(Y, Z)` is `{β ∈ ℓ^∞(Y, Z) : β uniformly continuous}`.

## Main declarations

* **Lemma 3.10.28**: `hadamardDiff_compPairMap`, Hadamard differentiability of `(A, B) ↦ B ∘ A`
  at `(A, B)` tangentially to `ℓ^∞(X, Y) × UC(Y, Z)`, with derivative
  `(α, β) ↦ β ∘ A + B'_A(α)` (`compPairDeriv`).
* `norm_deriv_le_of_uniformFDeriv`: the uniform bound on the derivatives along the range of `A`.
* Non-vacuity: `B = sin` (an element of `ℓ^∞(ℝ, ℝ)`), with `B'_y = cos y`.

## Deviations

* Only the derivatives `B'_y` at points `y = A(x)` of the range of `A` enter (as in the book's
  proof), and no bound on them is assumed (it is derived). The derivative `compPairDeriv` is a
  function on all of `ℓ^∞(X, Y) × ℓ^∞(Y, Z)` (through `linfVOfFun`); under the hypotheses of the
  lemma it is linear and Lipschitz on the whole space.
-/

namespace EmpiricalProcess

open Filter Topology Set Metric
open scoped ENNReal

/-- `ℓ^∞(X, Y)`: uniformly norm-bounded maps `X → Y` with the supremum norm. -/
abbrev LInfV (X Y : Type*) [NormedAddCommGroup Y] : Type _ := lp (fun _ : X => Y) ∞

variable {X Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

theorem norm_apply_le_linfV {W : Type*} [NormedAddCommGroup W] (f : LInfV X W) (x : X) :
    ‖f x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f x

/-- An element of `ℓ^∞(X, W)` from a bounded function. -/
def linfVOfBound {W : Type*} [NormedAddCommGroup W] (f : X → W) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C) : LInfV X W :=
  ⟨f, memℓp_infty_iff.2 ⟨C, by rintro _ ⟨x, rfl⟩; exact hf x⟩⟩

@[simp] theorem linfVOfBound_apply {W : Type*} [NormedAddCommGroup W] (f : X → W) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C) (x : X) : linfVOfBound f C hf x = f x := rfl

/-- **The composition map** `(A, B) ↦ B ∘ A` on `ℓ^∞(X, Y) × ℓ^∞(Y, Z)`. -/
noncomputable def compPairMap (p : LInfV X Y × LInfV Y Z) : LInfV X Z :=
  linfVOfBound (fun x => p.2 (p.1 x)) ‖p.2‖ fun x => norm_apply_le_linfV p.2 (p.1 x)

/-- An element of `ℓ^∞(X, W)` from a function: the function itself when it is bounded, `0`
otherwise. -/
noncomputable def linfVOfFun {W : Type*} [NormedAddCommGroup W] (f : X → W) : LInfV X W := by
  classical exact if h : Memℓp f ∞ then ⟨f, h⟩ else 0

theorem linfVOfFun_apply {W : Type*} [NormedAddCommGroup W] {f : X → W} {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) (x : X) : linfVOfFun f x = f x := by
  have h : Memℓp f ∞ := memℓp_infty_iff.2 ⟨C, by rintro _ ⟨y, rfl⟩; exact hf y⟩
  simp [linfVOfFun, h]

/-- The derivative of Lemma 3.10.28: `(α, β) ↦ β ∘ A + B'_A(α)` (`linfVOfFun`; bounded when the
derivatives `B'_{A(x)}` are bounded, as under the hypotheses of the lemma). -/
noncomputable def compPairDeriv (A : LInfV X Y) (B' : Y → Y →L[ℝ] Z)
    (h : LInfV X Y × LInfV Y Z) : LInfV X Z :=
  linfVOfFun fun x => h.2 (A x) + B' (A x) (h.1 x)

/-- **The derivatives are bounded along the range of `A`**: uniform Fréchet differentiability
with `ε = 1` on `‖k‖ < δ` and boundedness of `B` give `‖B'_{A(x)}‖ ≤ 1 + 4 ‖B‖ / δ`. -/
theorem norm_deriv_le_of_uniformFDeriv {A : LInfV X Y} {B : LInfV Y Z} {B' : Y → Y →L[ℝ] Z}
    {δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ x k, ‖k‖ < δ → ‖B (A x + k) - B (A x) - B' (A x) k‖ ≤ 1 * ‖k‖) (x : X) :
    ‖B' (A x)‖ ≤ 1 + 4 * ‖B‖ / δ := by
  refine ContinuousLinearMap.opNorm_le_of_shell (c := (2 : ℝ)) hδ (by positivity)
    (by norm_num) fun k hk1 hk2 => ?_
  rw [Real.norm_two] at hk1
  have e : B' (A x) k = (B (A x + k) - B (A x)) - (B (A x + k) - B (A x) - B' (A x) k) := by
    abel
  have h1 := hB x k hk2
  have h2 := norm_apply_le_linfV B (A x + k)
  have h3 := norm_apply_le_linfV B (A x)
  have h4 : 2 * ‖B‖ ≤ 4 * ‖B‖ / δ * ‖k‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [norm_nonneg B]
  rw [e]
  calc ‖(B (A x + k) - B (A x)) - (B (A x + k) - B (A x) - B' (A x) k)‖
      ≤ ‖B (A x + k)‖ + ‖B (A x)‖ + 1 * ‖k‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) h1)
    _ ≤ (1 + 4 * ‖B‖ / δ) * ‖k‖ := by nlinarith

/-- `UC(Y, Z)`: the uniformly continuous elements of `ℓ^∞(Y, Z)`. -/
def ucLInfV (Y Z : Type*) [NormedAddCommGroup Y] [NormedAddCommGroup Z] : Set (LInfV Y Z) :=
  {β | UniformContinuous (⇑β : Y → Z)}

/-- **Lemma 3.10.28** (van der Vaart and Wellner (2023), p. 534): if `B : Y → Z` is Fréchet
differentiable uniformly on the range of `A`, with derivatives `B'_{A(x)}` bounded by `C`, then
the composition map `(A, B) ↦ B ∘ A` from `ℓ^∞(X, Y) × ℓ^∞(Y, Z)` to `ℓ^∞(X, Z)` is Hadamard
differentiable at `(A, B)` tangentially to `ℓ^∞(X, Y) × UC(Y, Z)`, with derivative
`(α, β) ↦ β ∘ A + B'_A(α)`. -/
theorem hadamardDiff_compPairMap {A : LInfV X Y} {B : LInfV Y Z} {B' : Y → Y →L[ℝ] Z}
    (hB : ∀ ε > 0, ∃ δ > 0, ∀ x k, ‖k‖ < δ → ‖B (A x + k) - B (A x) - B' (A x) k‖ ≤ ε * ‖k‖) :
    HadamardDiff compPairMap univ (A, B) (univ ×ˢ ucLInfV Y Z) (compPairDeriv A B') := by
  obtain ⟨δ₁, hδ₁, hB₁⟩ := hB 1 one_pos
  set C := 1 + 4 * ‖B‖ / δ₁
  have hC : ∀ x, ‖B' (A x)‖ ≤ C := norm_deriv_le_of_uniformFDeriv hδ₁ hB₁
  set K := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hCK : ∀ x, ‖B' (A x)‖ ≤ K := fun x => (hC x).trans (le_max_left _ _)
  have happ : ∀ h : LInfV X Y × LInfV Y Z, ∀ x,
      compPairDeriv A B' h x = h.2 (A x) + B' (A x) (h.1 x) := fun h x =>
    linfVOfFun_apply (C := ‖h.2‖ + K * ‖h.1‖) (fun x =>
      (norm_add_le _ _).trans (add_le_add (norm_apply_le_linfV _ _)
        (((B' (A x)).le_opNorm _).trans (mul_le_mul (hCK x) (norm_apply_le_linfV _ _)
          (norm_nonneg _) hK0)))) x
  have hlin_add : ∀ p q, compPairDeriv A B' (p + q) =
      compPairDeriv A B' p + compPairDeriv A B' q := fun p q => by
    refine lp.ext (funext fun x => ?_)
    rw [FunLike.coe_add, Pi.add_apply, happ, happ, happ, Prod.fst_add, Prod.snd_add, FunLike.coe_add,
      FunLike.coe_add, Pi.add_apply, Pi.add_apply, map_add]
    abel
  have hlin_smul : ∀ (c : ℝ) p, compPairDeriv A B' (c • p) = c • compPairDeriv A B' p :=
    fun c p => by
      refine lp.ext (funext fun x => ?_)
      rw [FunLike.coe_smul, Pi.smul_apply, happ, happ, Prod.smul_fst, Prod.smul_snd, FunLike.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, map_smul, smul_add]
  have hbound : ∀ p, ‖compPairDeriv A B' p‖ ≤ (1 + K) * ‖p‖ := fun p => by
    refine lp.norm_le_of_forall_le (by positivity) fun x => ?_
    rw [happ]
    have h1 : ‖p.2 (A x)‖ ≤ ‖p‖ := (norm_apply_le_linfV _ _).trans (norm_snd_le p)
    have h2 : ‖B' (A x) (p.1 x)‖ ≤ K * ‖p‖ :=
      ((B' (A x)).le_opNorm _).trans (mul_le_mul (hCK x)
        ((norm_apply_le_linfV _ _).trans (norm_fst_le p)) (norm_nonneg _) hK0)
    calc ‖p.2 (A x) + B' (A x) (p.1 x)‖ ≤ ‖p.2 (A x)‖ + ‖B' (A x) (p.1 x)‖ := norm_add_le _ _
      _ ≤ (1 + K) * ‖p‖ := by linarith
  refine ⟨?_, ⟨fun p _ q _ => hlin_add p q, fun c p _ => hlin_smul c p⟩, ?_⟩
  · refine Metric.continuousOn_iff.2 fun p _ ε hε => ⟨ε / (1 + K), by positivity,
      fun q _ hqp => ?_⟩
    have hd : compPairDeriv A B' q - compPairDeriv A B' p =
        compPairDeriv A B' (q - p) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ p, hlin_add, hlin_smul, neg_one_smul]
    rw [dist_eq_norm, hd]
    refine (hbound _).trans_lt ?_
    rw [← dist_eq_norm]
    calc (1 + K) * dist q p < (1 + K) * (ε / (1 + K)) := by gcongr
      _ = ε := by field_simp
  · intro t h h₀ h₀D ht ht0 hh _
    obtain ⟨α, β⟩ := h₀
    have hβ : UniformContinuous (⇑β : Y → Z) := h₀D.2
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    set e := ε / 5 with he
    have he0 : 0 < e := by positivity
    obtain ⟨η, hη, hβη⟩ := Metric.uniformContinuous_iff.1 hβ e he0
    set R := ‖(α, β)‖ + 1 with hR
    have hR0 : 0 < R := by positivity
    obtain ⟨δ, hδ, hBδ⟩ := hB (e / R) (by positivity)
    have h1 : ∀ᶠ n in atTop, dist (h n) (α, β) < min 1 (min e (e / (K + 1))) :=
      (Metric.tendsto_nhds.1 hh) _ (by positivity)
    have h2 : ∀ᶠ n in atTop, |t n| * R < min η δ := by
      have : Tendsto (fun n => |t n| * R) atTop (𝓝 (|0| * R)) :=
        (ht0.abs).mul tendsto_const_nhds
      rw [abs_zero, zero_mul] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn1, hn2⟩ := hN n hn
    set s := t n with hs
    have hs0 : s ≠ 0 := ht n
    set a := (h n).1
    set b := (h n).2
    have hdist : ‖h n - (α, β)‖ < min 1 (min e (e / (K + 1))) := by rwa [← dist_eq_norm]
    have hhR : ‖h n‖ ≤ R := by
      have : ‖h n - (α, β)‖ < 1 := hdist.trans_le (min_le_left _ _)
      linarith [norm_sub_norm_le (h n) (α, β)]
    have hb : ‖b - β‖ < e := by
      have : ‖(h n - (α, β)).2‖ ≤ ‖h n - (α, β)‖ := norm_snd_le _
      have : ‖h n - (α, β)‖ < e := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      simp only [Prod.snd_sub] at *
      linarith
    have ha : ‖a - α‖ ≤ e / (K + 1) := by
      have : ‖(h n - (α, β)).1‖ ≤ ‖h n - (α, β)‖ := norm_fst_le _
      have : ‖h n - (α, β)‖ < e / (K + 1) :=
        hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      simp only [Prod.fst_sub] at *
      linarith
    rw [dist_eq_norm]
    refine (lp.norm_le_of_forall_le (by positivity : (0 : ℝ) ≤ 4 * e) fun x => ?_).trans_lt
      (by rw [he]; linarith)
    set y := A x
    set k : Y := s • a x with hk
    have hax : ‖a x‖ ≤ R := (norm_apply_le_linfV a x).trans ((norm_fst_le (h n)).trans hhR)
    have hkn : ‖k‖ = |s| * ‖a x‖ := by rw [hk, norm_smul, Real.norm_eq_abs]
    have hkR : ‖k‖ ≤ |s| * R := by rw [hkn]; exact mul_le_mul_of_nonneg_left hax (abs_nonneg _)
    have hkδ : ‖k‖ < δ := hkR.trans_lt (hn2.trans_le (min_le_right _ _))
    have hkη : ‖k‖ < η := hkR.trans_lt (hn2.trans_le (min_le_left _ _))
    -- the four terms
    have e1 : ‖(b - β) (y + k)‖ ≤ e := (norm_apply_le_linfV _ _).trans hb.le
    have e2 : ‖β (y + k) - β y‖ < e := by
      rw [← dist_eq_norm]; exact hβη (by rw [dist_eq_norm, add_sub_cancel_left]; exact hkη)
    have e3 : ‖s⁻¹ • (B (y + k) - B y - B' y k)‖ ≤ e := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs]
      have := hBδ x k hkδ
      calc |s|⁻¹ * ‖B (y + k) - B y - B' y k‖ ≤ |s|⁻¹ * (e / R * ‖k‖) := by gcongr
        _ = e / R * ‖a x‖ := by
          rw [hkn]; field_simp
        _ ≤ e / R * R := by gcongr
        _ = e := by field_simp
    have e4 : ‖B' y (a x - α x)‖ ≤ e := by
      calc ‖B' y (a x - α x)‖ ≤ K * ‖a x - α x‖ :=
            ((B' y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCK x) (norm_nonneg _))
        _ ≤ K * (e / (K + 1)) := by
          gcongr
          rw [← Pi.sub_apply, ← FunLike.coe_sub]
          exact (norm_apply_le_linfV _ _).trans ha
        _ ≤ e := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
    have hval : ((s⁻¹ • (compPairMap ((A, B) + s • h n) - compPairMap (A, B)) -
        compPairDeriv A B' (α, β)) : LInfV X Z) x =
        (b - β) (y + k) + (β (y + k) - β y) + s⁻¹ • (B (y + k) - B y - B' y k) +
          B' y (a x - α x) := by
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, compPairMap,
        linfVOfBound_apply, happ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        FunLike.coe_add, Pi.add_apply, hk, map_sub, map_smul]
      rw [smul_sub, smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hs0, one_smul,
        smul_smul, inv_mul_cancel₀ hs0, one_smul]
      abel
    rw [hval]
    calc ‖(b - β) (y + k) + (β (y + k) - β y) + s⁻¹ • (B (y + k) - B y - B' y k) +
          B' y (a x - α x)‖
        ≤ ‖(b - β) (y + k)‖ + ‖β (y + k) - β y‖ + ‖s⁻¹ • (B (y + k) - B y - B' y k)‖ +
          ‖B' y (a x - α x)‖ := norm_add₄_le
      _ ≤ 4 * e := by linarith

/-! ### Non-vacuity -/

/-- Non-vacuity of `hadamardDiff_compPairMap`: `B = sin` (bounded, with `1`-Lipschitz
derivative `cos`, hence uniformly Fréchet differentiable) and any `A ∈ ℓ^∞(ℕ, ℝ)`. -/
example (A : LInfV ℕ ℝ) :
    HadamardDiff compPairMap univ
      (A, linfVOfBound Real.sin 1 fun y => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one y)
      (univ ×ˢ ucLInfV ℝ ℝ)
      (compPairDeriv A (fun y => Real.cos y • ContinuousLinearMap.id ℝ ℝ)) := by
  refine hadamardDiff_compPairMap fun ε hε => ⟨ε, hε, fun x k hk => ?_⟩
  simp only [linfVOfBound_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, Real.norm_eq_abs]
  have hmv := abs_sub_sub_mul_le_of_hasDerivWithinAt (g := Real.sin) (g' := Real.cos)
    (convex_uIcc (A x) (A x + k)) (fun z _ => (Real.hasDerivAt_sin z).hasDerivWithinAt)
    (c := Real.cos (A x)) (ε := ε) (fun z hz => ?_) left_mem_uIcc right_mem_uIcc
  · simpa [mul_comm] using hmv
  · have h1 : |z - A x| ≤ |k| := by
      have := abs_sub_left_of_mem_uIcc hz
      simpa using this
    have := Real.lipschitzWith_cos.dist_le_mul z (A x)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
    rw [Real.norm_eq_abs] at hk
    linarith

end EmpiricalProcess
