/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Classes

/-!
# Entropy of Hölder classes of every order (Theorem 2.7.1, Corollary 2.7.2)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.7.1,
pp. 222–225: Theorem 2.7.1 (entropy of the Hölder ball `C^α(X)` in the uniform norm) and
Corollary 2.7.2 (uniform `L_r(Q)` bracketing numbers), for every smoothness `α > 0`. For
`α ≤ 1` the library also has the general-modulus form `exists_supNet_modulusClass` and its Hölder
case `exists_supNet_holder_box` in `EmpiricalProcess.Bracketing.Classes`.

Throughout, `ℝ^d` is `Fin d → ℝ` with the sup norm, `m` is any natural number with `m < α`;
`m = α̲`, the greatest integer strictly smaller than `α`, gives the book's class (for `m < α − 1`
the class degenerates, but the statements still hold), and jets are indexed by ordered
tuples of directions `c ∈ [d]^n`, `n ≤ m`.

## Main definitions

* `jetClass A m α M L`: functions carrying on `A` a jet `J_n(c)`, `n ≤ m`, bounded by `M`, whose
  Taylor polynomials (`jetTaylor`) have remainders `≤ L ‖y − x‖^{α−k}`. This is the form in
  which the proof of Theorem 2.7.1 uses smoothness.
* `holderBall U m α M L`: the Hölder ball `C^α(U)` in coordinates (`m` times continuously
  differentiable on `U`, partial derivatives of order `≤ m` bounded by `M`, those of order `m`
  Hölder of order `α − m` with constant `L`).

## Main results

* `holderBall_subset_jetClass`: Taylor's theorem for the Hölder ball on an open convex set (the
  expansions in the proof of Theorem 2.7.1, p. 224).
* `exists_supNet_jetClass`, `exists_supNet_jetClass_box`, `exists_supNet_holderBall_box`:
  **Theorem 2.7.1** (p. 223): uniform nets of size
  `(2M/(Lδ^α) + 2)^N ((2K + 1)^N)^{(2R/δ + 2)^d}` at radius `(2 + e^d) L δ^α`, the book's
  counting argument (codes of discretized jets along a chained net).
* `lpBracketingNumber_indicator_jetClass_le`, `lpBracketingNumber_indicator_holderBall_le`:
  **Corollary 2.7.2** (p. 225) for any finite measure, in the scale-free form
  `N_[](ε, {f 1_A}, L_p(Q)) ≤ jetBracketBound d m α R (4(2 + e^d) M Q(A)^{1/p}/ε)`, with
  `log_jetBracketBound_le` giving `log N_[](ε) ≲ log(1/ε) + (1/ε)^{d/α}`, the book's order.

## Deviations from the book (the library's own)

* Sup norm on `ℝ^d` and on increments; Hölder balls with separate bounds `M` (derivatives) and
  `L` (Hölder constant) instead of `‖f‖_α ≤ 1`; constants explicit.
* The domain is a preconnected (Theorem 2.7.1 for jets) or open convex (Hölder balls) subset of a
  box `c + [−R, R]^d`; the number of net points is bounded by the box count `(2R/δ + 2)^d` instead
  of `λ(X¹)/δ^d`.
* The discretization mesh is `Lδ^{α−n}` (the book: `δ^{α−n}`), which makes the bounds invariant
  under scaling and uniform over the cells of a partition.
* Corollary 2.7.2 is stated for the class `{f 1_A}` of functions on `ℝ^d` cut off outside `A`
  (the book: functions on `X`).

## Not formalized

Besov spaces and general Sobolev spaces (§2.7.2, Theorem 2.7.4 and its corollaries): the book's
route needs wavelet expansions, which are not in the library. The periodic one-dimensional
Hilbert case with integer order and classical derivatives (periodic Sobolev balls on `[0, 1]`),
and the ellipsoid form of Lemma 2.7.8, are in `Bracketing/SobolevEntropy.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

/-! ### Prepending a tuple -/

section Tuples

/-- `consTuple l b a = (b₀, …, b_{l−1}, a₀, …, a_{k−1})`, built by prepending the entries of
`b` one at a time, so that its length `k + l` unfolds definitionally. -/
def consTuple {β : Type*} {k : ℕ} : (l : ℕ) → (Fin l → β) → (Fin k → β) → Fin (k + l) → β
  | 0, _, a => a
  | l + 1, b, a => Fin.cons (b 0) (consTuple l (Fin.tail b) a)

theorem consTuple_comp {β γ : Type*} {k : ℕ} (φ : β → γ) :
    ∀ (l : ℕ) (b : Fin l → β) (a : Fin k → β),
      consTuple l (fun i => φ (b i)) (fun i => φ (a i)) = fun i => φ (consTuple l b a i)
  | 0, _, _ => rfl
  | l + 1, b, a => by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [consTuple]
    · simp only [consTuple, Fin.cons_succ]
      exact congrFun (consTuple_comp φ l (Fin.tail b) a) i

end Tuples

/-! ### Jets and their Taylor polynomials -/

section Jets

variable {d : ℕ}

/-- The Taylor polynomial of order `n` of the `a`-th coordinate of a jet `J` at `x`, evaluated at
the increment `h`:
`∑_{l ≤ n} (1/l!) ∑_{b ∈ [d]^l} h_{b₁} ⋯ h_{b_l} J_{k+l}(b, a)(x)`.
For the jet of partial derivatives `J_n(c)(x) = ∂_{c₁} ⋯ ∂_{c_n} f(x)` this is the Taylor
polynomial of `∂_a f` at `x`, each partial derivative of order `l` counted once for every ordering
of its directions. -/
noncomputable def jetTaylor (J : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ) (n : ℕ) {k : ℕ}
    (a : Fin k → Fin d) (x h : Fin d → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (n + 1), ((l.factorial : ℝ))⁻¹ *
    ∑ b : Fin l → Fin d, (∏ i, h (b i)) * J (k + l) (consTuple l b a) x

/-- **Smooth functions as jets** (§2.7.1, p. 222). The class of `f : ℝ^d → ℝ` that carry, on the
set `A`, a jet `J_n(c)(x)`, `n ≤ m`, `c ∈ [d]^n`, with `J₀ = f`, `|J_n(c)| ≤ M`, and Taylor
remainders `|J_k(a)(y) − T_{m−k}J(a)(x; y − x)| ≤ L ‖y − x‖^{α−k}` for all `x, y ∈ A`, `k ≤ m`
(`T` is `jetTaylor`, `‖·‖` the sup norm). This is the form in which the proof of Theorem 2.7.1
(pp. 223–224) uses the Hölder class `C^α(X)`: on an open convex set every member of the Hölder
ball `holderBall U m α M L` lies in this class, with the jet of its partial derivatives
(`holderBall_subset_jetClass`). -/
def jetClass (A : Set (Fin d → ℝ)) (m : ℕ) (α M L : ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ∃ J : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ,
    (∀ x ∈ A, J 0 Fin.elim0 x = f x) ∧
    (∀ n ≤ m, ∀ c : Fin n → Fin d, ∀ x ∈ A, |J n c x| ≤ M) ∧
    ∀ k ≤ m, ∀ a : Fin k → Fin d, ∀ x ∈ A, ∀ y ∈ A,
      |J k a y - jetTaylor J (m - k) a x (y - x)| ≤ L * ‖y - x‖ ^ (α - k)}

/-- `|∑_{b ∈ [d]^l} h_{b₁} ⋯ h_{b_l} u_b| ≤ d^l ‖h‖^l B` when `|u_b| ≤ B` for all `b`. -/
theorem abs_sum_prod_mul_le {l : ℕ} (h : Fin d → ℝ) (u : (Fin l → Fin d) → ℝ) {B : ℝ}
    (hu : ∀ b, |u b| ≤ B) :
    |∑ b : Fin l → Fin d, (∏ i, h (b i)) * u b| ≤ (d : ℝ) ^ l * ‖h‖ ^ l * B := by
  calc |∑ b : Fin l → Fin d, (∏ i, h (b i)) * u b|
      ≤ ∑ b : Fin l → Fin d, |(∏ i, h (b i)) * u b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin l → Fin d, ‖h‖ ^ l * B := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul ?_ (hu b) (abs_nonneg _) (by positivity)
        calc ∏ i, |h (b i)| ≤ ∏ _i : Fin l, ‖h‖ :=
              Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
                rw [← Real.norm_eq_abs]; exact norm_le_pi_norm h (b i)
          _ = ‖h‖ ^ l := by simp
    _ = (d : ℝ) ^ l * ‖h‖ ^ l * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- `δ^l δ^{α − (k + l)} = δ^{α − k}`. -/
theorem pow_mul_rpow_sub_add {δ : ℝ} (hδ : 0 < δ) (α : ℝ) (k l : ℕ) :
    δ ^ l * δ ^ (α - ((k + l : ℕ) : ℝ)) = δ ^ (α - k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hδ]
  congr 1
  push_cast; ring

/-- **Discretized jets give close Taylor polynomials.** If two jets differ by at most
`L δ^{α−(k+l)}` in every coordinate of order `k + l`, `l ≤ n`, and `‖h‖ ≤ ρδ`, then their Taylor
polynomials of order `n` at increment `h` differ by at most `L δ^{α−k} e^{ρd}`. This is the
estimate `∑_l δ^{α−k−l} ‖h‖^l / l! ≲ δ^{α−k}` in the proof of Theorem 2.7.1 (p. 224). -/
theorem abs_jetTaylor_sub_le (J J' : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ) (n : ℕ)
    {k : ℕ} (a : Fin k → Fin d) (x x' h : Fin d → ℝ) {L δ ρ α : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hρ : 0 ≤ ρ) (hh : ‖h‖ ≤ ρ * δ)
    (hJ : ∀ l ≤ n, ∀ c : Fin (k + l) → Fin d,
      |J (k + l) c x - J' (k + l) c x'| ≤ L * δ ^ (α - ((k + l : ℕ) : ℝ))) :
    |jetTaylor J n a x h - jetTaylor J' n a x' h| ≤ L * δ ^ (α - k) * Real.exp (ρ * d) := by
  have hdiff : jetTaylor J n a x h - jetTaylor J' n a x' h =
      ∑ l ∈ Finset.range (n + 1), ((l.factorial : ℝ))⁻¹ *
        ∑ b : Fin l → Fin d, (∏ i, h (b i)) *
          (J (k + l) (consTuple l b a) x - J' (k + l) (consTuple l b a) x') := by
    unfold jetTaylor
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hdiff]
  have hδk : 0 ≤ L * δ ^ (α - k) := mul_nonneg hL (Real.rpow_nonneg hδ.le _)
  calc |∑ l ∈ Finset.range (n + 1), ((l.factorial : ℝ))⁻¹ *
        ∑ b : Fin l → Fin d, (∏ i, h (b i)) *
          (J (k + l) (consTuple l b a) x - J' (k + l) (consTuple l b a) x')|
      ≤ ∑ l ∈ Finset.range (n + 1), |((l.factorial : ℝ))⁻¹ *
        ∑ b : Fin l → Fin d, (∏ i, h (b i)) *
          (J (k + l) (consTuple l b a) x - J' (k + l) (consTuple l b a) x')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (n + 1), L * δ ^ (α - k) * ((ρ * d) ^ l / l.factorial) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hln : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 := abs_sum_prod_mul_le h
          (fun b => J (k + l) (consTuple l b a) x - J' (k + l) (consTuple l b a) x')
          (fun b => hJ l hln _)
        have h2 : (d : ℝ) ^ l * ‖h‖ ^ l * (L * δ ^ (α - ((k + l : ℕ) : ℝ))) ≤
            (d : ℝ) ^ l * (ρ * δ) ^ l * (L * δ ^ (α - ((k + l : ℕ) : ℝ))) := by
          gcongr
        have h3 : (d : ℝ) ^ l * (ρ * δ) ^ l * (L * δ ^ (α - ((k + l : ℕ) : ℝ))) =
            L * δ ^ (α - k) * (ρ * d) ^ l := by
          rw [← pow_mul_rpow_sub_add hδ α k l]; ring
        calc ((l.factorial : ℝ))⁻¹ * |∑ b : Fin l → Fin d, (∏ i, h (b i)) *
              (J (k + l) (consTuple l b a) x - J' (k + l) (consTuple l b a) x')|
            ≤ ((l.factorial : ℝ))⁻¹ * (L * δ ^ (α - k) * (ρ * d) ^ l) := by
              gcongr; exact h1.trans (h2.trans_eq h3)
          _ = L * δ ^ (α - k) * ((ρ * d) ^ l / l.factorial) := by ring
    _ = L * δ ^ (α - k) * ∑ l ∈ Finset.range (n + 1), (ρ * d) ^ l / l.factorial := by
        rw [Finset.mul_sum]
    _ ≤ L * δ ^ (α - k) * Real.exp (ρ * d) := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) _

end Jets

/-! ### Counting codes along a chain -/

section Counting

/-- **Counting codes along a chained sequence** (the counting step in the proof of Theorem 2.7.1,
p. 224, in abstract form). Let `κ j f` be the `j`-th column of the code of `f`. If the first
column ranges over a set of size at most `A ≥ 1` and every later column `j` ranges, given the
column of an earlier index `pred j`, over a set of size at most `B`, then the first `n` columns
take at most `A B^{n−1}` values. -/
theorem exists_finset_codes_of_chain {ι Z : Type*} (κ : ℕ → ι → Z) (𝓒 : Set ι) {m : ℕ}
    (T0 : Finset Z) {A : ℝ} (hA : 1 ≤ A) (hT0 : (T0.card : ℝ) ≤ A)
    (h0 : 0 < m → ∀ f ∈ 𝓒, κ 0 f ∈ T0) (pred : ℕ → ℕ) (hpred : ∀ j < m, 0 < j → pred j < j)
    (Nb : ℕ → Z → Finset Z) {B : ℕ} (hNb : ∀ j z, (Nb j z).card ≤ B)
    (hstep : ∀ j < m, 0 < j → ∀ f ∈ 𝓒, κ j f ∈ Nb j (κ (pred j) f)) :
    ∀ n ≤ m, ∃ T : Finset (Fin n → Z), (T.card : ℝ) ≤ A * (B : ℝ) ^ (n - 1) ∧
      ∀ f ∈ 𝓒, (fun i : Fin n => κ i f) ∈ T := by
  classical
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨{Fin.elim0}, ?_, fun f _ => ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, zero_tsub, pow_zero, mul_one]
      exact hA
    · simp only [Finset.mem_singleton]
      funext i; exact i.elim0
  | succ n ih =>
    intro hn
    obtain ⟨T, hTc, hT⟩ := ih (by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · refine ⟨T0.image (fun z => fun _ : Fin 1 => z), ?_, fun f hf => ?_⟩
      · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
        simpa using hT0
      · refine Finset.mem_image.2 ⟨κ 0 f, h0 (by omega) f hf, ?_⟩
        funext i
        rw [Fin.fin_one_eq_zero i]
        rfl
    · have hp := hpred n (by omega) hn0
      refine ⟨T.biUnion fun t => (Nb n (t ⟨pred n, hp⟩)).image (Fin.snoc t), ?_,
        fun f hf => ?_⟩
      · refine (Nat.cast_le.2 (Finset.card_biUnion_le_card_mul _ _ B fun t _ =>
          Finset.card_image_le.trans (hNb _ _))).trans ?_
        push_cast
        calc (T.card : ℝ) * B ≤ A * (B : ℝ) ^ (n - 1) * B := by gcongr
          _ = A * (B : ℝ) ^ (n + 1 - 1) := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn0, Nat.add_sub_cancel]
      · refine Finset.mem_biUnion.2 ⟨_, hT f hf, Finset.mem_image.2
          ⟨κ n f, hstep n (by omega) hn0 f hf, ?_⟩⟩
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · simp

/-- **Representatives of codes.** If the code `Φ f` of every `f ∈ 𝓖` lies in a finite set `T`,
then some subset `S ⊆ 𝓖` with `#S ≤ #T` contains, for every `f ∈ 𝓖`, a member with the same
code. -/
theorem exists_finset_reps {ι C : Type*} (Φ : ι → C) (𝓖 : Set ι) (T : Finset C)
    (hT : ∀ f ∈ 𝓖, Φ f ∈ T) :
    ∃ S : Finset ι, (↑S : Set ι) ⊆ 𝓖 ∧ S.card ≤ T.card ∧ ∀ f ∈ 𝓖, ∃ g ∈ S, Φ g = Φ f := by
  classical
  set T' := T.filter fun t => ∃ f ∈ 𝓖, Φ f = t
  let rep : T' → ι := fun t => (Finset.mem_filter.1 t.2).2.choose
  have hrep : ∀ t : T', rep t ∈ 𝓖 ∧ Φ (rep t) = t := fun t =>
    (Finset.mem_filter.1 t.2).2.choose_spec
  refine ⟨T'.attach.image rep, ?_, ?_, fun f hf => ?_⟩
  · intro g hg
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg
    exact (hrep t).1
  · exact Finset.card_image_le.trans ((Finset.card_attach).le.trans (Finset.card_filter_le _ _))
  · have ht : Φ f ∈ T' := Finset.mem_filter.2 ⟨hT f hf, f, hf, rfl⟩
    exact ⟨rep ⟨Φ f, ht⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), (hrep _).2⟩

end Counting

/-! ### Discretized jets -/

section Codes

variable {d : ℕ}

/-- The discretized jet at `x`: the integers `⌊J_n(c)(x)/η_n⌋`, `n ≤ m`, `c ∈ [d]^n` (the
matrix column `A_k f` of the proof of Theorem 2.7.1, p. 223, with mesh `η_n` in place of
`δ^{α−n}`). -/
noncomputable def jetCode (m : ℕ) (J : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ)
    (η : ℕ → ℝ) (x : Fin d → ℝ) : (Σ n : Fin (m + 1), Fin n → Fin d) → ℤ :=
  fun e => ⌊J e.1 e.2 x / η e.1⌋

/-- The jet decoded from a code `z`: `η_n z_{n,c}` for `n ≤ m`, `0` otherwise. -/
noncomputable def jetDecode (m : ℕ) (η : ℕ → ℝ) (z : (Σ n : Fin (m + 1), Fin n → Fin d) → ℤ) :
    (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ :=
  fun n c _ => if hn : n < m + 1 then η n * z ⟨⟨n, hn⟩, c⟩ else 0

theorem abs_sub_jetDecode_jetCode_le {m : ℕ} (J : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ)
    (η : ℕ → ℝ) (x x' : Fin d → ℝ) {n : ℕ} (hn : n ≤ m) (c : Fin n → Fin d) (hη : 0 < η n) :
    |J n c x - jetDecode m η (jetCode m J η x) n c x'| ≤ η n := by
  have hn' : n < m + 1 := Nat.lt_succ_of_le hn
  simp only [jetDecode, hn', dite_eq_left, jetCode]
  have h1 := Int.floor_le (J n c x / η n)
  have h2 := Int.lt_floor_add_one (J n c x / η n)
  rw [le_div_iff₀ hη] at h1
  rw [div_lt_iff₀ hη] at h2
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_sub_lt_of_jetCode_eq {m : ℕ} (J J' : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ)
    (η : ℕ → ℝ) (x x' : Fin d → ℝ) (h : jetCode m J η x = jetCode m J' η x') {n : ℕ}
    (hn : n ≤ m) (c : Fin n → Fin d) (hη : 0 < η n) :
    |J n c x - J' n c x'| < η n := by
  have hfl : ⌊J n c x / η n⌋ = ⌊J' n c x' / η n⌋ :=
    congrFun h ⟨⟨n, Nat.lt_succ_of_le hn⟩, c⟩
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
  rwa [← sub_div, abs_div, abs_of_pos hη, div_lt_one hη] at h1

/-- The number of integers in `[⌊−M/η⌋, ⌊M/η⌋]` is at most `2M/η + 2`. -/
theorem card_Icc_floor_le {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ((Finset.Icc ⌊-M / η⌋ ⌊M / η⌋).card : ℝ) ≤ 2 * M / η + 2 := by
  rw [Int.card_Icc]
  have h2 : (⌊M / η⌋ : ℝ) ≤ M / η := Int.floor_le _
  have h3 : -M / η - 1 < (⌊-M / η⌋ : ℝ) := by
    have := Int.lt_floor_add_one (-M / η); linarith
  have h4 : -M / η = -(M / η) := neg_div η M
  have h5 : 2 * M / η = 2 * (M / η) := mul_div_assoc 2 M η
  have h6 : 0 ≤ M / η := div_nonneg hM hη.le
  by_cases hlh : ⌊-M / η⌋ ≤ ⌊M / η⌋ + 1
  · have h1 : ((⌊M / η⌋ + 1 - ⌊-M / η⌋).toNat : ℝ) = ((⌊M / η⌋ + 1 - ⌊-M / η⌋ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h1]; push_cast; rw [h5]; linarith
  · have : (⌊M / η⌋ + 1 - ⌊-M / η⌋).toNat = 0 := by omega
    rw [this, Nat.cast_zero]; linarith

end Codes

/-! ### Theorem 2.7.1: nets for jet classes -/

section JetNet

variable {d : ℕ}

/-- **Theorem 2.7.1, the counting argument** (pp. 223–224), for a jet class on any set `A` with a
chained net. Let `x₀, …, x_{p−1} ∈ A` be a `δ`-net of `A` (`0 < δ ≤ 1`, sup norm) in which every
`x_j`, `j > 0`, lies within `2δ` of an earlier point, and let `m < α`, `M ≥ 0`, `L > 0`. Then
every subclass `𝓖` of `jetClass A m α M L` has a uniform `(2 + e^d) L δ^α`-net on `A` of at
most `(2M/(Lδ^α) + 2)^N ((2K + 1)^N)^{p−1}` of its own members, where `N = ∑_{n ≤ m} d^n` is
the number of jet coordinates and `K = ⌈2^α + e^{2d}⌉`.

The proof is the book's: the codes `⌊J_n(c)(x_i)/(Lδ^{α−n})⌋` of a member determine it up to
`(2 + e^d) Lδ^α` on `A` (Taylor expansion at the nearest net point), the first column of codes
takes at most `(2M/(Lδ^α) + 2)^N` values, and each later column is determined, up to
`(2K + 1)^N` choices, by the column of a chain predecessor (Taylor expansion of every jet
coordinate). The mesh `Lδ^{α−n}` (the book: `δ^{α−n}`) makes the bound invariant under scaling
of `M` and `L`. -/
theorem exists_supNet_jetClass {A : Set (Fin d → ℝ)} {m : ℕ} {α M L : ℝ} (hα : (m : ℝ) < α)
    (hM : 0 ≤ M) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : ℕ → Fin d → ℝ} {p : ℕ}
    (hxA : ∀ i < p, x i ∈ A) (hnet : ∀ y ∈ A, ∃ i < p, ‖y - x i‖ ≤ δ)
    (hchain : ∀ j < p, 0 < j → ∃ i < j, ‖x i - x j‖ ≤ 2 * δ)
    {𝓖 : Set ((Fin d → ℝ) → ℝ)} (h𝓖 : 𝓖 ⊆ jetClass A m α M L) :
    ∃ S : Finset ((Fin d → ℝ) → ℝ), (↑S : Set ((Fin d → ℝ) → ℝ)) ⊆ 𝓖 ∧
      (S.card : ℝ) ≤ (2 * M / (L * δ ^ α) + 2) ^ Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) *
        (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^
          Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) : ℕ) : ℝ) ^ (p - 1) ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, ∀ y ∈ A, |f y - g y| ≤ (2 + Real.exp d) * L * δ ^ α := by
  classical
  set ι := Σ n : Fin (m + 1), Fin n → Fin d
  set N := Fintype.card ι
  set K₀ : ℝ := 2 ^ α + Real.exp (2 * d) with hK₀
  set K : ℕ := ⌈K₀⌉₊ with hK
  set η : ℕ → ℝ := fun n => L * δ ^ (α - n) with hηdef
  have hη : ∀ n, 0 < η n := fun n => mul_pos hL (Real.rpow_pos_of_pos hδ _)
  have hηge : ∀ n : ℕ, L * δ ^ α ≤ η n := fun n => by
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  -- chosen jets
  let Jof : ((Fin d → ℝ) → ℝ) → (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ := fun f =>
    if h : f ∈ jetClass A m α M L then h.choose else fun _ _ _ => 0
  have hJof : ∀ f ∈ 𝓖, (∀ y ∈ A, Jof f 0 Fin.elim0 y = f y) ∧
      (∀ n ≤ m, ∀ c : Fin n → Fin d, ∀ y ∈ A, |Jof f n c y| ≤ M) ∧
      ∀ k ≤ m, ∀ a : Fin k → Fin d, ∀ y ∈ A, ∀ z ∈ A,
        |Jof f k a z - jetTaylor (Jof f) (m - k) a y (z - y)| ≤ L * ‖z - y‖ ^ (α - k) := by
    intro f hf
    have h := h𝓖 hf
    simp only [Jof, h, dite_eq_left]
    exact h.choose_spec
  -- codes along the net
  let κ : ℕ → ((Fin d → ℝ) → ℝ) → ι → ℤ := fun j f => jetCode m (Jof f) η (x j)
  let pred : ℕ → ℕ := fun j =>
    if h : ∃ i < j, ‖x i - x j‖ ≤ 2 * δ then h.choose else 0
  have hpred : ∀ j < p, 0 < j → pred j < j ∧ ‖x (pred j) - x j‖ ≤ 2 * δ := by
    intro j hj hj0
    have h := hchain j hj hj0
    simp only [pred, h, dite_eq_left]
    exact h.choose_spec
  let P : ℕ → (ι → ℤ) → ι → ℝ := fun j z e =>
    jetTaylor (jetDecode m η z) (m - e.1) e.2 (x (pred j)) (x j - x (pred j))
  let Nb : ℕ → (ι → ℤ) → Finset (ι → ℤ) := fun j z =>
    Fintype.piFinset fun e : ι =>
      Finset.Icc (⌊P j z e / η e.1⌋ - K) (⌊P j z e / η e.1⌋ + K)
  have hNb : ∀ j z, (Nb j z).card ≤ (2 * K + 1) ^ N := by
    intro j z
    refine le_of_eq ?_
    simp only [Nb, Fintype.card_piFinset, Int.card_Icc]
    rw [Finset.prod_congr rfl fun e _ => (show (⌊P j z e / η e.1⌋ + K + 1 -
      (⌊P j z e / η e.1⌋ - K)).toNat = 2 * K + 1 by omega)]
    rw [Finset.prod_const, Finset.card_univ]
  set T0 : Finset (ι → ℤ) := Fintype.piFinset fun e : ι =>
    Finset.Icc ⌊-M / η e.1⌋ ⌊M / η e.1⌋ with hT0def
  have hT0 : (T0.card : ℝ) ≤ (2 * M / (L * δ ^ α) + 2) ^ N := by
    rw [hT0def, Fintype.card_piFinset, Nat.cast_prod]
    calc ∏ e : ι, ((Finset.Icc ⌊-M / η e.1⌋ ⌊M / η e.1⌋).card : ℝ)
        ≤ ∏ _e : ι, (2 * M / (L * δ ^ α) + 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun e _ => ?_
          refine (card_Icc_floor_le hM (hη _)).trans ?_
          have := hηge e.1
          have : 0 < L * δ ^ α := mul_pos hL (Real.rpow_pos_of_pos hδ _)
          gcongr
      _ = (2 * M / (L * δ ^ α) + 2) ^ N := by rw [Finset.prod_const, Finset.card_univ]
  have hA1 : (1 : ℝ) ≤ (2 * M / (L * δ ^ α) + 2) ^ N := by
    have : 0 ≤ 2 * M / (L * δ ^ α) := by positivity
    exact one_le_pow₀ (by linarith)
  have h0 : 0 < p → ∀ f ∈ 𝓖, κ 0 f ∈ T0 := by
    intro hp f hf
    refine Fintype.mem_piFinset.2 fun e => Finset.mem_Icc.2 ?_
    have hb := (hJof f hf).2.1 e.1 (Nat.lt_succ_iff.1 e.1.2) e.2 (x 0) (hxA 0 hp)
    constructor
    · exact Int.floor_mono (div_le_div_of_nonneg_right (neg_le_of_abs_le hb) (hη _).le)
    · exact Int.floor_mono (div_le_div_of_nonneg_right (le_of_abs_le hb) (hη _).le)
  have hstep : ∀ j < p, 0 < j → ∀ f ∈ 𝓖, κ j f ∈ Nb j (κ (pred j) f) := by
    intro j hj hj0 f hf
    obtain ⟨hpj, hpd⟩ := hpred j hj hj0
    have hxj := hxA j hj
    have hxi := hxA (pred j) (hpj.trans hj)
    refine Fintype.mem_piFinset.2 fun e => Finset.mem_Icc.2 ?_
    obtain ⟨n, a⟩ := e
    have hn : (n : ℕ) ≤ m := Nat.lt_succ_iff.1 n.2
    have hnα : 0 < α - ((n : ℕ) : ℝ) := by
      have : ((n : ℕ) : ℝ) ≤ m := by exact_mod_cast hn
      linarith
    have hh : ‖x j - x (pred j)‖ ≤ 2 * δ := by rw [norm_sub_rev]; exact hpd
    -- the Taylor remainder of the jet coordinate
    have h1 := (hJof f hf).2.2 n hn a (x (pred j)) hxi (x j) hxj
    have h1' : L * ‖x j - x (pred j)‖ ^ (α - ((n : ℕ) : ℝ)) ≤ 2 ^ α * η n := by
      calc L * ‖x j - x (pred j)‖ ^ (α - ((n : ℕ) : ℝ))
          ≤ L * (2 * δ) ^ (α - ((n : ℕ) : ℝ)) := by
            gcongr
          _ = L * (2 ^ (α - ((n : ℕ) : ℝ)) * δ ^ (α - ((n : ℕ) : ℝ))) := by
            rw [Real.mul_rpow (by norm_num) hδ.le]
          _ ≤ L * (2 ^ α * δ ^ (α - ((n : ℕ) : ℝ))) := by
            gcongr
            · norm_num
            · have := Nat.cast_nonneg (α := ℝ) (n : ℕ); linarith
          _ = 2 ^ α * η n := by simp only [hηdef]; ring
    -- the discretization error
    have h2 := abs_jetTaylor_sub_le (Jof f) (jetDecode m η (κ (pred j) f)) (m - n) a
      (x (pred j)) (x (pred j)) (x j - x (pred j)) hL.le hδ (by norm_num : (0 : ℝ) ≤ 2) hh
      (fun l hl c => abs_sub_jetDecode_jetCode_le (Jof f) η _ _ (by omega) c (hη _))
    have htot : |Jof f n a (x j) - P j (κ (pred j) f) ⟨n, a⟩| ≤ K₀ * η n := by
      have : |Jof f n a (x j) - P j (κ (pred j) f) ⟨n, a⟩| ≤
          |Jof f n a (x j) - jetTaylor (Jof f) (m - n) a (x (pred j)) (x j - x (pred j))| +
          |jetTaylor (Jof f) (m - n) a (x (pred j)) (x j - x (pred j)) -
            P j (κ (pred j) f) ⟨n, a⟩| := abs_sub_le _ _ _
      have h2' : L * δ ^ (α - ((n : ℕ) : ℝ)) * Real.exp (2 * d) = Real.exp (2 * d) * η n := by
        simp only [hηdef]; ring
      simp only [P] at this ⊢
      rw [hK₀]
      linarith
    have hfl := abs_floor_div_sub_le (hη n) htot
    rw [mul_div_assoc, div_self (hη n).ne', mul_one, ← hK] at hfl
    simp only [κ, jetCode] at hfl ⊢
    constructor <;> linarith [(abs_le.1 hfl).1, (abs_le.1 hfl).2]
  obtain ⟨T, hTc, hT⟩ := exists_finset_codes_of_chain κ 𝓖 T0 hA1 hT0 h0 pred
    (fun j hj hj0 => (hpred j hj hj0).1) Nb hNb hstep p le_rfl
  obtain ⟨S, hS𝓖, hScard, hSrep⟩ := exists_finset_reps (fun f (i : Fin p) => κ i f) 𝓖 T hT
  refine ⟨S, hS𝓖, (Nat.cast_le.2 hScard).trans hTc, fun f hf => ?_⟩
  obtain ⟨g, hg, hgf⟩ := hSrep f hf
  refine ⟨g, hg, fun y hy => ?_⟩
  obtain ⟨i, hi, hyi⟩ := hnet y hy
  have hxi := hxA i hi
  have hcode : κ i f = κ i g := (congrFun hgf ⟨i, hi⟩).symm
  have hfJ := hJof f hf
  have hgJ := hJof g (hS𝓖 hg)
  have hrf := hfJ.2.2 0 (Nat.zero_le _) Fin.elim0 (x i) hxi y hy
  have hrg := hgJ.2.2 0 (Nat.zero_le _) Fin.elim0 (x i) hxi y hy
  rw [hfJ.1 y hy] at hrf
  rw [hgJ.1 y hy] at hrg
  simp only [Nat.cast_zero, sub_zero, Nat.sub_zero] at hrf hrg
  have hpow : L * ‖y - x i‖ ^ α ≤ L * δ ^ α := by
    have : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
    gcongr
  have h3 := abs_jetTaylor_sub_le (Jof f) (Jof g) m (Fin.elim0 : Fin 0 → Fin d) (x i) (x i)
    (y - x i) hL.le hδ zero_le_one (by rw [one_mul]; exact hyi)
    (fun l hl c => (abs_sub_lt_of_jetCode_eq (Jof f) (Jof g) η (x i) (x i) hcode
      (by omega) c (hη _)).le)
  simp only [Nat.cast_zero, sub_zero, one_mul] at h3
  have : |f y - g y| ≤ |f y - jetTaylor (Jof f) m Fin.elim0 (x i) (y - x i)| +
      |g y - jetTaylor (Jof g) m Fin.elim0 (x i) (y - x i)| +
      |jetTaylor (Jof f) m Fin.elim0 (x i) (y - x i) -
        jetTaylor (Jof g) m Fin.elim0 (x i) (y - x i)| := by
    calc |f y - g y| = |(f y - jetTaylor (Jof f) m Fin.elim0 (x i) (y - x i)) -
          (g y - jetTaylor (Jof g) m Fin.elim0 (x i) (y - x i)) +
          (jetTaylor (Jof f) m Fin.elim0 (x i) (y - x i) -
            jetTaylor (Jof g) m Fin.elim0 (x i) (y - x i))| := by ring_nf
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
  nlinarith

end JetNet

/-! ### Theorem 2.7.1 for jet classes on connected subsets of a box -/

section JetBox

variable {d : ℕ}

/-- **Chained grid nets of a connected subset of a box** (the net of the proof of Theorem 2.7.1,
p. 223). If `A ⊆ ℝ^d` is preconnected and `|xᵢ − cᵢ| ≤ R` for all `x ∈ A` and all coordinates,
then for every `δ > 0` there are `p ≤ (2R/δ + 2)^d` points `x₀, …, x_{p−1} ∈ A` forming a `δ`-net
of `A` (sup norm) in which every `x_j`, `j > 0`, lies within `2δ` of an earlier point. -/
theorem exists_chained_net_box {A : Set (Fin d → ℝ)} (hAc : IsPreconnected A) {c : Fin d → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ x ∈ A, ∀ i, |x i - c i| ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : ℕ → Fin d → ℝ) (p : ℕ), (p : ℝ) ≤ (2 * R / δ + 2) ^ d ∧ (∀ i < p, x i ∈ A) ∧
      (∀ y ∈ A, ∃ i < p, ‖y - x i‖ ≤ δ) ∧ ∀ j < p, 0 < j → ∃ i < j, ‖x i - x j‖ ≤ 2 * δ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, 0, by simp only [Nat.cast_zero]; positivity, fun i hi => absurd hi
      (Nat.not_lt_zero _), fun y hy => absurd hy (notMem_empty y), fun j hj => absurd hj
      (Nat.not_lt_zero _)⟩
  set A' := (fun x => x - c) '' A with hA'def
  have hA' : ∀ x ∈ A', ∀ i, |x i| ≤ R := by
    rintro _ ⟨a, ha, rfl⟩ i
    simpa using hA a ha i
  have hA'c : IsPreconnected A' := hAc.image _ (continuous_sub_right c).continuousOn
  have : PreconnectedSpace A' := isPreconnected_iff_preconnectedSpace.1 hA'c
  have : Nonempty A' := (hne.image _).to_subtype
  obtain ⟨S0, hS0c, hS0⟩ := exists_net_of_subset_box hR hA' hδ
  obtain ⟨x', hx'net, hx'ch⟩ := exists_chained_net hS0
  refine ⟨fun i => (x' i : Fin d → ℝ) + c, S0.card, hS0c, fun i _ => ?_, fun y hy => ?_,
    fun j hj hj0 => ?_⟩
  · obtain ⟨a, ha, h⟩ := (x' i).2
    simp only
    rw [← h, sub_add_cancel]
    exact ha
  · obtain ⟨i, hi, hd⟩ := hx'net ⟨y - c, y, hy, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm] at hd
    simp only at hd ⊢
    rwa [sub_add_eq_sub_sub, sub_right_comm]
  · obtain ⟨i, hi, hd⟩ := hx'ch j hj hj0
    refine ⟨i, hi, ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm] at hd
    simpa only [add_sub_add_right_eq_sub] using hd

/-- **Theorem 2.7.1 for jet classes** (p. 223), on a preconnected subset `A` of a box
`c + [−R, R]^d` (sup norm). For `m < α`, `M ≥ 0`, `L > 0` and `0 < δ ≤ 1`, every subclass `𝓖` of
`jetClass A m α M L` has a uniform `(2 + e^d) L δ^α`-net on `A` of at most
`(2M/(Lδ^α) + 2)^N · ((2K + 1)^N)^{(2R/δ + 2)^d}` of its own members, where
`N = ∑_{n ≤ m} d^n` and `K = ⌈2^α + e^{2d}⌉`. With `ε = (2 + e^d) L δ^α` this is
`log N(ε, 𝓖, ‖·‖_∞) ≲ log(1/ε) + (L/ε)^{d/α}`, the book's order.

Deviations (library's own): the number of net points is bounded by the box count
`(2R/δ + 2)^d` rather than by `λ(X¹)/δ^d`, and the constants are explicit. -/
theorem exists_supNet_jetClass_box {A : Set (Fin d → ℝ)} (hAc : IsPreconnected A)
    {c : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R) (hA : ∀ x ∈ A, ∀ i, |x i - c i| ≤ R) {m : ℕ}
    {α M L : ℝ} (hα : (m : ℝ) < α) (hM : 0 ≤ M) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {𝓖 : Set ((Fin d → ℝ) → ℝ)} (h𝓖 : 𝓖 ⊆ jetClass A m α M L) :
    ∃ S : Finset ((Fin d → ℝ) → ℝ), (↑S : Set ((Fin d → ℝ) → ℝ)) ⊆ 𝓖 ∧
      (S.card : ℝ) ≤ (2 * M / (L * δ ^ α) + 2) ^ Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) *
        (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^
          Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) : ℕ) : ℝ) ^ ((2 * R / δ + 2) ^ d) ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, ∀ y ∈ A, |f y - g y| ≤ (2 + Real.exp d) * L * δ ^ α := by
  obtain ⟨x, p, hp, hxA, hnet, hch⟩ := exists_chained_net_box hAc hR hA hδ
  obtain ⟨S, hS𝓖, hSc, hSnet⟩ := exists_supNet_jetClass hα hM hL hδ hδ1 hxA hnet hch h𝓖
  refine ⟨S, hS𝓖, hSc.trans ?_, hSnet⟩
  set B : ℕ := (2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^
    Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d)
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (B : ℝ) ^ (p - 1) ≤ (B : ℝ) ^ p := pow_le_pow_right₀ hB (Nat.sub_le _ _)
    _ = (B : ℝ) ^ (p : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB hp

end JetBox

/-! ### From Hölder classes to jets: Taylor's theorem -/

section Taylor

variable {d : ℕ}

/-- **Expansion of a multilinear form in its leading arguments.** For a continuous multilinear
form `Φ` on `(ℝ^d)^{k+l}`,
`Φ(h, …, h, w) = ∑_{b ∈ [d]^l} h_{b₁} ⋯ h_{b_l} Φ(e_{b₁}, …, e_{b_l}, w)`, `e_j` the standard
basis. -/
theorem continuousMultilinearMap_consTuple_const {k : ℕ} : ∀ (l : ℕ)
    (Φ : ContinuousMultilinearMap ℝ (fun _ : Fin (k + l) => Fin d → ℝ) ℝ) (h : Fin d → ℝ)
    (w : Fin k → Fin d → ℝ),
    Φ (consTuple l (fun _ => h) w) =
      ∑ b : Fin l → Fin d, (∏ i, h (b i)) * Φ (consTuple l (fun i => Pi.single (b i) 1) w)
  | 0, Φ, h, w => by simp [consTuple]
  | l + 1, Φ, h, w => by
    classical
    have e1 : Φ (consTuple (l + 1) (fun _ => h) w) =
        Φ.curryLeft h (consTuple l (fun _ => h) w) := rfl
    have hc : Φ.curryLeft h = ∑ j, h j • Φ.curryLeft (Pi.single j 1) := by
      calc Φ.curryLeft h = Φ.curryLeft (∑ j, h j • Pi.single j 1) :=
            congrArg _ (pi_eq_sum_univ' h)
        _ = ∑ j, h j • Φ.curryLeft (Pi.single j 1) := by simp only [map_sum, map_smul]
    rw [e1, hc, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    simp_rw [continuousMultilinearMap_consTuple_const l _ h w]
    rw [← (Fin.consEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, ContinuousMultilinearMap.curryLeft_apply]
    rw [← mul_assoc]
    rfl

/-- **Taylor's theorem with a bound on the increment of the top derivative.** Let
`g₀, …, g_n : ℝ → ℝ` with `g_l' = g_{l+1}` on `[0, 1]` for `l < n`, and
`|g_n(t) − g_n(0)| ≤ B` on `[0, 1]`. Then `|g₀(t) − ∑_{l ≤ n} g_l(0) t^l / l!| ≤ B` on
`[0, 1]`. -/
theorem abs_sub_taylor_le_of_hasDerivAt : ∀ (n : ℕ) (g : ℕ → ℝ → ℝ)
    (_hg : ∀ l < n, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g l) (g (l + 1) t) t) {B : ℝ}
    (_hB : ∀ t ∈ Icc (0 : ℝ) 1, |g n t - g n 0| ≤ B),
    ∀ t ∈ Icc (0 : ℝ) 1,
      |g 0 t - ∑ l ∈ Finset.range (n + 1), g l 0 * t ^ l / l.factorial| ≤ B
  | 0, g, _, B, hB => fun t ht => by simpa using hB t ht
  | n + 1, g, hg, B, hB => fun t ht => by
    have IH := abs_sub_taylor_le_of_hasDerivAt n (fun l => g (l + 1))
      (fun l hl t ht => hg (l + 1) (by omega) t ht) hB
    set R : ℝ → ℝ := fun s =>
      g 0 s - ∑ l ∈ Finset.range (n + 1 + 1), g l 0 * s ^ l / l.factorial with hRdef
    set R' : ℝ → ℝ := fun s =>
      g 1 s - ∑ l ∈ Finset.range (n + 1), g (l + 1) 0 * s ^ l / l.factorial with hR'def
    have hsplit : ∀ s, ∑ l ∈ Finset.range (n + 1 + 1), g l 0 * s ^ l / l.factorial =
        g 0 0 + ∑ l ∈ Finset.range (n + 1),
          g (l + 1) 0 * s ^ (l + 1) / (l + 1).factorial := by
      intro s
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      ring
    have hR : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt R (R' s) s := by
      intro s hs
      have h0 := hg 0 (by omega) s hs
      have hsum : HasDerivAt (fun s => g 0 0 + ∑ l ∈ Finset.range (n + 1),
          g (l + 1) 0 * s ^ (l + 1) / (l + 1).factorial)
          (∑ l ∈ Finset.range (n + 1), g (l + 1) 0 * s ^ l / l.factorial) s := by
        refine (HasDerivAt.fun_sum fun l _ => ?_).const_add _
        have := ((hasDerivAt_pow (l + 1) s).const_mul (g (l + 1) 0)).div_const
          ((l + 1).factorial : ℝ)
        convert this using 1
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      have hfun : R = fun s => g 0 s - (g 0 0 + ∑ l ∈ Finset.range (n + 1),
          g (l + 1) 0 * s ^ (l + 1) / (l + 1).factorial) := by
        funext s; simp only [hRdef, hsplit]
      rw [hfun]
      exact h0.sub hsum
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := R) (f' := R') (C := B)
      (fun s hs => (hR s hs).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact IH s (Ico_subset_Icc_self hs)) t ht
    have hR0 : R 0 = 0 := by
      simp only [hRdef, hsplit]
      simp
    rw [hR0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
    exact hmvt.trans (by nlinarith [ht.2])

/-- **Differentiating an iterated derivative along a line.** If `f` is `C^m` on an open set `U`,
`j < m` and `x + t h ∈ U`, then `s ↦ D^j f(x + s h)(v)` has derivative `D^{j+1} f(x + t h)(h, v)`
at `t`. -/
theorem hasDerivAt_iteratedFDeriv_line {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {f : (Fin d → ℝ) → ℝ} {m : ℕ} (hf : ContDiffOn ℝ m f U) {j : ℕ} (hj : j < m)
    {x h : Fin d → ℝ} {t : ℝ} (hz : x + t • h ∈ U) (v : Fin j → Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (x + s • h) v)
      (iteratedFDeriv ℝ (j + 1) f (x + t • h) (Fin.cons h v)) t := by
  have hd : DifferentiableOn ℝ (iteratedFDeriv ℝ j f) U :=
    (hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn).congr
      fun z hz => (iteratedFDerivWithin_of_isOpen j hU hz).symm
  have hF : HasFDerivAt (iteratedFDeriv ℝ j f)
      (fderiv ℝ (iteratedFDeriv ℝ j f) (x + t • h)) (x + t • h) :=
    ((hd _ hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have := (hF.continuousMultilinear_apply_const v).comp_hasDerivAt t hline
  convert this using 1
  · rfl
  · rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- The iterated partial derivative `∂_{c₁} ⋯ ∂_{c_n} f(x) = D^n f(x)(e_{c₁}, …, e_{c_n})`. -/
noncomputable def iteratedPartial (n : ℕ) (c : Fin n → Fin d) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  iteratedFDeriv ℝ n f x (fun i => Pi.single (c i) 1)

/-- **The Hölder ball** `C^α(U)` of §2.7.1 (p. 222), in coordinates. For any natural `m < α`
(`m = α̲`, the greatest integer strictly smaller than `α`, gives the book's class; for
`m < α − 1` the class degenerates, but the statements still hold), the functions
`f : ℝ^d → ℝ` that are `m` times continuously differentiable on `U` with all partial derivatives
of order `≤ m` bounded by `M` on `U` and all partial derivatives of order `m` Hölder of order
`α − m` with constant `L`: `|∂_c f(x) − ∂_c f(y)| ≤ L ‖x − y‖^{α−m}` on `U`.

Deviations: the book bounds the sum of the two maxima by one (`‖f‖_α ≤ 1`, so `M, L ≤ 1`) and
measures `‖x − y‖` in the Euclidean norm; here `M` and `L` are separate and `‖·‖` is the sup norm
(a Euclidean Hölder constant `L` gives the constant `d^{(α−m)/2} L` here). Partial derivatives
are indexed by ordered tuples of directions `c ∈ [d]^n`; for `C^m` functions they depend only on
the multi-index of `c` (symmetry of derivatives), as in the book. -/
def holderBall (U : Set (Fin d → ℝ)) (m : ℕ) (α M L : ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ContDiffOn ℝ m f U ∧
    (∀ n ≤ m, ∀ c : Fin n → Fin d, ∀ x ∈ U, |iteratedPartial n c f x| ≤ M) ∧
    ∀ c : Fin m → Fin d, ∀ x ∈ U, ∀ y ∈ U,
      |iteratedPartial m c f x - iteratedPartial m c f y| ≤ L * ‖x - y‖ ^ (α - m)}

/-- **Taylor's theorem for the Hölder ball** (the expansions in the proof of Theorem 2.7.1,
p. 224). On an open convex set `U`, every member of `holderBall U m α M L` (`m < α`, `L ≥ 0`)
lies in `jetClass U m α M ((d + 1)^m L)`, with the jet of its iterated partial derivatives:
`|∂_a f(y) − ∑_{l ≤ m−k} (1/l!) ∑_b (y − x)_{b₁} ⋯ (y − x)_{b_l} ∂_{(b,a)} f(x)|
≤ (d + 1)^m L ‖y − x‖^{α−k}` for every `a ∈ [d]^k`, `k ≤ m`. -/
theorem holderBall_subset_jetClass {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUc : Convex ℝ U)
    {m : ℕ} {α M L : ℝ} (hα : (m : ℝ) < α) (hL : 0 ≤ L) :
    holderBall U m α M L ⊆ jetClass U m α M ((d + 1) ^ m * L) := by
  rintro f ⟨hf, hb, hH⟩
  refine ⟨fun n c x => iteratedPartial n c f x, fun x _ => ?_, hb, ?_⟩
  · simp [iteratedPartial]
  intro k hk a x hx y hy
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  set h := y - x with hhdef
  set w : Fin k → Fin d → ℝ := fun i => Pi.single (a i) 1 with hwdef
  set g : ℕ → ℝ → ℝ := fun l t =>
    iteratedFDeriv ℝ (k + l) f (x + t • h) (consTuple l (fun _ => h) w) with hgdef
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U := fun t ht => hUc.add_smul_sub_mem hx hy ht
  have hg : ∀ l < n, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g l) (g (l + 1) t) t := fun l hl t ht =>
    hasDerivAt_iteratedFDeriv_line hU hf (by omega : k + l < k + n) (hseg t ht) _
  have hexp : ∀ l t, g l t = ∑ b : Fin l → Fin d,
      (∏ i, h (b i)) * iteratedPartial (k + l) (consTuple l b a) f (x + t • h) := by
    intro l t
    simp only [hgdef]
    rw [continuousMultilinearMap_consTuple_const]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hwdef, consTuple_comp (fun j : Fin d => (Pi.single j 1 : Fin d → ℝ))]
    rfl
  have hβ : 0 ≤ α - ((k + n : ℕ) : ℝ) := by linarith
  have hBnd : ∀ t ∈ Icc (0 : ℝ) 1,
      |g n t - g n 0| ≤ (d + 1) ^ (k + n) * L * ‖h‖ ^ (α - k) := by
    intro t ht
    rw [hexp, hexp, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    have hpt : ∀ b : Fin n → Fin d, |iteratedPartial (k + n) (consTuple n b a) f (x + t • h) -
        iteratedPartial (k + n) (consTuple n b a) f (x + (0 : ℝ) • h)| ≤
        L * ‖h‖ ^ (α - ((k + n : ℕ) : ℝ)) := by
      intro b
      refine (hH _ _ (hseg t ht) _ (hseg 0 ⟨le_rfl, zero_le_one⟩)).trans ?_
      simp only [zero_smul, add_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      gcongr
      calc |t| * ‖h‖ ≤ 1 * ‖h‖ := by
            gcongr
            rw [abs_of_nonneg ht.1]; exact ht.2
        _ = ‖h‖ := one_mul _
    refine (abs_sum_prod_mul_le h _ hpt).trans ?_
    have hpow : ‖h‖ ^ n * ‖h‖ ^ (α - ((k + n : ℕ) : ℝ)) = ‖h‖ ^ (α - k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add' (norm_nonneg _)]
      · congr 1; push_cast; ring
      · have := Nat.cast_nonneg (α := ℝ) n
        push_cast at hα ⊢; linarith
    have hdn : (d : ℝ) ^ n ≤ (d + 1) ^ (k + n) := by
      calc (d : ℝ) ^ n ≤ (d + 1) ^ n := by gcongr; linarith
        _ ≤ (d + 1) ^ (k + n) := pow_le_pow_right₀ (by linarith) (by omega)
    calc (d : ℝ) ^ n * ‖h‖ ^ n * (L * ‖h‖ ^ (α - ((k + n : ℕ) : ℝ)))
        = (d : ℝ) ^ n * L * ‖h‖ ^ (α - k) := by rw [← hpow]; ring
      _ ≤ (d + 1) ^ (k + n) * L * ‖h‖ ^ (α - k) := by gcongr
  have key := abs_sub_taylor_le_of_hasDerivAt n g hg hBnd 1 ⟨zero_le_one, le_rfl⟩
  have hg01 : g 0 1 = iteratedPartial k a f y := by
    simp only [hgdef, one_smul, hhdef, add_sub_cancel]
    rfl
  have hsum : ∑ l ∈ Finset.range (n + 1), g l 0 * 1 ^ l / l.factorial =
      jetTaylor (fun n c x => iteratedPartial n c f x) n a x h := by
    unfold jetTaylor
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hexp]
    simp only [zero_smul, add_zero, one_pow, mul_one]
    ring
  rw [hg01, hsum] at key
  simpa only [Nat.cast_add, Nat.cast_one] using key

end Taylor

/-! ### Theorem 2.7.1 and Corollary 2.7.2 for Hölder balls -/

section HolderTheorems

variable {d : ℕ}

theorem jetClass_mono {A A' : Set (Fin d → ℝ)} (hA : A ⊆ A') {m : ℕ} {α M M' L L' : ℝ}
    (hM : M ≤ M') (hL : L ≤ L') : jetClass A' m α M L ⊆ jetClass A m α M' L' := by
  rintro f ⟨J, h0, hb, ht⟩
  refine ⟨J, fun x hx => h0 x (hA hx), fun n hn c x hx => (hb n hn c x (hA hx)).trans hM,
    fun k hk a x hx y hy => (ht k hk a x (hA hx) y (hA hy)).trans ?_⟩
  gcongr

/-- **Theorem 2.7.1** (Hölder space, p. 223), for every `α > 0`. Let `U` be an open convex subset
of the box `c + [−R, R]^d` and `m < α` any natural number (`m = α̲` is the book's case). For
`M ≥ 0`, `L > 0`, `0 < δ ≤ 1`, every subclass `𝓖` of the Hölder ball `holderBall U m α M L`
has a uniform `ε`-net on `U`, `ε = (2 + e^d)(d + 1)^m L δ^α`, of at most
`(2M/(L'δ^α) + 2)^N · ((2K + 1)^N)^{(2R/δ + 2)^d}` of its own members, where
`L' = (d + 1)^m L`, `N = ∑_{n ≤ m} d^n` and `K = ⌈2^α + e^{2d}⌉`. In entropy form,
`log N(ε, 𝓖, ‖·‖_∞) ≲ log(1/ε) + (1/ε)^{d/α}`, the book's order.

Deviations (library's own): the Hölder ball is defined in coordinates with the sup norm and
separate bounds `M`, `L` (`holderBall`); `U` is open (the book reduces a convex `X` with nonempty
interior to its interior, p. 223); the box count `(2R/δ + 2)^d` replaces `λ(X¹)/δ^d`; the
constants are explicit. The proof is the book's, through `holderBall_subset_jetClass` and
`exists_supNet_jetClass_box`. -/
theorem exists_supNet_holderBall_box {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUc : Convex ℝ U)
    {c : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R) (hUR : ∀ x ∈ U, ∀ i, |x i - c i| ≤ R) {m : ℕ}
    {α M L : ℝ} (hα : (m : ℝ) < α) (hM : 0 ≤ M) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {𝓖 : Set ((Fin d → ℝ) → ℝ)} (h𝓖 : 𝓖 ⊆ holderBall U m α M L) :
    ∃ S : Finset ((Fin d → ℝ) → ℝ), (↑S : Set ((Fin d → ℝ) → ℝ)) ⊆ 𝓖 ∧
      (S.card : ℝ) ≤ (2 * M / ((d + 1) ^ m * L * δ ^ α) + 2) ^
          Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) *
        (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^
          Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) : ℕ) : ℝ) ^ ((2 * R / δ + 2) ^ d) ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, ∀ y ∈ U, |f y - g y| ≤ (2 + Real.exp d) * ((d + 1) ^ m * L) * δ ^ α :=
  exists_supNet_jetClass_box hUc.isPreconnected hR hUR hα hM (by positivity) hδ hδ1
    (h𝓖.trans (holderBall_subset_jetClass hU hUc hα hL.le))

/-- The bound of Corollary 2.7.2 in the scale `u` (`u = 4(2 + e^d) s/ε` below):
`(2u + 2)^N · ((2K + 1)^N)^{(2R u^{1/α} + 2)^d}`, `N = ∑_{n ≤ m} d^n`, `K = ⌈2^α + e^{2d}⌉`. -/
noncomputable def jetBracketBound (d m : ℕ) (α R u : ℝ) : ℝ :=
  (2 * u + 2) ^ Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) *
    (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^
      Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) : ℕ) : ℝ) ^ ((2 * R * u ^ α⁻¹ + 2) ^ d)

theorem one_le_jetBracketBound (d m : ℕ) (α : ℝ) {R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) :
    1 ≤ jetBracketBound d m α R u := by
  unfold jetBracketBound
  have hB : (1 : ℝ) ≤ (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^
      Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have h1 : (1 : ℝ) ≤ (2 * u + 2) ^ Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) :=
    one_le_pow₀ (by linarith)
  have h2 := Real.one_le_rpow hB (by positivity : (0 : ℝ) ≤ (2 * R * u ^ α⁻¹ + 2) ^ d)
  nlinarith

/-- **The entropy order of Corollary 2.7.2**: for `u ≥ 1`,
`log jetBracketBound ≤ N log(2u + 2) + log(2K + 1)^N · (2R + 2)^d u^{d/α}`, which is
`≲ log u + u^{d/α}`. -/
theorem log_jetBracketBound_le (d m : ℕ) {α R u : ℝ} (hα : 0 < α) (hR : 0 ≤ R) (hu : 1 ≤ u) :
    Real.log (jetBracketBound d m α R u) ≤
      Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) * Real.log (2 * u + 2) +
        Real.log (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^
          Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) : ℕ) : ℝ) *
          ((2 * R + 2) ^ d * u ^ ((d : ℝ) / α)) := by
  set N := Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d)
  set B : ℝ := (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^ N : ℕ) : ℝ)
  have hB : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hu1 : (1 : ℝ) ≤ u ^ α⁻¹ := Real.one_le_rpow hu (inv_nonneg.2 hα.le)
  unfold jetBracketBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by positivity)]
  have h2 : (2 * R * u ^ α⁻¹ + 2) ^ d ≤ (2 * R + 2) ^ d * u ^ ((d : ℝ) / α) := by
    calc (2 * R * u ^ α⁻¹ + 2) ^ d ≤ ((2 * R + 2) * u ^ α⁻¹) ^ d := by
          gcongr; nlinarith
      _ = (2 * R + 2) ^ d * u ^ ((d : ℝ) / α) := by
          rw [mul_pow, ← Real.rpow_natCast (u ^ α⁻¹), ← Real.rpow_mul (by linarith)]
          congr 2
          ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc (N : ℝ) * Real.log (2 * u + 2) + (2 * R * u ^ α⁻¹ + 2) ^ d * Real.log B
      ≤ N * Real.log (2 * u + 2) + (2 * R + 2) ^ d * u ^ ((d : ℝ) / α) * Real.log B := by
        gcongr
    _ = N * Real.log (2 * u + 2) + Real.log B * ((2 * R + 2) ^ d * u ^ ((d : ℝ) / α)) := by ring

variable {Q : Measure (Fin d → ℝ)}

/-- `Q(A)^{1/p} = ofReal s` for `s = (Q(A)^{1/p}).toReal`, `Q` finite. -/
theorem rpow_measure_eq_ofReal_toReal [IsFiniteMeasure Q] (A : Set (Fin d → ℝ)) (p : ℝ≥0∞) :
    Q A ^ (1 / p.toReal) = ENNReal.ofReal (Q A ^ (1 / p.toReal)).toReal :=
  (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (measure_ne_top Q A))).symm

/-- **One bracket suffices at large radii.** If `|g| ≤ M` on `A` for every `g ∈ 𝓖`, then
`N_[](ε, {g 1_A : g ∈ 𝓖}, L_p(Q)) ≤ 1` for `ε > 2M Q(A)^{1/p}`. -/
theorem lpBracketingNumber_indicator_le_one [IsFiniteMeasure Q] {A : Set (Fin d → ℝ)}
    (hAm : MeasurableSet A) {M : ℝ} (hM : 0 ≤ M) {𝓖 : Set ((Fin d → ℝ) → ℝ)}
    (h𝓖 : ∀ g ∈ 𝓖, ∀ x ∈ A, |g x| ≤ M) (p : ℝ≥0∞) {ε : ℝ}
    (hε : 2 * (M * (Q A ^ (1 / p.toReal)).toReal) < ε) :
    lpBracketingNumber Q p (ENNReal.ofReal ε) ((fun g => A.indicator g) '' 𝓖) ≤ 1 := by
  have hw : MemLp (A.indicator fun _ => M) p Q :=
    MemLp.of_bound (measurable_const.indicator hAm).aestronglyMeasurable M
      (Eventually.of_forall fun x => (norm_indicator_le_norm_self _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg hM]))
  have := lpBracketingNumber_le_of_net (Q := Q) (p := p)
    (F := (fun g => A.indicator g) '' 𝓖) (Finset.univ : Finset Unit) (g := fun _ => 0)
    (w := A.indicator fun _ => M) (fun _ _ => measurable_const) (fun _ _ => by simp)
    (measurable_const.indicator hAm) hw.eLpNorm_lt_top
    (fun x => by by_cases hx : x ∈ A <;> simp [hx, hM]) ?_ (η := ENNReal.ofReal ε) ?_
  · simpa using this
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨(), Finset.mem_univ _, fun x => ?_⟩
    by_cases hx : x ∈ A
    · simpa [hx] using h𝓖 g hg x hx
    · simp [hx]
  · refine lt_of_le_of_lt (mul_le_mul_right (eLpNorm_indicator_const_le M p
      hAm.nullMeasurableSet) 2) ?_
    rw [rpow_measure_eq_ofReal_toReal, Real.eNorm_eq_ofReal hM,
      ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    have : 0 ≤ M * (Q A ^ (1 / p.toReal)).toReal := mul_nonneg hM ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hε])).2 hε

/-- **Corollary 2.7.2 for jet classes** (p. 225), in scale-free form, for any finite measure.
Let `A` be a measurable, preconnected subset of the box `c + [−R, R]^d`, `m < α`, `M ≥ 0`, and
`𝓖 ⊆ jetClass A m α M M` with `g 1_A` measurable for `g ∈ 𝓖`. Let `s = M Q(A)^{1/p}`, the
`L_p(Q)`-size of the envelope `M 1_A`. Then for every `ε > 0`,
`N_[](ε, {g 1_A : g ∈ 𝓖}, L_p(Q)) ≤ jetBracketBound d m α R (4(2 + e^d) s/ε)`, i.e.
`log N_[](ε) ≲ log(s/ε) + (s/ε)^{d/α}` for `ε ≤ 2s` (`log_jetBracketBound_le`).

Proof: for `ε > 2s` one bracket suffices; otherwise the brackets `[(g − η) 1_A, (g + η) 1_A]`
around a uniform `η`-net on `A` (Theorem 2.7.1, `exists_supNet_jetClass_box`) have size
`2η Q(A)^{1/p}` (the book's proof, with `1_A` in place of the restriction to `X`). The book states
the bound for the unit ball (`M = L = 1`) and probability measures; the scaling `M = L` and the
size `s` of the envelope make the bound uniform over cells of a partition (Corollary 2.7.3,
Example 2.10.28). -/
theorem lpBracketingNumber_indicator_jetClass_le [IsFiniteMeasure Q] {A : Set (Fin d → ℝ)}
    (hAm : MeasurableSet A) (hAc : IsPreconnected A) {c : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, ∀ i, |x i - c i| ≤ R) {m : ℕ} {α M : ℝ} (hα : (m : ℝ) < α) (hM : 0 ≤ M)
    {𝓖 : Set ((Fin d → ℝ) → ℝ)} (h𝓖 : 𝓖 ⊆ jetClass A m α M M)
    (hmeas : ∀ g ∈ 𝓖, Measurable (A.indicator g)) (p : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (n : ℝ) ≤ jetBracketBound d m α R
        (4 * (2 + Real.exp d) * (M * (Q A ^ (1 / p.toReal)).toReal) / ε) ∧
      lpBracketingNumber Q p (ENNReal.ofReal ε) ((fun g => A.indicator g) '' 𝓖) ≤ n := by
  set q := (Q A ^ (1 / p.toReal)).toReal with hqdef
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hbd : ∀ g ∈ 𝓖, ∀ x ∈ A, |g x| ≤ M := by
    intro g hg x hx
    obtain ⟨J, h0, hb, -⟩ := h𝓖 hg
    rw [← h0 x hx]
    exact hb 0 (Nat.zero_le _) _ x hx
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  set C : ℝ := 4 * (2 + Real.exp d) with hC
  have hC12 : 12 ≤ C := by
    have := Real.add_one_le_exp (d : ℝ)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    rw [hC]; nlinarith
  rcases lt_or_ge (2 * (M * q)) ε with hbig | hsmall
  · refine ⟨1, ?_, lpBracketingNumber_indicator_le_one hAm hM hbd p hbig⟩
    exact_mod_cast one_le_jetBracketBound d m α hR (by positivity)
  -- the nontrivial range `ε ≤ 2s`
  have hs : 0 < M * q := by linarith
  have hMpos : 0 < M := by
    rcases hM.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hs; exact absurd hs (lt_irrefl 0)
  have hqpos : 0 < q := by
    rcases hq0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hs; exact absurd hs (lt_irrefl 0)
  set u := C * (M * q) / ε with hudef
  have hu : 0 < u := by positivity
  set δ := (ε / (C * (M * q))) ^ α⁻¹ with hδdef
  have hb0 : 0 < ε / (C * (M * q)) := by positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hb0 _
  have hδα : δ ^ α = ε / (C * (M * q)) := Real.rpow_inv_rpow hb0.le hα0.ne'
  have hb1 : ε / (C * (M * q)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hb0.le hb1 (inv_nonneg.2 hα0.le)
  obtain ⟨S, hS𝓖, hSc, hSnet⟩ :=
    exists_supNet_jetClass_box hAc hR hA hα hM hMpos hδ hδ1 h𝓖
  have herr : (2 + Real.exp d) * M * δ ^ α = ε / (4 * q) := by
    rw [hδα, hC]; field_simp
  have hw : MemLp (A.indicator fun _ => ε / (4 * q)) p Q :=
    MemLp.of_bound (measurable_const.indicator hAm).aestronglyMeasurable (ε / (4 * q))
      (Eventually.of_forall fun x => (norm_indicator_le_norm_self _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]))
  have hN := lpBracketingNumber_le_of_net (Q := Q) (p := p)
    (F := (fun g => A.indicator g) '' 𝓖) S (g := fun g => A.indicator g)
    (w := A.indicator fun _ => ε / (4 * q)) (fun g hg => hmeas g (hS𝓖 hg))
    (fun g hg => (MemLp.of_bound (p := p) (hmeas g (hS𝓖 hg)).aestronglyMeasurable M
      (Eventually.of_forall fun x => by
        by_cases hx : x ∈ A
        · simpa [hx] using hbd g (hS𝓖 hg) x hx
        · simp [hx, hM])).eLpNorm_lt_top)
    (measurable_const.indicator hAm) hw.eLpNorm_lt_top
    (fun x => by by_cases hx : x ∈ A <;> simp [hx]; positivity) ?_ (η := ENNReal.ofReal ε) ?_
  · refine ⟨S.card, hSc.trans (le_of_eq ?_), hN⟩
    unfold jetBracketBound
    have h1 : 2 * M / (M * δ ^ α) = 2 * u := by
      rw [hδα, hudef]; field_simp
    have h2 : 2 * R / δ = 2 * R * u ^ α⁻¹ := by
      rw [hδdef, hudef, div_eq_mul_inv, ← Real.inv_rpow hb0.le, inv_div]
    rw [h1, h2]
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hSnet f hf
    refine ⟨g, hg, fun x => ?_⟩
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      rw [← herr]; exact hfg x hx
    · simp [hx]
  · refine lt_of_le_of_lt (mul_le_mul_right (eLpNorm_indicator_const_le (ε / (4 * q)) p
      hAm.nullMeasurableSet) 2) ?_
    rw [rpow_measure_eq_ofReal_toReal, ← hqdef,
      Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
    have : 2 * (ε / (4 * q) * q) = ε / 2 := by field_simp; ring
    rw [this]; linarith

/-- Members of a Hölder ball on an open set `U`, cut off outside `U`, are measurable. -/
theorem measurable_indicator_of_mem_holderBall {U : Set (Fin d → ℝ)} (hU : IsOpen U) {m : ℕ}
    {α M L : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : f ∈ holderBall U m α M L) :
    Measurable (U.indicator f) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hf.1.continuousOn.measurable_piecewise continuous_zero.continuousOn hU.measurableSet

/-- **Corollary 2.7.2** (p. 225), for every `α > 0` and any finite measure `Q`: for an open convex
subset `U` of the box `c + [−R, R]^d`, `m < α`, `M ≥ 0`, `L ≥ 0`, and every `ε > 0`,
`N_[](ε, {f 1_U : f ∈ C^α(U)}, L_p(Q)) ≤ jetBracketBound d m α R (4(2 + e^d) M' Q(U)^{1/p}/ε)`
with `C^α(U) = holderBall U m α M L` and `M' = max(M, (d + 1)^m L)`. For a probability measure
`Q(U)^{1/p} ≤ 1`, and by `log_jetBracketBound_le` the logarithm of the bound is
`≲ log(1/ε) + (1/ε)^{d/α}`, hence of order `(1/ε)^{d/α}` for small `ε` (the book's
`K(1/ε)^{d/α}`, for `M = L = 1`), uniformly in `Q` and `p`. The book's class is the
restriction to `X`; here it is `{f 1_U}` on `ℝ^d`. -/
theorem lpBracketingNumber_indicator_holderBall_le [IsFiniteMeasure Q] {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {c : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - c i| ≤ R) {m : ℕ} {α M L : ℝ} (hα : (m : ℝ) < α)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (p : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (n : ℝ) ≤ jetBracketBound d m α R
        (4 * (2 + Real.exp d) * (max M ((d + 1) ^ m * L) * (Q U ^ (1 / p.toReal)).toReal) / ε) ∧
      lpBracketingNumber Q p (ENNReal.ofReal ε)
        ((fun g => U.indicator g) '' holderBall U m α M L) ≤ n :=
  lpBracketingNumber_indicator_jetClass_le hU.measurableSet hUc.isPreconnected hR hUR hα
    (le_max_of_le_left hM)
    ((holderBall_subset_jetClass hU hUc hα hL).trans
      (jetClass_mono subset_rfl (le_max_left _ _) (le_max_right _ _)))
    (fun _ hf => measurable_indicator_of_mem_holderBall hU hf) p hε

/-- **Non-vacuity of Theorem 2.7.1 and Corollary 2.7.2 for `α > 1`.** The coordinate functions
`x ↦ t x₀`, `|t| ≤ 1`, on the open unit ball of `ℝ¹` lie in the Hölder ball with `m = 1`,
`α = 2`, `M = L = 1`, which is therefore infinite (`holderBall_ball_infinite`). -/
theorem smul_coord_mem_holderBall {t : ℝ} (ht : |t| ≤ 1) :
    (fun x : Fin 1 → ℝ => t * x 0) ∈ holderBall (ball 0 1) 1 2 1 1 := by
  have hlin : (fun x : Fin 1 → ℝ => t * x 0) =
      ⇑(t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) := by
    funext x; simp
  have hd1 : ∀ (c : Fin 1 → Fin 1) (x : Fin 1 → ℝ),
      iteratedPartial 1 c (fun x : Fin 1 → ℝ => t * x 0) x = t := by
    intro c x
    simp only [iteratedPartial, iteratedFDeriv_one_apply, hlin, ContinuousLinearMap.fderiv]
    rw [Fin.fin_one_eq_zero (c 0)]
    simp
  refine ⟨?_, fun n hn c x hx => ?_, fun c x _ y _ => ?_⟩
  · rw [hlin]; exact (ContinuousLinearMap.contDiff _).contDiffOn
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
    · simp only [iteratedPartial, iteratedFDeriv_zero_apply]
      have hx1 : |x 0| ≤ 1 := by
        have := norm_le_pi_norm x 0
        rw [mem_ball_zero_iff] at hx
        rw [← Real.norm_eq_abs]; linarith
      rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg (x 0)]
    · rw [hd1]; exact ht
  · rw [hd1, hd1, sub_self, abs_zero]
    positivity

/-- The Hölder ball of `smul_coord_mem_holderBall` is infinite. -/
theorem holderBall_ball_infinite : (holderBall (ball (0 : Fin 1 → ℝ) 1) 1 2 1 1).Infinite := by
  have : Infinite (Icc (-1 : ℝ) 1) := (Set.Icc_infinite (by norm_num)).to_subtype
  refine Set.infinite_of_injective_forall_mem (f := fun t : Icc (-1 : ℝ) 1 =>
    fun x : Fin 1 → ℝ => (t : ℝ) * x 0) (fun t s h => Subtype.ext ?_) (fun t => ?_)
  · simpa using congrFun h (fun _ => 1)
  · exact smul_coord_mem_holderBall (abs_le.2 ⟨t.2.1, t.2.2⟩)

end HolderTheorems

end EmpiricalProcess
