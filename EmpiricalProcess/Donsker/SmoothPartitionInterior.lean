/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SmoothPartition

/-!
# Example 2.10.28 in the book's form

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.5,
Example 2.10.28 (p. 293): let `ℝ^d = ⋃ⱼ 𝒳ⱼ` be a partition into uniformly bounded convex sets with
nonempty interior, and let `𝓕` be a class of functions whose restrictions to `𝒳ⱼ` lie in
`C^α(𝒳ⱼ)_{Mⱼ}`. If `α > d/2` and `∑ⱼ Mⱼ P(𝒳ⱼ)^{1/2} < ∞`, then `𝓕` is `P`-Donsker.

Here `C^α(𝒳)` is the Hölder space of §2.7.1 (pp. 222–223): continuous functions on `𝒳` whose
partial derivatives up to order `α̲` are bounded on the interior of `𝒳`, those of order `α̲`
Hölder of order `α − α̲` there. The functions of `𝓕` may therefore jump across the boundaries
of the cells. The jet form `isDonskerL2_jetPartition` (`EmpiricalProcess.Donsker.SmoothPartition`)
asks for Taylor expansions on the whole cell; this file derives them from the book's hypotheses.

## Main results

* `jetClass_of_subset_closure`: if `A ⊆ B ⊆ closure A` and `f` is continuous on `B`, a jet of
  `f` on `A` (`jetClass`, `m < α`) extends to `B` with the same bounds: its entries are uniformly
  continuous on `A` (`abs_jet_sub_jet_le`, `exists_tendsto_jet_of_mem_closure`) and the Taylor
  inequalities pass to the limit (`tendsto_jetTaylor`).
* `jetClass_of_continuousOn_of_holderBall_interior`: Taylor's theorem up to the boundary of a
  convex set with nonempty interior, for functions continuous on the set and in the Hölder ball
  of its interior.
* `measurable_of_continuousOn_iUnion`: continuity on the sets of a countable measurable cover
  gives measurability.
* `isDonskerL2_holderInteriorPartition`: **Example 2.10.28** in the book's form.
* `isDonskerL2_intCellHolderClass`: an instance on `ℝ¹` whose class contains the floor function
  (`floor_mem_intCellHolderClass`) and has an unbounded envelope.

## Deviations from the book (the library's own)

* The cells are measurable, as in the setting of §2.10.5 (p. 291); the functions need not be
  assumed measurable.
* "Uniformly bounded" is expressed by boxes `cⱼ + [−R, R]^d` of a common size.
* The Hölder class is the library's `holderBall` on the interior (sup norm, separate bounds,
  here both `Mⱼ`), with continuity on the cell; any natural `m < α` is allowed (`m = α̲` is the
  book's case).

## Book findings

None.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EmpiricalProcess

variable {d : ℕ}

/-! ### Jets extend to the closure -/

section Extension

variable {A : Set (Fin d → ℝ)} {m : ℕ} {α M L : ℝ}
  {J : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ}

/-- The modulus of continuity of an entry of a jet: a jet with the bounds of `jetClass A m α M L`
has `|J_k(a)(y) − J_k(a)(x)| ≤ L ‖y − x‖^{α−k} + ∑_{l < m−k} ((l+1)!)⁻¹ d^{l+1} ‖y − x‖^{l+1} M`
for `x, y ∈ A`, `k ≤ m`. -/
theorem abs_jet_sub_jet_le
    (hb : ∀ n ≤ m, ∀ c : Fin n → Fin d, ∀ x ∈ A, |J n c x| ≤ M)
    (ht : ∀ k ≤ m, ∀ a : Fin k → Fin d, ∀ x ∈ A, ∀ y ∈ A,
      |J k a y - jetTaylor J (m - k) a x (y - x)| ≤ L * ‖y - x‖ ^ (α - k))
    {k : ℕ} (hk : k ≤ m) (a : Fin k → Fin d) {x y : Fin d → ℝ} (hx : x ∈ A) (hy : y ∈ A) :
    |J k a y - J k a x| ≤ L * ‖y - x‖ ^ (α - k) +
      ∑ l ∈ Finset.range (m - k), (((l + 1).factorial : ℝ))⁻¹ *
        ((d : ℝ) ^ (l + 1) * ‖y - x‖ ^ (l + 1) * M) := by
  have hsplit : jetTaylor J (m - k) a x (y - x) =
      ∑ l ∈ Finset.range (m - k), (((l + 1).factorial : ℝ))⁻¹ *
        ∑ b : Fin (l + 1) → Fin d, (∏ i, (y - x) (b i)) *
          J (k + (l + 1)) (consTuple (l + 1) b a) x + J k a x := by
    unfold jetTaylor
    rw [Finset.sum_range_succ']
    congr 1
    simp [consTuple]
  have hterm : ∀ l ∈ Finset.range (m - k), |(((l + 1).factorial : ℝ))⁻¹ *
      ∑ b : Fin (l + 1) → Fin d, (∏ i, (y - x) (b i)) *
        J (k + (l + 1)) (consTuple (l + 1) b a) x| ≤
      (((l + 1).factorial : ℝ))⁻¹ * ((d : ℝ) ^ (l + 1) * ‖y - x‖ ^ (l + 1) * M) := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [abs_mul, abs_of_pos (by positivity)]
    gcongr
    exact abs_sum_prod_mul_le (y - x) _ fun b => hb _ (by omega) _ x hx
  have h1 := ht k hk a x hx y hy
  rw [hsplit] at h1
  calc |J k a y - J k a x|
      = |(J k a y - (∑ l ∈ Finset.range (m - k), (((l + 1).factorial : ℝ))⁻¹ *
          ∑ b : Fin (l + 1) → Fin d, (∏ i, (y - x) (b i)) *
            J (k + (l + 1)) (consTuple (l + 1) b a) x + J k a x)) +
          ∑ l ∈ Finset.range (m - k), (((l + 1).factorial : ℝ))⁻¹ *
            ∑ b : Fin (l + 1) → Fin d, (∏ i, (y - x) (b i)) *
              J (k + (l + 1)) (consTuple (l + 1) b a) x| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)))

/-- The entries `J_k(a)`, `k ≤ m`, of a jet with the bounds of `jetClass A m α M L`, `m < α`, are
uniformly continuous on `A`; hence they have limits at every point of the closure of `A`. -/
theorem exists_tendsto_jet_of_mem_closure (hα : (m : ℝ) < α)
    (hb : ∀ n ≤ m, ∀ c : Fin n → Fin d, ∀ x ∈ A, |J n c x| ≤ M)
    (ht : ∀ k ≤ m, ∀ a : Fin k → Fin d, ∀ x ∈ A, ∀ y ∈ A,
      |J k a y - jetTaylor J (m - k) a x (y - x)| ≤ L * ‖y - x‖ ^ (α - k))
    {k : ℕ} (hk : k ≤ m) (a : Fin k → Fin d) {x : Fin d → ℝ} (hx : x ∈ closure A) :
    ∃ v, Tendsto (J k a) (𝓝[A] x) (𝓝 v) := by
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hβ : 0 < α - k := by
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    linarith
  set ω : ℝ → ℝ := fun t => L * t ^ (α - k) + ∑ l ∈ Finset.range (m - k),
    (((l + 1).factorial : ℝ))⁻¹ * ((d : ℝ) ^ (l + 1) * t ^ (l + 1) * M) with hωdef
  have hω : Continuous ω :=
    (continuous_const.mul (Real.continuous_rpow_const hβ.le)).add
      (continuous_finsetSum _ fun l _ =>
        continuous_const.mul ((continuous_const.mul (continuous_pow _)).mul continuous_const))
  have hω0 : ω 0 = 0 := by simp [hωdef, Real.zero_rpow hβ.ne']
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδω⟩ := Metric.continuousAt_iff.1 hω.continuousAt ε hε
  refine ⟨J k a '' (A ∩ Metric.ball x (δ / 2)), mem_map.2 (mem_of_superset
    (inter_mem_nhdsWithin A (Metric.ball_mem_nhds x (half_pos hδ))) (subset_preimage_image _ _)),
    ?_⟩
  rintro _ ⟨u, ⟨hu, hux⟩, rfl⟩ _ ⟨v, ⟨hv, hvx⟩, rfl⟩
  have hd : dist v u < δ := by
    rw [Metric.mem_ball] at hux hvx
    calc dist v u ≤ dist v x + dist u x := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hvx hux
      _ = δ := add_halves δ
  have h1 := abs_jet_sub_jet_le hb ht hk a hu hv
  have h2 := hδω (x := ‖v - u‖) (by rwa [Real.dist_eq, sub_zero, abs_norm, ← dist_eq_norm])
  rw [hω0, Real.dist_eq, sub_zero] at h2
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt h1 ((le_abs_self _).trans_lt h2)

/-- Taylor polynomials of jets depend continuously on the entries of the jet, the base point and
the increment. -/
theorem tendsto_jetTaylor {ι : Type*} {F : Filter ι}
    {J' : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ} (N : ℕ) {k : ℕ} (a : Fin k → Fin d)
    {u v : ι → Fin d → ℝ} {x h : Fin d → ℝ}
    (hJ : ∀ l ≤ N, ∀ b : Fin l → Fin d, Tendsto (fun i => J (k + l) (consTuple l b a) (u i)) F
      (𝓝 (J' (k + l) (consTuple l b a) x)))
    (hv : Tendsto v F (𝓝 h)) :
    Tendsto (fun i => jetTaylor J N a (u i) (v i)) F (𝓝 (jetTaylor J' N a x h)) := by
  unfold jetTaylor
  refine tendsto_finsetSum _ fun l hl => tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun b _ => (tendsto_finsetProd _ fun i _ =>
      ((continuous_apply (b i)).tendsto h).comp hv).mul (hJ l ?_ b))
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)

/-- **Jets extend to the closure.** If `A ⊆ B ⊆ closure A`, `m < α` and `f` is continuous on `B`,
then every member of `jetClass A m α M L` is a member of `jetClass B m α M L`: the entries of the
jet extend by continuity from `A` to `B`, with the same bounds and Taylor remainders. -/
theorem jetClass_of_subset_closure {B : Set (Fin d → ℝ)} (hAB : A ⊆ B) (hBA : B ⊆ closure A)
    (hα : (m : ℝ) < α) {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f B)
    (hfA : f ∈ jetClass A m α M L) : f ∈ jetClass B m α M L := by
  obtain ⟨J, h0, hb, ht⟩ := hfA
  set J' : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ :=
    fun n c x => limUnder (𝓝[A] x) (J n c) with hJ'
  have hlim : ∀ n ≤ m, ∀ c : Fin n → Fin d, ∀ x ∈ closure A,
      Tendsto (J n c) (𝓝[A] x) (𝓝 (J' n c x)) := fun n hn c x hx =>
    tendsto_nhds_limUnder (exists_tendsto_jet_of_mem_closure hα hb ht hn c hx)
  refine ⟨J', fun x hx => ?_, fun n hn c x hx => ?_, fun k hk a x hx y hy => ?_⟩
  · have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hBA hx)
    have hfx : Tendsto (J 0 Fin.elim0) (𝓝[A] x) (𝓝 (f x)) :=
      ((hf x hx).mono_left (nhdsWithin_mono _ hAB)).congr'
        (eventually_nhdsWithin_of_forall fun z hz => (h0 z hz).symm)
    exact tendsto_nhds_unique (hlim 0 (Nat.zero_le _) Fin.elim0 x (hBA hx)) hfx
  · have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hBA hx)
    exact le_of_tendsto (hlim n hn c x (hBA hx)).abs
      (eventually_nhdsWithin_of_forall fun z hz => hb n hn c z hz)
  · have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hBA hx)
    have : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hBA hy)
    set F := 𝓝[A] x ×ˢ 𝓝[A] y with hF
    have hFle : F ≤ 𝓝 (x, y) := by
      rw [hF, nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    have hT : Tendsto (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        |J k a p.2 - jetTaylor J (m - k) a p.1 (p.2 - p.1)| - L * ‖p.2 - p.1‖ ^ (α - k)) F
        (𝓝 (|J' k a y - jetTaylor J' (m - k) a x (y - x)| - L * ‖y - x‖ ^ (α - k))) := by
      have hβ : 0 ≤ α - k := by
        have : (k : ℝ) ≤ m := by exact_mod_cast hk
        linarith
      have hsub : Tendsto (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2 - p.1) F (𝓝 (y - x)) :=
        ((continuous_snd.sub continuous_fst).tendsto (x, y)).mono_left hFle
      refine (((hlim k hk a y (hBA hy)).comp tendsto_snd).sub (tendsto_jetTaylor (m - k) a
        (fun l hl b => (hlim (k + l) (by omega) _ x (hBA hx)).comp tendsto_fst) hsub)).abs.sub
        (tendsto_const_nhds.mul ?_)
      exact ((Real.continuous_rpow_const hβ).tendsto _).comp hsub.norm
    have hev : ∀ᶠ p in F,
        |J k a p.2 - jetTaylor J (m - k) a p.1 (p.2 - p.1)| - L * ‖p.2 - p.1‖ ^ (α - k) ≤ 0 := by
      filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact sub_nonpos.2 (ht k hk a p.1 hp.1 p.2 hp.2)
    exact sub_nonpos.1 (le_of_tendsto hT hev)

end Extension

/-! ### The book's Hölder class on a convex cell -/

/-- **Taylor's theorem up to the boundary of a convex set** (§2.7.1, p. 223; the reduction "it may
be assumed that `𝒳` is open" in the proof of Theorem 2.7.1). Let `X ⊆ ℝ^d` be convex with
nonempty interior, `m < α`, `L ≥ 0`, and let `f` be continuous on `X` with the Hölder bounds
`holderBall (interior X) m α M L` on the interior (the book's `C^α(X)` with `‖f‖_α ≤ M` gives
this with `L = M` for sup-norm quotients, `L = d^{(α−m)/2} M` for Euclidean ones, when
`m = α̲`). Then `f ∈ jetClass X m α M ((d + 1)^m L)`: the jet of partial derivatives
extends from the interior to all of `X` with the same bounds and Taylor remainders. -/
theorem jetClass_of_continuousOn_of_holderBall_interior {X : Set (Fin d → ℝ)}
    (hXc : Convex ℝ X) (hXi : (interior X).Nonempty) {m : ℕ} {α M L : ℝ} (hα : (m : ℝ) < α)
    (hL : 0 ≤ L) {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f X)
    (hfH : f ∈ holderBall (interior X) m α M L) : f ∈ jetClass X m α M ((d + 1) ^ m * L) := by
  refine jetClass_of_subset_closure interior_subset ?_ hα hf
    (holderBall_subset_jetClass isOpen_interior hXc.interior hα hL hfH)
  rw [hXc.closure_interior_eq_closure_of_nonempty_interior hXi]
  exact subset_closure

/-- A function continuous on each set of a countable measurable cover is measurable. -/
theorem measurable_of_continuousOn_iUnion {α β ι : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] [Countable ι] {X : ι → Set α} (hXm : ∀ j, MeasurableSet (X j))
    (hcov : ⋃ j, X j = univ) {f : α → β} (hf : ∀ j, ContinuousOn f (X j)) : Measurable f := by
  refine measurable_of_isOpen fun U hU => ?_
  have h : f ⁻¹' U = ⋃ j, f ⁻¹' U ∩ X j := by rw [← inter_iUnion, hcov, inter_univ]
  rw [h]
  refine MeasurableSet.iUnion fun j => ?_
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 (hf j) U hU
  rw [hVeq]
  exact hV.measurableSet.inter (hXm j)

/-! ### Example 2.10.28 -/

/-- **Example 2.10.28** (smooth functions, p. 293), in the book's form. Let `ℝ^d = ⋃ⱼ 𝒳ⱼ` be a
partition into measurable, convex cells with nonempty interior, contained in boxes
`cⱼ + [−R, R]^d` of a common size, let `m < α` with `α > d/2` (`m = α̲` is the book's case), and
`Mⱼ ≥ 0` with `∑ⱼ Mⱼ P(𝒳ⱼ)^{1/2} < ∞`. Let `𝓕` be a class of functions whose restrictions
`f|𝒳ⱼ` are in the book's Hölder class `C^α(𝒳ⱼ)_{Mⱼ}`: `f` is continuous on `𝒳ⱼ`, and on the
interior of `𝒳ⱼ` it is `C^m` with partial derivatives of order `≤ m` bounded by `Mⱼ` and those of
order `m` Hölder of order `α − m` with constant `Mⱼ` (`holderBall (interior 𝒳ⱼ) m α Mⱼ Mⱼ`).
Then `IsDonskerL2 P 𝓕`.

The functions of `𝓕` may jump across the boundaries of the cells, and they are not assumed
measurable: continuity on the cells of a countable measurable partition makes them measurable
(`measurable_of_continuousOn_iUnion`).

Proof: by Taylor's theorem up to the boundary (`jetClass_of_continuousOn_of_holderBall_interior`),
`f ∈ jetClass 𝒳ⱼ m α ((d + 1)^m Mⱼ) ((d + 1)^m Mⱼ)` for every `j`, and the jet form
`isDonskerL2_jetPartition` (Theorem 2.10.27 with Theorem 2.14.16 and the entropy estimate of
Theorem 2.7.1) applies.

Deviations (the library's own): the cells are measurable, as in the setting of §2.10.5 (p. 291;
a convex set need not be Borel); "uniformly bounded" is expressed by boxes of a common size; the
Hölder ball is the library's (`holderBall`: partial derivatives indexed by ordered tuples of
directions, Hölder quotients in the sup norm, separate bounds), and the book's bound
`‖f‖_α ≤ Mⱼ` implies it with the Hölder constant `d^{(α − m)/2} Mⱼ` in place of `Mⱼ` when the
book's quotient is read in the Euclidean norm. -/
theorem isDonskerL2_holderInteriorPartition (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    {X : ℕ → Set (Fin d → ℝ)} (hXm : ∀ j, MeasurableSet (X j))
    (hdisj : Pairwise (Function.onFun Disjoint X)) (hcov : ⋃ j, X j = univ)
    (hXc : ∀ j, Convex ℝ (X j)) (hXi : ∀ j, (interior (X j)).Nonempty) {c : ℕ → Fin d → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hXR : ∀ j, ∀ x ∈ X j, ∀ i, |x i - c j i| ≤ R) {m : ℕ} {α : ℝ}
    (hα : (m : ℝ) < α) (hdα : (d : ℝ) < 2 * α) {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j)
    (hsum : Summable fun j => M j * √(P (X j)).toReal) {𝓕 : Set ((Fin d → ℝ) → ℝ)}
    (h𝓕 : ∀ f ∈ 𝓕, ∀ j, ContinuousOn f (X j) ∧
      f ∈ holderBall (interior (X j)) m α (M j) (M j)) :
    IsDonskerL2 P 𝓕 := by
  have hd1 : (1 : ℝ) ≤ (d + 1) ^ m := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  refine isDonskerL2_jetPartition P hXm hdisj hcov (fun j => (hXc j).isPreconnected) hR hXR
    hα hdα (M := fun j => (d + 1) ^ m * M j) (fun j => by have := hM j; positivity) ?_
    (fun f hf => measurable_of_continuousOn_iUnion hXm hcov fun j => (h𝓕 f hf j).1)
    (fun f hf j => ?_)
  · simpa only [mul_assoc] using hsum.mul_left (((d : ℝ) + 1) ^ m)
  · refine jetClass_mono subset_rfl ?_ le_rfl
      (jetClass_of_continuousOn_of_holderBall_interior (hXc j) (hXi j) hα (hM j)
        (h𝓕 f hf j).1 (h𝓕 f hf j).2)
    nlinarith [hM j]

/-! ### An instance with jumps across the cell boundaries -/

/-- The class of the instance: functions on `ℝ¹` whose restriction to each unit cell
`[zⱼ, zⱼ + 1)` is continuous and lies in the Hölder ball of order `α = 2` (`m = 1`) on the open
cell, with bounds `Mⱼ = |zⱼ| + 2`. -/
def intCellHolderClass : Set ((Fin 1 → ℝ) → ℝ) :=
  {f | ∀ j, ContinuousOn f (intCell j) ∧
    f ∈ holderBall (interior (intCell j)) 1 2 (intCellWeight j) (intCellWeight j)}

theorem convex_intCell (j : ℕ) : Convex ℝ (intCell j) :=
  (convex_Ico _ _).is_linear_preimage (f := fun x : Fin 1 → ℝ => x 0)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear

theorem interior_intCell_nonempty (j : ℕ) : (interior (intCell j)).Nonempty := by
  set z : ℝ := ((Equiv.intEquivNat.symm j : ℤ) : ℝ)
  refine ⟨fun _ => z + 1 / 2, interior_maximal (t := (fun x : Fin 1 → ℝ => x 0) ⁻¹' Ioo z (z + 1))
    (fun x hx => (show x ∈ intCell j from ⟨hx.1.le, hx.2⟩))
    (isOpen_Ioo.preimage (continuous_apply 0)) ?_⟩
  simp only [mem_preimage, mem_Ioo]
  constructor <;> linarith

/-- The floor function `x ↦ ⌊x₀⌋`, which jumps at every integer, is in `intCellHolderClass`. -/
theorem floor_mem_intCellHolderClass :
    (fun x : Fin 1 → ℝ => ((⌊x 0⌋ : ℤ) : ℝ)) ∈ intCellHolderClass := by
  intro j
  set z : ℝ := ((Equiv.intEquivNat.symm j : ℤ) : ℝ) with hz
  have hconst : ∀ x ∈ intCell j, ((⌊x 0⌋ : ℤ) : ℝ) = z := by
    intro x hx
    rw [mem_intCell_iff.1 hx]
  have hM1 : 1 ≤ intCellWeight j := by
    have := abs_nonneg z
    simp only [intCellWeight, ← hz]; linarith
  have hev : ∀ x ∈ interior (intCell j),
      (fun x : Fin 1 → ℝ => ((⌊x 0⌋ : ℤ) : ℝ)) =ᶠ[𝓝 x] fun _ => z := fun x hx =>
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      fun y hy => hconst y (interior_subset hy)
  have hpartial : ∀ n, 1 ≤ n → ∀ c : Fin n → Fin 1, ∀ x ∈ interior (intCell j),
      iteratedPartial n c (fun x : Fin 1 → ℝ => ((⌊x 0⌋ : ℤ) : ℝ)) x = 0 := by
    intro n hn c x hx
    rw [iteratedPartial, ((hev x hx).iteratedFDeriv ℝ n).eq_of_nhds,
      iteratedFDeriv_const_of_ne (by omega)]
    rfl
  refine ⟨continuousOn_const.congr fun x hx => hconst x hx, ?_, ?_, ?_⟩
  · exact contDiffOn_const.congr fun x hx => hconst x (interior_subset hx)
  · intro n hn c x hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
    · have : iteratedPartial 0 c (fun x : Fin 1 → ℝ => ((⌊x 0⌋ : ℤ) : ℝ)) x =
          ((⌊x 0⌋ : ℤ) : ℝ) := by simp [iteratedPartial]
      rw [this, hconst x (interior_subset hx)]
      simp only [intCellWeight, ← hz]; linarith [abs_nonneg z]
    · rw [hpartial 1 le_rfl c x hx, abs_zero]; linarith
  · intro c x hx y hy
    rw [hpartial 1 le_rfl c x hx, hpartial 1 le_rfl c y hy, sub_zero, abs_zero]
    positivity

/-- **Example 2.10.28, a genuine instance of the book's form.** On `ℝ¹` with the unit cells
`[zⱼ, zⱼ + 1)` and the law `P = ∑ₖ 2^{−k−1} δₖ`, the class `intCellHolderClass` (restrictions to
the cells continuous and in `C^2` of the open cells with bounds `Mⱼ = |zⱼ| + 2`) is `P`-Donsker.
It contains the floor function (`floor_mem_intCellHolderClass`), which is discontinuous at every
integer, so the class is not a class of globally smooth functions. -/
theorem isDonskerL2_intCellHolderClass :
    IsDonskerL2 geometricPointMassesLine intCellHolderClass := by
  refine isDonskerL2_holderInteriorPartition geometricPointMassesLine (X := intCell)
    (fun j => measurableSet_Ico.preimage (measurable_pi_apply 0)) ?_ ?_ convex_intCell
    interior_intCell_nonempty (c := fun j _ => ((Equiv.intEquivNat.symm j : ℤ) : ℝ))
    zero_le_one ?_ (by norm_num) (by norm_num)
    (fun j => by simp only [intCellWeight]; positivity) summable_intCellWeight
    (fun f hf => hf)
  · intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => hij ?_
    rw [mem_intCell_iff] at hi hj
    exact Equiv.intEquivNat.symm.injective (hi.symm.trans hj)
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨Equiv.intEquivNat ⌊x 0⌋, ?_⟩
    rw [mem_intCell_iff, Equiv.symm_apply_apply]
  · intro j x hx i
    rw [Fin.fin_one_eq_zero i]
    have hx' := hx
    simp only [intCell, mem_preimage, mem_Ico] at hx'
    rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]

end EmpiricalProcess
