/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Basic

/-!
# Permanence properties of VC-classes of sets

van der Vaart and Wellner (2023), §2.6.6, Lemma 2.6.19, pp. 213–214.

* (i) `IsVCClass.compl`, with `vcDim_compl`: complements;
* (ii), (iii) `IsVCClass.inter`, `IsVCClass.union`: pairwise intersections and unions, through the
  general `IsVCClass.image2_of_mem_iff` for any operation that acts pointwise on membership;
* (iv) `IsVCClass.image`, with `vcDim_image_le`: images under an injective map;
* (v) `IsVCClass.preimage`, with `vcDim_preimage_le`: preimages under any map;
* (vii) `IsVCClass.prod`: products `C × D`.

Part (vi), the sequential closure under pointwise convergence of indicators, is in
`EmpiricalProcess/VC/PermanenceClosure.lean` (`vcDim_seqClosure_indicator`,
`vcDim_closure_indicator`).
-/

namespace EmpiricalProcess

open Finset

variable {α β γ : Type*} {C D : Set (Set α)} {s : Finset α}

/-! ### (i) Complements -/

theorem Shatters.compl (h : Shatters C s) : Shatters (compl '' C) s := by
  classical
  intro t ht
  obtain ⟨c, hc, hsc⟩ := h (s \ t) sdiff_subset
  refine ⟨cᶜ, ⟨c, hc, rfl⟩, ?_⟩
  ext x
  have hx := Set.ext_iff.1 hsc x
  have hts : x ∈ t → x ∈ s := fun hxt => ht hxt
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.coe_sdiff, Set.mem_sdiff,
    Set.mem_compl_iff] at hx ⊢
  tauto

theorem shatters_compl_iff : Shatters (compl '' C) s ↔ Shatters C s := by
  refine ⟨fun h => ?_, Shatters.compl⟩
  have := h.compl
  rwa [Set.image_image, Set.image_congr (fun c _ => compl_compl c), Set.image_id'] at this

/-- **Lemma 2.6.19 (i)**, with equality of dimensions. -/
theorem vcDim_compl : vcDim (compl '' C) = vcDim C := by
  simp only [vcDim, shatters_compl_iff]

theorem IsVCClass.compl (h : IsVCClass C) : IsVCClass (compl '' C) := by
  rwa [isVCClass_iff_vcDim_lt_top, vcDim_compl, ← isVCClass_iff_vcDim_lt_top]

/-! ### (ii), (iii) Pointwise operations: intersections and unions -/

/-- If `op c d` is determined pointwise by membership in `c` and `d`, then the class of all
`op c d` with `c ∈ C`, `d ∈ D` is VC whenever `C` and `D` are: its trace on `n` points is at most
the product of the traces of `C` and `D`, hence polynomial in `n` (proof of Lemma 2.6.19 (ii)). -/
theorem IsVCClass.image2_of_mem_iff {D : Set (Set β)} {E : Set (Set γ)}
    (op : Set α → Set β → Set γ) (b : Prop → Prop → Prop) (f : γ → α) (g : γ → β)
    (hop : ∀ c d x, x ∈ op c d ↔ b (f x ∈ c) (g x ∈ d))
    (hC : IsVCClass C) (hD : IsVCClass D) (hE : E ⊆ Set.image2 op C D) : IsVCClass E := by
  classical
  obtain ⟨k₁, hk₁⟩ := hC.exists_card_trace_le
  obtain ⟨k₂, hk₂⟩ := hD.exists_card_trace_le
  refine isVCClass_of_card_trace_le (k := k₁ + k₂) fun s => ?_
  -- the trace of `E` on `s` is the image of pairs of traces of `C` on `f '' s` and `D` on `g '' s`
  have hsub : trace E s ⊆ image₂ (fun (u : Finset α) (v : Finset β) =>
      s.filter fun x => b (f x ∈ u) (g x ∈ v)) (trace C (s.image f)) (trace D (s.image g)) := by
    intro t ht
    obtain ⟨hts, e, he, hst⟩ := mem_trace.1 ht
    obtain ⟨c, hc, d, hd, rfl⟩ := hE he
    refine mem_image₂.2 ⟨(s.image f).filter (· ∈ c), filter_mem_trace hc,
      (s.image g).filter (· ∈ d), filter_mem_trace hd, ?_⟩
    ext x
    have hx := Set.ext_iff.1 hst x
    simp only [Set.mem_inter_iff, Finset.mem_coe, hop] at hx
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hxs, hb⟩
      refine hx.1 ⟨hxs, ?_⟩
      have e1 : (∃ a ∈ s, f a = f x) ∧ f x ∈ c ↔ f x ∈ c := ⟨And.right, fun h => ⟨⟨x, hxs, rfl⟩, h⟩⟩
      have e2 : (∃ a ∈ s, g a = g x) ∧ g x ∈ d ↔ g x ∈ d := ⟨And.right, fun h => ⟨⟨x, hxs, rfl⟩, h⟩⟩
      rwa [propext e1, propext e2] at hb
    · intro hxt
      have hxs : x ∈ s := hts hxt
      refine ⟨hxs, ?_⟩
      have e1 : (∃ a ∈ s, f a = f x) ∧ f x ∈ c ↔ f x ∈ c := ⟨And.right, fun h => ⟨⟨x, hxs, rfl⟩, h⟩⟩
      have e2 : (∃ a ∈ s, g a = g x) ∧ g x ∈ d ↔ g x ∈ d := ⟨And.right, fun h => ⟨⟨x, hxs, rfl⟩, h⟩⟩
      rw [propext e1, propext e2]
      exact (hx.2 hxt).2
  calc (trace E s).card ≤ (trace C (s.image f)).card * (trace D (s.image g)).card :=
        (card_le_card hsub).trans (card_image₂_le _ _ _)
    _ ≤ (s.card + 1) ^ k₁ * (s.card + 1) ^ k₂ := by
        refine Nat.mul_le_mul ((hk₁ _).trans ?_) ((hk₂ _).trans ?_)
        · exact Nat.pow_le_pow_left (by have := card_image_le (s := s) (f := f); omega) _
        · exact Nat.pow_le_pow_left (by have := card_image_le (s := s) (f := g); omega) _
    _ = (s.card + 1) ^ (k₁ + k₂) := (pow_add _ _ _).symm

/-- **Lemma 2.6.19 (ii).** -/
theorem IsVCClass.inter (hC : IsVCClass C) (hD : IsVCClass D) :
    IsVCClass (Set.image2 (· ∩ ·) C D) :=
  hC.image2_of_mem_iff (· ∩ ·) (· ∧ ·) id id (fun _ _ _ => Iff.rfl) hD subset_rfl

/-- **Lemma 2.6.19 (iii).** -/
theorem IsVCClass.union (hC : IsVCClass C) (hD : IsVCClass D) :
    IsVCClass (Set.image2 (· ∪ ·) C D) :=
  hC.image2_of_mem_iff (· ∪ ·) (· ∨ ·) id id (fun _ _ _ => Iff.rfl) hD subset_rfl

/-! ### (iv), (v) Images and preimages -/

/-- **Lemma 2.6.19 (iv).** The images of the sets of `C` under an injective map shatter no larger
sets than `C`. -/
theorem vcDim_image_le {φ : α → β} (hφ : Function.Injective φ) :
    vcDim (Set.image φ '' C) ≤ vcDim C := by
  classical
  refine vcDim_le_iff.2 fun s hs => ?_
  -- every point of a shattered set lies in the range of `φ`
  have hrange : ∀ y ∈ s, y ∈ Set.range φ := by
    obtain ⟨_, ⟨c, -, rfl⟩, hsc⟩ := hs.exists_superset
    intro y hy
    obtain ⟨x, -, hx⟩ := hsc hy
    exact ⟨x, hx⟩
  set s' := s.preimage φ hφ.injOn with hs'
  have himage : s'.image φ = s := by
    rw [hs', image_preimage, filter_true_of_mem hrange]
  have hcard : s'.card = s.card := by rw [← himage, card_image_of_injective _ hφ]
  rw [← hcard]
  refine card_le_vcDim fun t ht => ?_
  obtain ⟨_, ⟨c, hc, rfl⟩, hsc⟩ := hs (t.image φ) (by rw [← himage]; exact image_subset_image ht)
  refine ⟨c, hc, ?_⟩
  ext x
  have hx := Set.ext_iff.1 hsc (φ x)
  constructor
  · rintro ⟨hxs, hxc⟩
    have hxs' : φ x ∈ s := mem_preimage.1 hxs
    have h1 : φ x ∈ ((t.image φ : Finset β) : Set β) := hx.1 ⟨hxs', x, hxc, rfl⟩
    obtain ⟨y, hyt, hy⟩ := mem_image.1 (mem_coe.1 h1)
    rw [← hφ hy]
    exact hyt
  · intro hxt
    have h1 : φ x ∈ ((t.image φ : Finset β) : Set β) := mem_coe.2 (mem_image_of_mem φ hxt)
    obtain ⟨-, y, hyc, hy⟩ := hx.2 h1
    obtain rfl := hφ hy
    exact ⟨ht hxt, hyc⟩

theorem IsVCClass.image {φ : α → β} (hφ : Function.Injective φ) (h : IsVCClass C) :
    IsVCClass (Set.image φ '' C) := by
  rw [isVCClass_iff_vcDim_lt_top] at h ⊢
  exact lt_of_le_of_lt (vcDim_image_le hφ) h

/-- **Lemma 2.6.19 (v).** Preimages under any map shatter no larger sets: a set shattered by the
preimages is mapped injectively onto a set shattered by `C`. -/
theorem vcDim_preimage_le (ψ : β → α) : vcDim (Set.preimage ψ '' C) ≤ vcDim C := by
  classical
  refine vcDim_le_iff.2 fun s hs => ?_
  have hinj : Set.InjOn ψ s := by
    intro a ha b hb hab
    by_contra hne
    obtain ⟨_, ⟨c, -, rfl⟩, hsc⟩ := hs {a} (singleton_subset_iff.2 ha)
    have hb' : b ∈ (s : Set β) ∩ ψ ⁻¹' c := by
      refine ⟨hb, ?_⟩
      have : a ∈ (s : Set β) ∩ ψ ⁻¹' c := by rw [hsc]; simp
      simpa [Set.mem_preimage, hab] using this.2
    rw [hsc] at hb'
    exact hne (by simpa using hb' : b = a).symm
  have hcard : (s.image ψ).card = s.card := card_image_of_injOn hinj
  rw [← hcard]
  refine card_le_vcDim fun t ht => ?_
  obtain ⟨_, ⟨c, hc, rfl⟩, hsc⟩ := hs (s.filter fun x => ψ x ∈ t) (filter_subset _ _)
  refine ⟨c, hc, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Finset.mem_coe, coe_image, Set.mem_image]
  constructor
  · rintro ⟨⟨x, hxs, rfl⟩, hxc⟩
    have : x ∈ (s : Set β) ∩ ψ ⁻¹' c := ⟨hxs, hxc⟩
    rw [hsc] at this
    exact (mem_filter.1 this).2
  · intro hyt
    obtain ⟨x, hxs, rfl⟩ := mem_image.1 (ht hyt)
    have : x ∈ ((s.filter fun x => ψ x ∈ t : Finset β) : Set β) := mem_filter.2 ⟨hxs, hyt⟩
    rw [← hsc] at this
    exact ⟨⟨x, hxs, rfl⟩, this.2⟩

theorem IsVCClass.preimage (ψ : β → α) (h : IsVCClass C) : IsVCClass (Set.preimage ψ '' C) := by
  rw [isVCClass_iff_vcDim_lt_top] at h ⊢
  exact lt_of_le_of_lt (vcDim_preimage_le ψ) h

/-! ### (vii) Products -/

/-- **Lemma 2.6.19 (vii).** -/
theorem IsVCClass.prod {D : Set (Set β)} (hC : IsVCClass C) (hD : IsVCClass D) :
    IsVCClass (Set.image2 (· ×ˢ ·) C D) :=
  hC.image2_of_mem_iff (· ×ˢ ·) (· ∧ ·) Prod.fst Prod.snd (fun _ _ _ => Iff.rfl) hD subset_rfl

end EmpiricalProcess
