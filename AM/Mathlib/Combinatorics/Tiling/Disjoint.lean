/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import AM.Mathlib.Combinatorics.Tiling.Patch
public import AM.Mathlib.GroupTheory.GroupAction.IndexedFamily.Function

import Mathlib.Logic.Equiv.Pairwise

/-!
# Disjointness properties for tiles

This file defines disjointness properties for tiles in a discrete context.

## Main definitions

* `TilesDisjoint`: A `CompSMulInvarFn` for whether the tiles of a family are disjoint.

* `TilesDisjointOn s`: A `VarCompSMulInvarFn` for whether the tiles of a family are disjoint
within the set `s`.

* `FiniteIntersections`: A `CompSMulInvarFn` for whether only finitely many of the
tiles of a family contain any point.

* `FiniteIntersectionsOn s`: A `VarCompSMulInvarFn` for whether only finitely many of
the tiles of a family contain any point of `s`.

* `FiniteDistinctIntersections`: A `CompSMulInvarFn` for whether only finitely many
distinct tiles of a family contain any point.

* `FiniteDistinctIntersectionsOn s`: A `VarCompSMulInvarFn` for whether only finitely
many distinct tiles of a family contain any point of `s`.

## References

* [Branko Grünbaum and G. C. Shephard, *Tilings and Patterns*][GrunbaumShephard1987]
-/

@[expose] public section


noncomputable section

namespace DiscreteTiling

open Function IndexedFamily
open scoped Pointwise

variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ ιₜ' F : Type*}
variable [FunLike F ιₜ' ιₜ] [EmbeddingLike F ιₜ' ιₜ]

/-- Whether the tiles of `t` are pairwise disjoint. -/
def TilesDisjoint : CompSMulInvarFn (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (t : ιₜ → PlacedTile ps) ↦ Pairwise fun i j ↦ Disjoint (t i : Set X) (t j),
   by
     intro ιₜ ιₜ' f t
     simp only [eq_iff_iff]
     convert EquivLike.pairwise_comp_iff f _
     rfl,
   by simp [Pi.smul_apply]⟩

lemma tilesDisjoint_iff {t : ιₜ → PlacedTile ps} :
    TilesDisjoint t ↔ Pairwise fun i j ↦ Disjoint (t i : Set X) (t j) :=
  Iff.rfl

lemma TilesDisjoint.comp_of_injective {t : ιₜ → PlacedTile ps} (hd : TilesDisjoint t) {e : ιₜ' → ιₜ}
    (h : Injective e) : TilesDisjoint (t ∘ e) :=
  hd.comp_of_injective h

lemma TilesDisjoint.comp_of_embeddingLike {t : ιₜ → PlacedTile ps} (hd : TilesDisjoint t) (e : F) :
    TilesDisjoint (t ∘ e) :=
  EmbeddingLike.pairwise_comp e hd

lemma TilesDisjoint.comp_of_surjective {t : ιₜ → PlacedTile ps} {e : ιₜ' → ιₜ}
    (hd : TilesDisjoint (t ∘ e)) (h : Surjective e) : TilesDisjoint t :=
  Pairwise.of_comp_of_surjective hd h

@[simp] lemma tilesDisjoint_of_subsingleton [Subsingleton ιₜ] (t : ιₜ → PlacedTile ps) :
    TilesDisjoint t := by
  simp [tilesDisjoint_iff, Subsingleton.pairwise]

lemma TilesDisjoint.range_disjoint {t : ιₜ → PlacedTile ps} (hd : TilesDisjoint t) :
    (Set.range t).Pairwise fun x y ↦ Disjoint (x : Set X) y :=
  hd.range_pairwise (r := fun (x y : PlacedTile ps) ↦ Disjoint (x : Set X) y)

lemma range_disjoint_iff_tilesDisjoint_of_injective {t : ιₜ → PlacedTile ps} (h : Injective t) :
    ((Set.range t).Pairwise fun x y ↦ Disjoint (x : Set X) y) ↔ TilesDisjoint t :=
  ⟨fun hd ↦ hd.on_injective h Set.mem_range_self, TilesDisjoint.range_disjoint⟩

protected lemma TilesDisjoint.restrict {t : ιₜ → PlacedTile ps} (hd : TilesDisjoint t)
    (p : ιₜ → Prop) : TilesDisjoint (Subtype.restrict p t) :=
  TilesDisjoint.comp_of_injective hd Subtype.val_injective

lemma TilesDisjoint.patch {t : ιₜ → PlacedTile ps} (hd : TilesDisjoint t) (s : Set X) :
    TilesDisjoint (patch t s) :=
  TilesDisjoint.restrict hd _

/-- Whether the tiles of `t` are pairwise disjoint within the set `s`. -/
def TilesDisjointOn : VarCompSMulInvarFn (Set X) (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (s : Set X) (t : ιₜ → PlacedTile ps) ↦ Pairwise fun i j ↦
     Disjoint ((t i : Set X) ∩ s) ((t j : Set X) ∩ s),
   by
     intro ιₜ ιₜ' f s t
     simp only [eq_iff_iff]
     convert EquivLike.pairwise_comp_iff f _
     rfl,
   by simp [← Set.smul_set_inter]⟩

lemma tilesDisjointOn_iff {s : Set X} {t : ιₜ → PlacedTile ps} :
    TilesDisjointOn s t ↔ Pairwise fun i j ↦ Disjoint ((t i : Set X) ∩ s) ((t j : Set X) ∩ s) :=
  Iff.rfl

lemma TilesDisjointOn.comp_of_injective {s : Set X} {t : ιₜ → PlacedTile ps}
    (hd : TilesDisjointOn s t) {e : ιₜ' → ιₜ} (h : Injective e) : TilesDisjointOn s (t ∘ e) :=
  hd.comp_of_injective h

lemma TilesDisjointOn.comp_of_embeddingLike {s : Set X} {t : ιₜ → PlacedTile ps}
    (hd : TilesDisjointOn s t) (e : F) : TilesDisjointOn s (t ∘ e) :=
  EmbeddingLike.pairwise_comp e hd

lemma TilesDisjointOn.comp_of_surjective {s : Set X} {t : ιₜ → PlacedTile ps} {e : ιₜ' → ιₜ}
    (hd : TilesDisjointOn s (t ∘ e)) (h : Surjective e) : TilesDisjointOn s t :=
  Pairwise.of_comp_of_surjective hd h

@[simp] lemma tilesDisjointOn_of_subsingleton [Subsingleton ιₜ] (s : Set X)
    (t : ιₜ → PlacedTile ps) : TilesDisjointOn s t := by
  simp [tilesDisjointOn_iff, Subsingleton.pairwise]

lemma TilesDisjointOn.subset {s₁ s₂ : Set X} {t : ιₜ → PlacedTile ps} (hd : TilesDisjointOn s₂ t)
    (hs : s₁ ⊆ s₂) : TilesDisjointOn s₁ t :=
  fun _ _ h ↦ Set.disjoint_of_subset (Set.inter_subset_inter_right _ hs)
    (Set.inter_subset_inter_right _ hs) (hd h)

@[simp] lemma tilesDisjointOn_empty (t : ιₜ → PlacedTile ps) : TilesDisjointOn ∅ t := by
  simp [TilesDisjointOn, Pairwise]

@[simp] lemma tilesDisjointOn_univ_iff {t : ιₜ → PlacedTile ps} :
    TilesDisjointOn Set.univ t ↔ TilesDisjoint t := by
  simp [TilesDisjoint, TilesDisjointOn]

lemma TilesDisjoint.tilesDisjointOn (s : Set X) {t : ιₜ → PlacedTile ps} (hd : TilesDisjoint t) :
    TilesDisjointOn s t :=
  fun _ _ h ↦ ((hd h).inter_left _).inter_right _

variable (G X ps) in
@[simp] lemma onPatch_tilesDisjointOn :
    (TilesDisjointOn (G := G) (X := X) (ps := ps)).onPatch = TilesDisjointOn := by
  ext ιₜ s t
  simp only [VarCompSMulInvarFn.onPatch_apply, tilesDisjointOn_iff, patch_apply]
  refine ⟨fun h i' j' hi'j' _ _ _ ↦ ?_, fun h i j hij _ _ _ ↦ ?_⟩
  · rcases Set.eq_empty_or_nonempty (t i' ∩ s) with hi'n | hi'n
    · simp_all
    rcases Set.eq_empty_or_nonempty (t j' ∩ s) with hj'n | hj'n
    · simp_all
    rw [Set.inter_comm] at hi'n hj'n
    replace h := (h (i := ⟨i', hi'n⟩) (j := ⟨j', hj'n⟩)
      (by simpa [Subtype.ext_iff] using hi'j')).eq_bot
    grind
  · replace h := (h (i := i) (j := j) (by simpa [Subtype.ext_iff] using hij)).eq_bot
    grind

/-- Whether only finitely many tiles of `t` contain any point. -/
def FiniteIntersections : CompSMulInvarFn (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (t : ιₜ → PlacedTile ps) ↦ ∀ x, {i | x ∈ t i}.Finite,
   by
     intro ιₜ ιₜ' f t
     refine forall_congr ?_
     simp only [eq_iff_iff]
     intro x
     convert Set.finite_image_iff (Set.injOn_of_injective (EquivLike.injective f.symm)) using 2
     exact Equiv.setOfPred_apply_symm_eq_image_setOfPred f.symm fun i ↦ x ∈ t i,
   by
     intro ιₜ g t _
     simp only [eq_iff_iff]
     refine ⟨fun h ↦ fun x ↦ by simpa using h (g • x), fun h ↦ fun x ↦ ?_⟩
     convert h (g⁻¹ • x) using 2
     ext i
     exact PlacedTile.mem_smul_iff_smul_inv_mem⟩

lemma finiteIntersections_iff {t : ιₜ → PlacedTile ps} :
    FiniteIntersections t ↔ ∀ x, {i | x ∈ t i}.Finite :=
  Iff.rfl

lemma FiniteIntersections.comp_of_injective {t : ιₜ → PlacedTile ps}
    (hfi : FiniteIntersections t) {e : ιₜ' → ιₜ} (h : Injective e) :
    FiniteIntersections (t ∘ e) :=
  fun x ↦ Set.Finite.preimage (Set.injOn_of_injective h) (hfi x)

lemma FiniteIntersections.comp_of_embeddingLike {t : ιₜ → PlacedTile ps}
    (hfi : FiniteIntersections t) (e : F) : FiniteIntersections (t ∘ e) :=
  FiniteIntersections.comp_of_injective hfi (EmbeddingLike.injective _)

lemma FiniteIntersections.comp_of_surjective {t : ιₜ → PlacedTile ps} {e : ιₜ' → ιₜ}
    (hfi : FiniteIntersections (t ∘ e)) (h : Surjective e) :
    FiniteIntersections t :=
  fun x ↦ Set.Finite.of_preimage (hfi x) h

@[simp] lemma finiteIntersections_of_subsingleton [Subsingleton ιₜ] (t : ιₜ → PlacedTile ps) :
    FiniteIntersections t :=
  fun _ ↦ Set.subsingleton_of_subsingleton.finite

lemma TilesDisjoint.finiteIntersections {t : ιₜ → PlacedTile ps} (h : TilesDisjoint t) :
    FiniteIntersections t :=
  fun _ ↦ Set.Subsingleton.finite (subsingleton_setOfPred_mem_iff_pairwise_disjoint.2 h _)

protected lemma FiniteIntersections.restrict {t : ιₜ → PlacedTile ps}
    (hfi : FiniteIntersections t) (p : ιₜ → Prop) :
    FiniteIntersections (Subtype.restrict p t) :=
  FiniteIntersections.comp_of_injective hfi Subtype.val_injective

protected lemma FiniteIntersections.patch {t : ιₜ → PlacedTile ps}
    (hfi : FiniteIntersections t) (s : Set X) :
    FiniteIntersections (patch t s) :=
  FiniteIntersections.restrict hfi _

/-- Whether only finitely many tiles of `t` contain any point of `s`. -/
def FiniteIntersectionsOn : VarCompSMulInvarFn (Set X) (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (s : Set X) (t : ιₜ → PlacedTile ps) ↦ ∀ x ∈ s, {i | x ∈ t i}.Finite,
   by
     intro ιₜ ιₜ' f s t
     simp only [eq_iff_iff]
     refine forall₂_congr (fun x _ ↦ ?_)
     convert Set.finite_image_iff (Set.injOn_of_injective (EquivLike.injective f.symm)) using 2
     exact Equiv.setOfPred_apply_symm_eq_image_setOfPred f.symm fun i ↦ x ∈ t i,
   by
     intro ιₜ g s t _
     simp only [eq_iff_iff]
     refine ⟨fun h ↦ fun x ↦ by simpa using h (g • x), fun h ↦ fun x hx ↦ ?_⟩
     convert h (g⁻¹ • x) (Set.mem_smul_set_iff_inv_smul_mem.1 hx) using 2
     ext i
     exact PlacedTile.mem_smul_iff_smul_inv_mem⟩

lemma finiteIntersectionsOn_iff {s : Set X} {t : ιₜ → PlacedTile ps} :
    FiniteIntersectionsOn s t ↔ ∀ x ∈ s, {i | x ∈ t i}.Finite :=
  Iff.rfl

lemma FiniteIntersectionsOn.comp_of_injective {s : Set X} {t : ιₜ → PlacedTile ps}
    (hfi : FiniteIntersectionsOn s t) {e : ιₜ' → ιₜ} (h : Injective e) :
    FiniteIntersectionsOn s (t ∘ e) :=
  fun x hx ↦ Set.Finite.preimage (Set.injOn_of_injective h) (hfi x hx)

lemma FiniteIntersectionsOn.comp_of_embeddingLike {s : Set X} {t : ιₜ → PlacedTile ps}
    (hfi : FiniteIntersectionsOn s t) (e : F) : FiniteIntersectionsOn s (t ∘ e) :=
  FiniteIntersectionsOn.comp_of_injective hfi (EmbeddingLike.injective _)

lemma FiniteIntersectionsOn.comp_of_surjective {s : Set X} {t : ιₜ → PlacedTile ps} {e : ιₜ' → ιₜ}
    (hfi : FiniteIntersectionsOn s (t ∘ e)) (h : Surjective e) :
    FiniteIntersectionsOn s t :=
  fun x hx ↦ Set.Finite.of_preimage (hfi x hx) h

@[simp] lemma finiteIntersectionsOn_of_subsingleton [Subsingleton ιₜ] (s : Set X)
    (t : ιₜ → PlacedTile ps) : FiniteIntersectionsOn s t :=
  fun _ _ ↦ Set.subsingleton_of_subsingleton.finite

lemma FiniteIntersectionsOn.subset {s₁ s₂ : Set X} {t : ιₜ → PlacedTile ps}
    (hfi : FiniteIntersectionsOn s₂ t) (hs : s₁ ⊆ s₂) :
    FiniteIntersectionsOn s₁ t :=
  fun x hx ↦ hfi x (Set.mem_of_mem_of_subset hx hs)

@[simp] lemma finiteIntersectionsOn_empty (t : ιₜ → PlacedTile ps) :
    FiniteIntersectionsOn ∅ t := by
  simp [FiniteIntersectionsOn]

@[simp] lemma finiteIntersectionsOn_univ_iff {t : ιₜ → PlacedTile ps} :
    FiniteIntersectionsOn Set.univ t ↔ FiniteIntersections t := by
  simp [FiniteIntersections, FiniteIntersectionsOn]

lemma TilesDisjointOn.finiteIntersectionsOn {s : Set X} {t : ιₜ → PlacedTile ps}
    (h : TilesDisjointOn s t) : FiniteIntersectionsOn s t := by
  refine fun x hx ↦ Set.Subsingleton.finite fun i hi j hj ↦ ?_
  by_contra hij
  have h' := h hij
  revert h'
  simp only [imp_false, Set.not_disjoint_iff]
  refine ⟨x, ?_⟩
  simp only [Set.mem_ofPred_eq] at hi hj
  simp [hx, hi, hj]

lemma FiniteIntersections.finiteIntersectionsOn (s : Set X) {t : ιₜ → PlacedTile ps}
    (hfi : FiniteIntersections t) : FiniteIntersectionsOn s t :=
  fun _ _ ↦ hfi _

variable (G X ps) in
@[simp] lemma onPatch_finiteIntersectionsOn :
    (FiniteIntersectionsOn (G := G) (X := X) (ps := ps)).onPatch =
      FiniteIntersectionsOn := by
  ext ιₜ s t
  simp only [VarCompSMulInvarFn.onPatch_apply, finiteIntersectionsOn_iff, patch_apply]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · refine ((h x hx).image Subtype.val).subset ?_
    convert Set.Subset.rfl using 1
    ext j
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right, and_iff_left_iff_imp]
    intro hj
    use x
    simp_all
  · exact Set.Finite.of_finite_image ((h x hx).subset (by simp))
      (Set.injOn_of_injective Subtype.val_injective)

/-- Whether only finitely many distinct tiles of `t` contain any point. -/
def FiniteDistinctIntersections : CompSMulInvarFn (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (t : ιₜ → PlacedTile ps) ↦ ∀ x, {pt | pt ∈ Set.range t ∧ x ∈ pt}.Finite,
   by simp,
   by
     intro ιₜ g t _
     simp only [eq_iff_iff]
     refine ⟨fun h ↦ fun x ↦ ?_, fun h ↦ fun x ↦ ?_⟩
     · convert h (g • x) using 0
       convert (Set.finite_image_iff (Set.injOn_of_injective (MulAction.injective
         (β := PlacedTile ps) g))).symm using 2
       ext pt
       simp only [Set.mem_range, Pi.smul_apply, Set.mem_ofPred_eq, Set.image_smul,
         Set.mem_smul_set_iff_inv_smul_mem, PlacedTile.mem_inv_smul_iff_smul_mem,
         and_congr_left_iff]
       exact fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simp [← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, by simp [hy]⟩⟩
     · convert h (g⁻¹ • x) using 0
       convert Set.finite_image_iff (Set.injOn_of_injective (MulAction.injective
         (β := PlacedTile ps) g)) using 2
       ext pt
       simp only [Set.mem_range, Pi.smul_apply, Set.mem_ofPred_eq, Set.image_smul,
         Set.mem_smul_set_iff_inv_smul_mem, PlacedTile.smul_mem_smul_iff, and_congr_left_iff]
       exact fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simp [← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, by simp [hy]⟩⟩⟩

lemma finiteDistinctIntersections_iff {t : ιₜ → PlacedTile ps} :
    FiniteDistinctIntersections t ↔ ∀ x, {pt | pt ∈ Set.range t ∧ x ∈ pt}.Finite :=
  Iff.rfl

protected lemma FiniteDistinctIntersections.comp {t : ιₜ → PlacedTile ps}
    (hfi : FiniteDistinctIntersections t) {e : ιₜ' → ιₜ} :
    FiniteDistinctIntersections (t ∘ e) := by
  refine fun x ↦ Set.Finite.subset (hfi x) ?_
  grind

lemma FiniteDistinctIntersections.comp_of_surjective {t : ιₜ → PlacedTile ps} {e : ιₜ' → ιₜ}
    (hfi : FiniteDistinctIntersections (t ∘ e)) (h : Surjective e) :
    FiniteDistinctIntersections t := by
  intro x
  convert hfi x using 4
  constructor
  · rw [h.range_comp]
    simp
  · grind

lemma FiniteIntersections.finiteDistinctIntersections {t : ιₜ → PlacedTile ps}
    (h : FiniteIntersections t) : FiniteDistinctIntersections t := by
  intro x
  convert Set.Finite.image t (h x) using 1
  ext pt
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨⟨i, hi⟩, hx⟩ ↦ ?_, fun ⟨i, ⟨hx, hi⟩⟩ ↦ ?_⟩
  · subst hi
    exact ⟨i, hx, rfl⟩
  · subst hi
    exact ⟨⟨i, rfl⟩, hx⟩

@[simp] lemma finiteDistinctIntersections_of_subsingleton [Subsingleton ιₜ]
    (t : ιₜ → PlacedTile ps) : FiniteDistinctIntersections t :=
  FiniteIntersections.finiteDistinctIntersections (finiteIntersections_of_subsingleton t)

lemma TilesDisjoint.finiteDistinctIntersections {t : ιₜ → PlacedTile ps}
    (h : TilesDisjoint t) : FiniteDistinctIntersections t :=
  FiniteIntersections.finiteDistinctIntersections (TilesDisjoint.finiteIntersections h)

protected lemma FiniteDistinctIntersections.restrict {t : ιₜ → PlacedTile ps}
    (hfi : FiniteDistinctIntersections t) (p : ιₜ → Prop) :
    FiniteDistinctIntersections (Subtype.restrict p t) :=
  FiniteDistinctIntersections.comp hfi

protected lemma FiniteDistinctIntersections.patch {t : ιₜ → PlacedTile ps}
    (hfi : FiniteDistinctIntersections t) (s : Set X) :
    FiniteDistinctIntersections (patch t s) :=
  FiniteDistinctIntersections.restrict hfi _

/-- Whether only finitely many distinct tiles of `t` contain any point of `s`. -/
def FiniteDistinctIntersectionsOn :
    VarCompSMulInvarFn (Set X) (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (s : Set X) (t : ιₜ → PlacedTile ps) ↦ ∀ x ∈ s,
     {pt | pt ∈ Set.range t ∧ x ∈ pt}.Finite,
   by simp,
   by
     intro ιₜ g s t _
     simp only [eq_iff_iff]
     refine ⟨fun h ↦ fun x hx ↦ ?_, fun h ↦ fun x hx ↦ ?_⟩
     · convert h (g • x) (by simp [hx]) using 0
       convert (Set.finite_image_iff (Set.injOn_of_injective (MulAction.injective
         (β := PlacedTile ps) g))).symm using 2
       ext pt
       simp only [Set.mem_range, Pi.smul_apply, Set.mem_ofPred_eq, Set.image_smul,
         Set.mem_smul_set_iff_inv_smul_mem, PlacedTile.mem_inv_smul_iff_smul_mem,
         and_congr_left_iff]
       exact fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simp [← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, by simp [hy]⟩⟩
     · convert h (g⁻¹ • x) (Set.mem_smul_set_iff_inv_smul_mem.1 hx) using 0
       convert Set.finite_image_iff (Set.injOn_of_injective (MulAction.injective
         (β := PlacedTile ps) g)) using 2
       ext pt
       simp only [Set.mem_range, Pi.smul_apply, Set.mem_ofPred_eq, Set.image_smul,
         Set.mem_smul_set_iff_inv_smul_mem, PlacedTile.smul_mem_smul_iff, and_congr_left_iff]
       exact fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simp [← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, by simp [hy]⟩⟩⟩

lemma finiteDistinctIntersectionsOn_iff {s : Set X} {t : ιₜ → PlacedTile ps} :
    FiniteDistinctIntersectionsOn s t ↔ ∀ x ∈ s, {pt | pt ∈ Set.range t ∧ x ∈ pt}.Finite :=
  Iff.rfl

protected lemma FiniteDistinctIntersectionsOn.comp {s : Set X} {t : ιₜ → PlacedTile ps}
    (hfi : FiniteDistinctIntersectionsOn s t) {e : ιₜ' → ιₜ} :
    FiniteDistinctIntersectionsOn s (t ∘ e) := by
  refine fun x hx ↦ Set.Finite.subset (hfi x hx) ?_
  simp only [Set.ofPred_subset_ofPred, and_imp]
  refine fun _ h hx ↦ ?_
  grind

lemma FiniteDistinctIntersectionsOn.comp_of_surjective {s : Set X} {t : ιₜ → PlacedTile ps}
    {e : ιₜ' → ιₜ} (hfi : FiniteDistinctIntersectionsOn s (t ∘ e)) (h : Surjective e) :
    FiniteDistinctIntersectionsOn s t := by
  intro x
  convert hfi x using 5
  constructor
  · rw [h.range_comp]
    simp
  · grind

lemma FiniteIntersectionsOn.finiteDistinctIntersectionsOn {s : Set X} {t : ιₜ → PlacedTile ps}
    (h : FiniteIntersectionsOn s t) : FiniteDistinctIntersectionsOn s t := by
  intro x hx
  convert Set.Finite.image t (h x hx) using 1
  ext pt
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨⟨i, hi⟩, hx⟩ ↦ ?_, fun ⟨i, ⟨hx, hi⟩⟩ ↦ ?_⟩
  · subst hi
    exact ⟨i, hx, rfl⟩
  · subst hi
    exact ⟨⟨i, rfl⟩, hx⟩

@[simp] lemma finiteDistinctIntersectionsOn_of_subsingleton [Subsingleton ιₜ] (s : Set X)
    (t : ιₜ → PlacedTile ps) : FiniteDistinctIntersectionsOn s t :=
  FiniteIntersectionsOn.finiteDistinctIntersectionsOn (finiteIntersectionsOn_of_subsingleton s t)

lemma FiniteDistinctIntersectionsOn.subset {s₁ s₂ : Set X} {t : ιₜ → PlacedTile ps}
    (hfi : FiniteDistinctIntersectionsOn s₂ t) (hs : s₁ ⊆ s₂) :
    FiniteDistinctIntersectionsOn s₁ t :=
  fun x hx ↦ hfi x (Set.mem_of_mem_of_subset hx hs)

@[simp] lemma finiteDistinctIntersectionsOn_empty (t : ιₜ → PlacedTile ps) :
    FiniteDistinctIntersectionsOn ∅ t := by
  simp [FiniteDistinctIntersectionsOn]

@[simp] lemma finiteDistinctIntersectionsOn_univ_iff {t : ιₜ → PlacedTile ps} :
    FiniteDistinctIntersectionsOn Set.univ t ↔ FiniteDistinctIntersections t := by
  simp [FiniteDistinctIntersections, FiniteDistinctIntersectionsOn]

lemma TilesDisjointOn.finiteDistinctIntersectionsOn {s : Set X} {t : ιₜ → PlacedTile ps}
    (h : TilesDisjointOn s t) : FiniteDistinctIntersectionsOn s t :=
  FiniteIntersectionsOn.finiteDistinctIntersectionsOn (TilesDisjointOn.finiteIntersectionsOn h)

lemma FiniteDistinctIntersections.finiteDistinctIntersectionsOn (s : Set X) {t : ιₜ → PlacedTile ps}
    (hfi : FiniteDistinctIntersections t) : FiniteDistinctIntersectionsOn s t :=
  fun _ _ ↦ hfi _

variable (G X ps) in
@[simp] lemma onPatch_finiteDistinctIntersectionsOn :
    (FiniteDistinctIntersectionsOn (G := G) (X := X) (ps := ps)).onPatch =
      FiniteDistinctIntersectionsOn := by
  ext ιₜ s t
  simp only [VarCompSMulInvarFn.onPatch_apply, finiteDistinctIntersectionsOn_iff,
    mem_patch_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · convert h x hx using 3 with pt
    apply and_congr_left
    intro hxpt
    rw [iff_and_self]
    rintro -
    use x
    simp_all
  · convert h x hx using 3 with pt
    apply and_congr_left
    intro hxpt
    rw [and_iff_right_iff_imp]
    rintro -
    use x
    simp_all

end DiscreteTiling
