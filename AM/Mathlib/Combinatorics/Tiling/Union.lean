/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import AM.Mathlib.Combinatorics.Tiling.Patch
public import AM.Mathlib.GroupTheory.GroupAction.IndexedFamily.Function
public import Mathlib.Algebra.Group.Action.Pi

import Mathlib.Algebra.Group.Pointwise.Set.Lattice
import Mathlib.Algebra.Pointwise.Stabilizer

/-!
# Union properties for tiles

This file defines properties of unions of tiles in a discrete context.

## Main definitions

* `UnionEq s`: A `VarTileSetFunction` for whether the union of the tiles of a family is the
set `s`.

* `UnionEqUniv`: A `TileSetFunction` for whether the union of the tiles of a family is the
whole of `X`.

## References

* [Branko Grünbaum and G. C. Shephard, *Tilings and Patterns*][GrunbaumShephard1987]
-/

@[expose] public section


noncomputable section

namespace DiscreteTiling

open Function IndexedFamily
open scoped Pointwise

variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ ιₜ' : Type*}

/-- Whether the union of the tiles of `t` is the set `s`. -/
def UnionEq : VarTileSetFunction (Set X) (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (s : Set X) (t : ιₜ → PlacedTile ps) ↦ (⋃ i, (t i : Set X)) = s,
   by
     intro ιₜ ιₜ' f s t
     simp only [eq_iff_iff]
     convert Iff.rfl
     exact f.symm.iSup_comp.symm,
   by
     simp [← Set.smul_set_iUnion]⟩

lemma unionEq_iff {t : ιₜ → PlacedTile ps} {s : Set X} : UnionEq s t ↔ (⋃ i, (t i : Set X)) = s :=
  Iff.rfl

lemma unionEq_iff' {t : ιₜ → PlacedTile ps} {s : Set X} :
    UnionEq s t ↔ (⋃ pt ∈ Set.range t, (pt : Set X)) = s := by
  simp [unionEq_iff]

@[simp] lemma UnionEq.exists_mem_iff {t : ιₜ → PlacedTile ps} {s : Set X} (h : UnionEq s t)
    {x : X} : (∃ i, x ∈ t i) ↔ x ∈ s := by
  rw [← unionEq_iff'.1 h]
  simp

lemma UnionEq.exists_mem_mem_iff {t : ιₜ → PlacedTile ps} {s : Set X} (h : UnionEq s t) {x : X} :
    (∃ pt ∈ Set.range t, x ∈ pt) ↔ x ∈ s := by
  rw [← unionEq_iff'.1 h]
  simp

@[simp] lemma unionEq_comp_iff_of_surjective {t : ιₜ → PlacedTile ps} {s : Set X} {e : ιₜ' → ιₜ}
    (h : Surjective e) : UnionEq s (t ∘ e) ↔ UnionEq s t :=
  (h.iUnion_comp (fun i ↦ (t i : Set X))).congr_left

lemma unionEq_smul_set_iff {s : Set X} {t : ιₜ → PlacedTile ps} {g : G} :
    UnionEq (g • s) t ↔ UnionEq s (g⁻¹ • t) := by
  nth_rewrite 1 [← one_smul G t]
  rw [← mul_inv_cancel g, mul_smul, VarTileSetFunction.smul_iff]
  exact Subgroup.mem_top _

lemma unionEq_smul_tiles_iff {s : Set X} {t : ιₜ → PlacedTile ps} {g : G} :
    UnionEq s (g • t) ↔ UnionEq (g⁻¹ • s) t := by
  nth_rewrite 2 [← one_smul G t]
  rw [← inv_mul_cancel g, mul_smul, VarTileSetFunction.smul_iff]
  exact Subgroup.mem_top _

@[simp] lemma unionEq_empty [IsEmpty ιₜ] (t : ιₜ → PlacedTile ps) : UnionEq ∅ t := by
  simp [unionEq_iff]

/-- Whether the union of the tiles of `t` is the whole of `X`. -/
def UnionEqUniv : TileSetFunction (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  (UnionEq.toTileSetFunction Set.univ).ofLE (by simp)

lemma unionEqUniv_iff {t : ιₜ → PlacedTile ps} : UnionEqUniv t ↔ (⋃ i, (t i : Set X)) = Set.univ :=
  Iff.rfl

lemma unionEqUniv_iff' {t : ιₜ → PlacedTile ps} :
    UnionEqUniv t ↔ (⋃ pt ∈ Set.range t, (pt : Set X)) = Set.univ := by
  simp [unionEqUniv_iff]

lemma unionEqUniv_iff_unionEq {t : ιₜ → PlacedTile ps} : UnionEqUniv t ↔ UnionEq Set.univ t :=
  Iff.rfl

lemma UnionEqUniv.exists_mem {t : ιₜ → PlacedTile ps} (h : UnionEqUniv t) (x : X) :
    ∃ i, x ∈ t i := by
  rw [unionEqUniv_iff_unionEq] at h
  rw [UnionEq.exists_mem_iff h]
  exact Set.mem_univ _

lemma UnionEqUniv.exists_mem_mem {t : ιₜ → PlacedTile ps} (h : UnionEqUniv t) (x : X) :
    ∃ pt ∈ Set.range t, x ∈ pt := by
  rw [unionEqUniv_iff_unionEq] at h
  rw [UnionEq.exists_mem_mem_iff h]
  exact Set.mem_univ _

@[simp] lemma unionEqUniv_comp_iff_of_surjective {t : ιₜ → PlacedTile ps} {e : ιₜ' → ιₜ}
    (h : Surjective e) : UnionEqUniv (t ∘ e) ↔ UnionEqUniv t :=
  unionEq_comp_iff_of_surjective h

/-- Whether the union of the tiles of `t` is a subset of the set `s`. -/
def UnionSubset : VarTileSetFunction (Set X) (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (s : Set X) (t : ιₜ → PlacedTile ps) ↦ (⋃ i, (t i : Set X)) ⊆ s,
   by
     intro ιₜ ιₜ' f s t
     simp only [eq_iff_iff]
     convert Iff.rfl
     exact f.symm.iSup_comp.symm,
   by
     simp [← Set.smul_set_iUnion]⟩

lemma unionSubset_iff {t : ιₜ → PlacedTile ps} {s : Set X} :
    UnionSubset s t ↔ (⋃ i, (t i : Set X)) ⊆ s :=
  Iff.rfl

lemma unionSubset_iff' {t : ιₜ → PlacedTile ps} {s : Set X} :
    UnionSubset s t ↔ (⋃ pt ∈ Set.range t, (pt : Set X)) ⊆ s := by
  simp [unionSubset_iff]

@[simp] lemma UnionSubset.mem_of_mem {t : ιₜ → PlacedTile ps} {s : Set X} (h : UnionSubset s t)
    {x : X} {i : ιₜ} (hx : x ∈ t i) : x ∈ s := by
  rw [unionSubset_iff'] at h
  simp only [Set.mem_range, Set.iUnion_exists, Set.iUnion_iUnion_eq', Set.iUnion_subset_iff] at h
  exact Set.mem_of_mem_of_subset hx (h i)

@[simp] lemma unionSubset_comp_iff_of_surjective {t : ιₜ → PlacedTile ps} {s : Set X} {e : ιₜ' → ιₜ}
    (h : Surjective e) : UnionSubset s (t ∘ e) ↔ UnionSubset s t := by
  simp_rw [unionSubset_iff]
  congr!
  exact h.iUnion_comp (fun i ↦ (t i : Set X))

lemma unionSubset_smul_set_iff {s : Set X} {t : ιₜ → PlacedTile ps} {g : G} :
    UnionSubset (g • s) t ↔ UnionSubset s (g⁻¹ • t) := by
  nth_rewrite 1 [← one_smul G t]
  rw [← mul_inv_cancel g, mul_smul, VarTileSetFunction.smul_iff]
  exact Subgroup.mem_top _

lemma unionSubset_smul_tiles_iff {s : Set X} {t : ιₜ → PlacedTile ps} {g : G} :
    UnionSubset s (g • t) ↔ UnionSubset (g⁻¹ • s) t := by
  nth_rewrite 2 [← one_smul G t]
  rw [← inv_mul_cancel g, mul_smul, VarTileSetFunction.smul_iff]
  exact Subgroup.mem_top _

@[simp] lemma unionSubset_empty [IsEmpty ιₜ] (t : ιₜ → PlacedTile ps) : UnionSubset ∅ t := by
  simp [unionSubset_iff]

@[simp] lemma unionSubset_univ (t : ιₜ → PlacedTile ps) : UnionSubset Set.univ t := by
  simp [unionSubset_iff]

/-- Whether the union of the tiles of `t` contains the set `s`. -/
def SubsetUnion : VarTileSetFunction (Set X) (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (s : Set X) (t : ιₜ → PlacedTile ps) ↦ s ⊆ ⋃ i, (t i : Set X),
   by
     intro ιₜ ιₜ' f s t
     simp only [eq_iff_iff]
     convert Iff.rfl
     exact f.symm.iSup_comp.symm,
   by
     simp [← Set.smul_set_iUnion]⟩

lemma subsetUnion_iff {t : ιₜ → PlacedTile ps} {s : Set X} :
    SubsetUnion s t ↔ s ⊆ ⋃ i, (t i : Set X) :=
  Iff.rfl

lemma subsetUnion_iff' {t : ιₜ → PlacedTile ps} {s : Set X} :
    SubsetUnion s t ↔ s ⊆ ⋃ pt ∈ Set.range t, (pt : Set X) := by
  simp [subsetUnion_iff]

@[simp] lemma SubsetUnion.exists_mem_of_mem {t : ιₜ → PlacedTile ps} {s : Set X}
    (h : SubsetUnion s t) {x : X} (hx : x ∈ s) : ∃ i, x ∈ t i := by
  rw [subsetUnion_iff'] at h
  simp only [Set.mem_range, Set.iUnion_exists, Set.iUnion_iUnion_eq'] at h
  have hx' := Set.mem_of_mem_of_subset hx h
  rwa [Set.mem_iUnion] at hx'

@[simp] lemma subsetUnion_comp_iff_of_surjective {t : ιₜ → PlacedTile ps} {s : Set X} {e : ιₜ' → ιₜ}
    (h : Surjective e) : SubsetUnion s (t ∘ e) ↔ SubsetUnion s t := by
  simp_rw [subsetUnion_iff]
  congr!
  exact h.iUnion_comp (fun i ↦ (t i : Set X))

lemma subsetUnion_smul_set_iff {s : Set X} {t : ιₜ → PlacedTile ps} {g : G} :
    SubsetUnion (g • s) t ↔ SubsetUnion s (g⁻¹ • t) := by
  nth_rewrite 1 [← one_smul G t]
  rw [← mul_inv_cancel g, mul_smul, VarTileSetFunction.smul_iff]
  exact Subgroup.mem_top _

lemma subsetUnion_smul_tiles_iff {s : Set X} {t : ιₜ → PlacedTile ps} {g : G} :
    SubsetUnion s (g • t) ↔ SubsetUnion (g⁻¹ • s) t := by
  nth_rewrite 2 [← one_smul G t]
  rw [← inv_mul_cancel g, mul_smul, VarTileSetFunction.smul_iff]
  exact Subgroup.mem_top _

@[simp] lemma subsetUnion_empty (t : ιₜ → PlacedTile ps) : SubsetUnion ∅ t := by
  simp [subsetUnion_iff]

@[simp] lemma subsetUnion_univ (t : ιₜ → PlacedTile ps) :
    SubsetUnion Set.univ t ↔ UnionEqUniv t := by
  simp [subsetUnion_iff, unionEqUniv_iff]

variable (G X ps) in
@[simp] lemma onPatch_subsetUnion :
    (SubsetUnion (G := G) (X := X) (ps := ps)).onPatch = SubsetUnion := by
  ext ιₜ s t
  simp only [VarTileSetFunction.onPatch_apply, subsetUnion_iff, patch_apply]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · replace h := Set.mem_of_mem_of_subset hx h
    rw [Set.mem_iUnion] at h ⊢
    obtain ⟨i, hi⟩ := h
    grind
  · replace h := Set.mem_of_mem_of_subset hx h
    rw [Set.mem_iUnion] at h ⊢
    obtain ⟨i, hi⟩ := h
    exact ⟨⟨i, x, by grind⟩, by grind⟩

end DiscreteTiling
