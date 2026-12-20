/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import AM.Mathlib.Combinatorics.Tiling.Disjoint
public import AM.Mathlib.Combinatorics.Tiling.Union

/-!
# Tilings

This file defines when tiles in a discrete context make a tiling of the whole space or part thereof.

## Main definitions

* `IsTilingOf s`: A `VarCompSMulInvarFn` for whether a family is a tiling of the set `s`.

* `IsTiling`: A `CompSMulInvarFn` for whether a family is a tiling of `X`.

## References

* [Branko Grünbaum and G. C. Shephard, *Tilings and Patterns*][GrunbaumShephard1987]
-/

@[expose] public section


noncomputable section

namespace DiscreteTiling

open Function IndexedFamily
open scoped Pointwise

variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ : Type*}

/-- Whether `t` is a tiling of the set `s`. -/
def IsTilingOf : VarCompSMulInvarFn (Set X) (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  (TilesDisjoint.toVarCompSMulInvarFn (Set X)).comp₂ UnionEq (· ∧ ·)

lemma isTilingOf_iff {t : ιₜ → PlacedTile ps} {s : Set X} : IsTilingOf s t ↔
    (Pairwise fun i j ↦ Disjoint (t i : Set X) (t j)) ∧ (⋃ i, (t i : Set X)) = s :=
  Iff.rfl

lemma isTilingOf_iff' {t : ιₜ → PlacedTile ps} {s : Set X} : IsTilingOf s t ↔
    TilesDisjoint t ∧ UnionEq s t :=
  Iff.rfl

lemma IsTilingOf.tilesDisjoint {t : ιₜ → PlacedTile ps} {s : Set X} (h : IsTilingOf s t) :
    TilesDisjoint t :=
  And.left h

lemma IsTilingOf.unionEq {t : ιₜ → PlacedTile ps} {s : Set X} (h : IsTilingOf s t) :
    UnionEq s t :=
  And.right h

lemma isTilingOf_iff_of_injective {t : ιₜ → PlacedTile ps} {s : Set X} (h : Injective t) :
    IsTilingOf s t ↔ ((Set.range t).Pairwise fun x y ↦ Disjoint (x : Set X) y) ∧
      (⋃ pt ∈ Set.range t, (pt : Set X)) = s := by
  simp [isTilingOf_iff, ← tilesDisjoint_iff, ← range_disjoint_iff_tilesDisjoint_of_injective h]

lemma isTilingOf_smul_set_iff {s : Set X} {t : ιₜ → PlacedTile ps} {g : G} :
    IsTilingOf (g • s) t ↔ IsTilingOf s (g⁻¹ • t) := by
  nth_rewrite 1 [← one_smul G t]
  rw [← mul_inv_cancel g, mul_smul, VarCompSMulInvarFn.smul_iff]
  exact Subgroup.mem_top _

lemma isTilingOf_smul_tiles_iff {s : Set X} {t : ιₜ → PlacedTile ps} {g : G} :
    IsTilingOf s (g • t) ↔ IsTilingOf (g⁻¹ • s) t := by
  nth_rewrite 2 [← one_smul G t]
  rw [← inv_mul_cancel g, mul_smul, VarCompSMulInvarFn.smul_iff]
  exact Subgroup.mem_top _

@[simp] lemma isTilingOf_empty [IsEmpty ιₜ] (t : ιₜ → PlacedTile ps) : IsTilingOf ∅ t := by
  simp [isTilingOf_iff, Subsingleton.pairwise]

/-- Whether `t` is a tiling of the whole of `X`. -/
def IsTiling : CompSMulInvarFn (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  TilesDisjoint.comp₂ (UnionEqUniv) (· ∧ ·)

lemma isTiling_iff {t : ιₜ → PlacedTile ps} : IsTiling t ↔
    (Pairwise fun i j ↦ Disjoint (t i : Set X) (t j)) ∧ (⋃ i, (t i : Set X)) = Set.univ :=
  Iff.rfl

lemma isTiling_iff' {t : ιₜ → PlacedTile ps} : IsTiling t ↔ TilesDisjoint t ∧ UnionEqUniv t :=
  Iff.rfl

lemma isTiling_iff_of_injective {t : ιₜ → PlacedTile ps} (h : Injective t) :
    IsTiling t ↔ ((Set.range t).Pairwise fun x y ↦ Disjoint (x : Set X) y) ∧
      (⋃ pt ∈ Set.range t, (pt : Set X)) = Set.univ := by
  simp [isTiling_iff, ← tilesDisjoint_iff, ← range_disjoint_iff_tilesDisjoint_of_injective h]

lemma IsTiling.tilesDisjoint {t : ιₜ → PlacedTile ps} (h : IsTiling t) : TilesDisjoint t :=
  And.left h

lemma IsTiling.unionEqUniv {t : ιₜ → PlacedTile ps} (h : IsTiling t) : UnionEqUniv t :=
  And.right h

lemma IsTilingOf.finiteIntersections {t : ιₜ → PlacedTile ps} {s : Set X} (h : IsTilingOf s t) :
    FiniteIntersections t :=
  TilesDisjoint.finiteIntersections (IsTilingOf.tilesDisjoint h)

lemma IsTiling.finiteIntersections {t : ιₜ → PlacedTile ps} (h : IsTiling t) :
    FiniteIntersections t :=
  TilesDisjoint.finiteIntersections (IsTiling.tilesDisjoint h)


lemma IsTilingOf.finiteDistinctIntersections {t : ιₜ → PlacedTile ps} {s : Set X}
    (h : IsTilingOf s t) : FiniteDistinctIntersections t :=
  FiniteIntersections.finiteDistinctIntersections (IsTilingOf.finiteIntersections h)

lemma IsTiling.finiteDistinctIntersections {t : ιₜ → PlacedTile ps}
    (h : IsTiling t) : FiniteDistinctIntersections t :=
  FiniteIntersections.finiteDistinctIntersections (IsTiling.finiteIntersections h)

end DiscreteTiling
