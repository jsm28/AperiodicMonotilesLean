/-
Copyright (c) 2026 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import AM.Mathlib.GroupTheory.GroupAction.IndexedFamily.Function
public import Mathlib.Combinatorics.Tiling.Tile

/-!
# Properties of individual tiles

This file defines nondegeneracy properties of an indexed family of tiles that are about individual
tiles only.

## Main definitions

* `TilesNonempty`: A `CompSMulInvarFn` for whether all the tiles are nonempty.

* `TilesFinite`: A `CompSMulInvarFn` for whether all the tiles are finite.
-/

@[expose] public section


noncomputable section

namespace DiscreteTiling

open Function IndexedFamily
open scoped Pointwise

variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ ιₜ' : Type*}

/-- Whether the tiles of `t` are nonempty. -/
def TilesNonempty : CompSMulInvarFn (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  CompSMulInvarFn.ForallValues (fun pt ↦ (pt : Set X).Nonempty) (by simp)

lemma tilesNonempty_iff {t : ιₜ → PlacedTile ps} : TilesNonempty t ↔ ∀ i, (t i : Set X).Nonempty :=
  Iff.rfl

lemma tilesNonempty_of_forall_nonempty (t : ιₜ → PlacedTile ps) (h : ∀ i, (ps i : Set X).Nonempty) :
    TilesNonempty t := by
  intro i
  rw [PlacedTile.coe_nonempty_iff]
  exact h _

/-- Whether the tiles of `t` are finite. -/
def TilesFinite : CompSMulInvarFn (PlacedTile ps) Prop (⊤ : Subgroup G) :=
  CompSMulInvarFn.ForallValues (fun pt ↦ (pt : Set X).Finite) (by simp)

lemma tilesFinite_iff {t : ιₜ → PlacedTile ps} : TilesFinite t ↔ ∀ i, (t i : Set X).Finite :=
  Iff.rfl

lemma tilesFinite_of_forall_finite (t : ιₜ → PlacedTile ps) (h : ∀ i, (ps i : Set X).Finite) :
    TilesFinite t := by
  intro i
  rw [PlacedTile.coe_finite_iff]
  exact h _

end DiscreteTiling
