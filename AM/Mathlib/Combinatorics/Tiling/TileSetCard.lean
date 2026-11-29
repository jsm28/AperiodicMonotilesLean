/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Combinatorics.Tiling.Tile
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.SetTheory.Cardinal.Basic

/-!
# Cardinality in tilings

This file defines a type for the number of copies of each possible tile in an indexed family

## Main definitions

* `TileSetCard ps`: A number of each image of tiles from the protoset `ps`.

## References

* [Branko Grünbaum and G. C. Shephard, *Tilings and Patterns*][GrunbaumShephard1987]
-/

@[expose] public section


noncomputable section

namespace DiscreteTiling

open Function
open scoped Cardinal Pointwise

variable {G X ιₚ : Type*} [Group G] [MulAction G X]

variable {ps : Protoset G X ιₚ} {ιₜ E F : Type*}
universe u v
variable {ιᵤ ιᵤ' : Type u} [EquivLike E ιᵤ' ιᵤ] [FunLike F ιᵤ' ιᵤ] [EmbeddingLike F ιᵤ' ιᵤ]

variable (ps) in
/-- A `TileSetCard ps` associates a `Cardinal` to each `PlacedTile ps`. This is a separate
definition rather than just using plain functions because of the action by `G`. The main
type used for tilings that of indexed families; this definition is intended for use cases where it
is convenient for families related by reindexing to be equal. -/
@[ext] structure TileSetCard where
  /-- The number of each tile. Use the coercion to a function rather than using `tilesCard`
      directly. -/
  tilesCard : PlacedTile ps → Cardinal.{v}

namespace TileSetCard

instance : Inhabited (TileSetCard ps) := ⟨⟨0⟩⟩

instance : CoeFun (TileSetCard ps) (fun _ ↦ PlacedTile ps → Cardinal) where
  coe := tilesCard

attribute [coe] tilesCard

lemma coe_mk (t) : (⟨t⟩ : TileSetCard ps) = t := rfl

@[simp, norm_cast] lemma coe_inj {t₁ t₂ : TileSetCard ps} :
    (t₁ : PlacedTile ps → Cardinal) = t₂ ↔ t₁ = t₂ :=
  TileSetCard.ext_iff.symm

lemma coe_injective :
    Injective (TileSetCard.tilesCard : TileSetCard ps → PlacedTile ps → Cardinal) :=
  fun _ _ ↦ coe_inj.1

instance : Max (TileSetCard ps) :=
  ⟨fun t₁ t₂ ↦ ⟨↑t₁ ⊔ ↑t₂⟩⟩

lemma coe_sup (t₁ t₂ : TileSetCard ps) :
    (t₁ ⊔ t₂ : TileSetCard ps) = (t₁ : PlacedTile ps → Cardinal) ⊔ ↑t₂ :=
  rfl

instance : Min (TileSetCard ps) :=
  ⟨fun t₁ t₂ ↦ ⟨↑t₁ ⊓ ↑t₂⟩⟩

lemma coe_inf (t₁ t₂ : TileSetCard ps) :
    (t₁ ⊓ t₂ : TileSetCard ps) = (t₁ : PlacedTile ps → Cardinal) ⊓ ↑t₂ :=
  rfl

instance : PartialOrder (TileSetCard ps) :=
  PartialOrder.lift _ coe_injective

instance : DistribLattice (TileSetCard ps) :=
  coe_injective.distribLattice _ Iff.rfl Iff.rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

lemma le_def {t₁ t₂ : TileSetCard ps} : t₁ ≤ t₂ ↔ ∀ i, t₁ i ≤ t₂ i :=
  Iff.rfl

instance : MulAction G (TileSetCard ps) where
  smul g t := ⟨fun pt ↦ t (g⁻¹ • pt)⟩
  one_smul t := TileSetCard.ext <| funext <| fun pt ↦ by
    change t _ = _
    simp
  mul_smul g₁ g₂ t := TileSetCard.ext <| funext <| fun pt ↦ by
    change t _ = t _
    convert rfl using 2
    rw [mul_inv_rev, mul_smul]

lemma smul_apply (g : G) (t : TileSetCard ps) (pt : PlacedTile ps) : (g • t) pt = t (g⁻¹ • pt) :=
  rfl

end TileSetCard

/-- The number of each tile in the family. -/
def cardTiles (t : ιₜ → PlacedTile ps) : TileSetCard ps :=
  ⟨fun pt ↦ #(t ⁻¹' {pt})⟩

lemma cardTiles_apply (t : ιₜ → PlacedTile ps) (pt : PlacedTile ps) :
    cardTiles t pt = #(t ⁻¹' {pt}) :=
  rfl

lemma cardTiles_comp_le_of_injective (t : ιᵤ → PlacedTile ps) {f : ιᵤ' → ιᵤ} (hf : Injective f) :
    cardTiles (t ∘ f) ≤ cardTiles t := by
  simp_rw [TileSetCard.le_def, cardTiles_apply, Set.preimage_comp]
  exact fun _ ↦ Cardinal.mk_preimage_of_injective _ _ hf

lemma cardTiles_comp_le_of_embeddingLike (t : ιᵤ → PlacedTile ps) (f : F) :
    cardTiles (t ∘ f) ≤ cardTiles t :=
  cardTiles_comp_le_of_injective t (EmbeddingLike.injective f)

lemma cardTiles_le_cardTiles_comp_of_surjective (t : ιᵤ → PlacedTile ps) {f : ιᵤ' → ιᵤ}
    (hf : Surjective f) : cardTiles t ≤ cardTiles (t ∘ f) := by
  simp_rw [TileSetCard.le_def, cardTiles_apply, Set.preimage_comp]
  refine fun pt ↦ Cardinal.mk_preimage_of_subset_range _ _ ?_
  simp [Set.range_eq_univ.2 hf]

lemma cardTiles_comp_of_bijective (t : ιᵤ → PlacedTile ps) {f : ιᵤ' → ιᵤ} (hf : Bijective f) :
    cardTiles (t ∘ f) = cardTiles t :=
  le_antisymm (cardTiles_comp_le_of_injective t hf.injective)
              (cardTiles_le_cardTiles_comp_of_surjective t hf.surjective)

@[simp] lemma cardTiles_comp_of_equivLike (t : ιᵤ → PlacedTile ps) (f : E) :
    cardTiles (t ∘ f) = cardTiles t :=
  cardTiles_comp_of_bijective t (EquivLike.bijective f)

lemma cardTiles_eq_iff_exists_comp_eq {t₁ : ιᵤ → PlacedTile ps} {t₂ : ιᵤ' → PlacedTile ps} :
    cardTiles t₁ = cardTiles t₂ ↔ ∃ e : ιᵤ' ≃ ιᵤ, t₁ ∘ e = t₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp_rw [TileSetCard.ext_iff, funext_iff, cardTiles_apply, Cardinal.eq] at h
    refine ⟨Equiv.ofPreimageEquiv fun pt ↦ (h pt).some.symm, ?_⟩
    simp_rw [funext_iff, comp_apply, Equiv.ofPreimageEquiv_map, implies_true]
  · rintro ⟨e, rfl⟩
    rw [cardTiles_comp_of_equivLike]

lemma cardTiles_smul (g : G) (t : ιₜ → PlacedTile ps) : cardTiles (g • t) = g • (cardTiles t) := by
  refine TileSetCard.ext <| funext fun pt ↦ ?_
  have h : g • t = (g • ·) ∘ t := rfl
  simp_rw [TileSetCard.smul_apply, cardTiles_apply, h, Set.preimage_comp, Set.preimage_smul,
    Set.smul_set_singleton]

end DiscreteTiling
