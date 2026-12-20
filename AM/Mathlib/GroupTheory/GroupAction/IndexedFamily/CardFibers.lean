/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Cardinality in tilings

This file defines a type for the number of copies of each possible tile in an indexed family

## Main definitions

* `CardFibers: A number of each image of tiles from some type.

## References

* [Branko Grünbaum and G. C. Shephard, *Tilings and Patterns*][GrunbaumShephard1987]
-/

@[expose] public section


noncomputable section

namespace IndexedFamily

open Function
open scoped Cardinal Pointwise

variable {G X ιₚ : Type*} [Group G] [MulAction G X]

variable {ιₜ E F : Type*}
universe u v
variable {ιᵤ ιᵤ' : Type u} [EquivLike E ιᵤ' ιᵤ] [FunLike F ιᵤ' ιᵤ] [EmbeddingLike F ιᵤ' ιᵤ]

variable (X) in
/-- A `CardFibers X` associates a `Cardinal` to each `X`, acted on by `G`. This is a separate
definition rather than just using plain functions because of the action by `G`. The main
type used for tilings that of indexed families; this definition is intended for use cases where it
is convenient for families related by reindexing to be equal. -/
@[ext] structure CardFibers where
  /-- The number of each tile. Use the coercion to a function rather than using `cardFibers`
      directly. -/
  cardFibers : X → Cardinal.{v}

namespace CardFibers

instance : Inhabited (CardFibers X) := ⟨⟨0⟩⟩

instance : CoeFun (CardFibers X) (fun _ ↦ X → Cardinal) where
  coe := cardFibers

attribute [coe] cardFibers

lemma coe_mk (t) : (⟨t⟩ : CardFibers X) = t := rfl

@[simp, norm_cast] lemma coe_inj {t₁ t₂ : CardFibers X} :
    (t₁ : X → Cardinal) = t₂ ↔ t₁ = t₂ :=
  CardFibers.ext_iff.symm

lemma coe_injective :
    Injective (CardFibers.cardFibers : CardFibers X → X → Cardinal) :=
  fun _ _ ↦ coe_inj.1

instance : Max (CardFibers X) :=
  ⟨fun t₁ t₂ ↦ ⟨↑t₁ ⊔ ↑t₂⟩⟩

lemma coe_sup (t₁ t₂ : CardFibers X) :
    (t₁ ⊔ t₂ : CardFibers X) = (t₁ : X → Cardinal) ⊔ ↑t₂ :=
  rfl

instance : Min (CardFibers X) :=
  ⟨fun t₁ t₂ ↦ ⟨↑t₁ ⊓ ↑t₂⟩⟩

lemma coe_inf (t₁ t₂ : CardFibers X) :
    (t₁ ⊓ t₂ : CardFibers X) = (t₁ : X → Cardinal) ⊓ ↑t₂ :=
  rfl

instance : PartialOrder (CardFibers X) :=
  PartialOrder.lift _ coe_injective

instance : DistribLattice (CardFibers X) :=
  coe_injective.distribLattice _ Iff.rfl Iff.rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

lemma le_def {t₁ t₂ : CardFibers X} : t₁ ≤ t₂ ↔ ∀ i, t₁ i ≤ t₂ i :=
  Iff.rfl

instance : MulAction G (CardFibers X) where
  smul g t := ⟨fun pt ↦ t (g⁻¹ • pt)⟩
  one_smul t := CardFibers.ext <| funext <| fun pt ↦ by
    change t _ = _
    simp
  mul_smul g₁ g₂ t := CardFibers.ext <| funext <| fun pt ↦ by
    change t _ = t _
    convert rfl using 2
    rw [mul_inv_rev, mul_smul]

lemma smul_apply (g : G) (t : CardFibers X) (pt : X) : (g • t) pt = t (g⁻¹ • pt) :=
  rfl

end CardFibers

/-- The number of each tile in the family. -/
def cardFibers (t : ιₜ → X) : CardFibers X :=
  ⟨fun pt ↦ #(t ⁻¹' {pt})⟩

lemma cardFibers_apply (t : ιₜ → X) (pt : X) :
    cardFibers t pt = #(t ⁻¹' {pt}) :=
  rfl

lemma cardFibers_comp_le_of_injective (t : ιᵤ → X) {f : ιᵤ' → ιᵤ} (hf : Injective f) :
    cardFibers (t ∘ f) ≤ cardFibers t := by
  simp_rw [CardFibers.le_def, cardFibers_apply, Set.preimage_comp]
  exact fun _ ↦ Cardinal.mk_preimage_of_injective _ _ hf

lemma cardFibers_comp_le_of_embeddingLike (t : ιᵤ → X) (f : F) :
    cardFibers (t ∘ f) ≤ cardFibers t :=
  cardFibers_comp_le_of_injective t (EmbeddingLike.injective f)

lemma cardFibers_le_cardFibers_comp_of_surjective (t : ιᵤ → X) {f : ιᵤ' → ιᵤ}
    (hf : Surjective f) : cardFibers t ≤ cardFibers (t ∘ f) := by
  simp_rw [CardFibers.le_def, cardFibers_apply, Set.preimage_comp]
  refine fun pt ↦ Cardinal.mk_preimage_of_subset_range _ _ ?_
  simp [Set.range_eq_univ.2 hf]

lemma cardFibers_comp_of_bijective (t : ιᵤ → X) {f : ιᵤ' → ιᵤ} (hf : Bijective f) :
    cardFibers (t ∘ f) = cardFibers t :=
  le_antisymm (cardFibers_comp_le_of_injective t hf.injective)
              (cardFibers_le_cardFibers_comp_of_surjective t hf.surjective)

@[simp] lemma cardFibers_comp_of_equivLike (t : ιᵤ → X) (f : E) :
    cardFibers (t ∘ f) = cardFibers t :=
  cardFibers_comp_of_bijective t (EquivLike.bijective f)

lemma cardFibers_eq_iff_exists_comp_eq {t₁ : ιᵤ → X} {t₂ : ιᵤ' → X} :
    cardFibers t₁ = cardFibers t₂ ↔ ∃ e : ιᵤ' ≃ ιᵤ, t₁ ∘ e = t₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp_rw [CardFibers.ext_iff, funext_iff, cardFibers_apply, Cardinal.eq] at h
    refine ⟨Equiv.ofPreimageEquiv fun pt ↦ (h pt).some.symm, ?_⟩
    simp_rw [funext_iff, comp_apply, Equiv.ofPreimageEquiv_map, implies_true]
  · rintro ⟨e, rfl⟩
    rw [cardFibers_comp_of_equivLike]

lemma cardFibers_smul (g : G) (t : ιₜ → X) : cardFibers (g • t) = g • (cardFibers t) := by
  refine CardFibers.ext <| funext fun pt ↦ ?_
  have h : g • t = (g • ·) ∘ t := rfl
  simp_rw [CardFibers.smul_apply, cardFibers_apply, h, Set.preimage_comp, Set.preimage_smul,
    Set.smul_set_singleton]

end IndexedFamily
