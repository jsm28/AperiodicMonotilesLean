/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Combinatorics.Tiling.Tile

import AM.Mathlib.Combinatorics.Tiling.SymmetryGroup

/-!
# Bundled functions on tilings

This file defines bundled functions on tilings in a discrete context.

## Main definitions

* `TileSetFunction ps α H`: A bundled function from `ιₜ → PlacedTile ps` to `α` that is invariant
under change or permutation of index type `ιₜ` and under the action of group elements in `H`.

* `VarTileSetFunction Y ps α H`: A bundled function from `Y` (acted on by `G`) and
`ιₜ → PlacedTile ps` to `α` that is invariant under change or permutation of index type `ιₜ` and
under the action of group elements in `H` on both the value from `Y` and the family of tiles.

## References

* [Branko Grünbaum and G. C. Shephard, *Tilings and Patterns*][GrunbaumShephard1987]
-/

@[expose] public section


noncomputable section

namespace DiscreteTiling

open Function
open scoped Pointwise

variable {G X Y Z ιₚ : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction G Z]

universe u
variable {ps : Protoset G X ιₚ} {ιᵤ ιᵤ' : Type u} {ιₜ ιₜ' Eᵤ α β γ : Type*}
variable {H : Subgroup G}
variable [EquivLike Eᵤ ιᵤ' ιᵤ]

section

variable (Y ps α H) in
/-- A `TileSetFunction ps α H` is a function from `ιₜ → PlacedTile ps` to `α` that is invariant
under change or permutation of index type `ιₜ` (within the same universe) and under the action of
group elements in `H`. -/
@[ext] structure TileSetFunction where
  /-- The function.  Use the coercion to a function rather than using `toFun` directly. -/
  toFun : {ιₜ : Type u} → (ιₜ → PlacedTile ps) → α
  /-- The function is invariant under reindexing. -/
  comp_eq' : ∀ {ιₜ ιₜ' : Type u} (f : ιₜ ≃ ιₜ') (t : ιₜ → PlacedTile ps),
    toFun (t ∘ f.symm) = toFun t
  /-- The function is invariant under the group action within the subgroup `H`. -/
  smul_eq : ∀ {ιₜ : Type u} {g : G} (t : ιₜ → PlacedTile ps), g ∈ H → toFun (g • t) = toFun t

variable (Y ps α H) in
/-- A `VarTileSetFunction Y ps α H` is a function from `Y` and `ιₜ → PlacedTile ps` to `α` that is
invariant under change or permutation of index type `ιₜ` (within the same universe) and under the
action (on both arguments) of group elements in `H`. -/
@[ext] structure VarTileSetFunction where
  /-- The function.  Use the coercion to a function rather than using `toFun` directly. -/
  toFun : {ιₜ : Type u} → Y → (ιₜ → PlacedTile ps) → α
  /-- The function is invariant under reindexing. -/
  comp_eq' : ∀ {ιₜ ιₜ' : Type u} (f : ιₜ ≃ ιₜ') (y : Y) (t : ιₜ → PlacedTile ps),
    toFun y (t ∘ f.symm) = toFun y t
  /-- The function is invariant under the group action within the subgroup `H`. -/
  smul_eq : ∀ {ιₜ : Type u} {g : G} (y : Y) (t : ιₜ → PlacedTile ps), g ∈ H →
    toFun (g • y) (g • t) = toFun y t

end

namespace TileSetFunction

instance : CoeFun (TileSetFunction ps α H) (fun _ ↦ {ιₜ : Type*} → (ιₜ → PlacedTile ps) → α) where
  coe := toFun

attribute [coe] toFun

attribute [simp] smul_eq

@[simp] lemma comp_eq (f : TileSetFunction ps α H) (t : ιᵤ → PlacedTile ps) (e : Eᵤ) :
    f (t ∘ e) = f t :=
  f.comp_eq' (EquivLike.toEquiv e).symm t

@[simp] lemma comp_eq_of_bijective (f : TileSetFunction ps α H) (t : ιᵤ → PlacedTile ps)
    {e : ιᵤ' → ιᵤ} (h : Bijective e) : f (t ∘ e) = f t :=
  f.comp_eq t <| Equiv.ofBijective e h

lemma coe_mk (f : {ιₜ : Type*} → (ιₜ → PlacedTile ps) → α) (hr hs) :
    (⟨f, hr, hs⟩ : TileSetFunction ps α H) = @f :=
  rfl

@[simp, norm_cast] lemma coe_inj {f₁ f₂ : TileSetFunction ps α H} :
    (@f₁ : {ιₜ : Type*} → (ιₜ → PlacedTile ps) → α) = f₂ ↔ f₁ = f₂ :=
  TileSetFunction.ext_iff.symm

lemma coe_injective :
    Injective (TileSetFunction.toFun : TileSetFunction ps α H → {ιₜ : Type*} →
      (ιₜ → PlacedTile ps) → α) :=
  fun _ _ ↦ coe_inj.1

lemma comp_iff {f : TileSetFunction ps Prop H} {t : ιᵤ → PlacedTile ps} (e : Eᵤ) :
    f (t ∘ e) ↔ f t :=
  by simp

lemma comp_iff_of_bijective {f : TileSetFunction ps Prop H} {t : ιᵤ → PlacedTile ps} {e : ιᵤ' → ιᵤ}
    (h : Bijective e) : f (t ∘ e) ↔ f t :=
  by simp [h]

lemma smul_iff {f : TileSetFunction ps Prop H} {g : G} {t : ιₜ → PlacedTile ps} (hg : g ∈ H) :
    f (g • t) ↔ f t :=
  by simp [hg]

lemma eq_of_range_eq_of_injective (f : TileSetFunction ps α H) {t₁ : ιᵤ → PlacedTile ps}
    {t₂ : ιᵤ' → PlacedTile ps} (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁)
    (h₂ : Injective t₂) : f t₁ = f t₂ := by
  rw [← comp_equivOfRangeEqOfInjective h h₁ h₂]
  exact (comp_eq _ _ _).symm

lemma iff_of_range_eq_of_injective (f : TileSetFunction ps Prop H) {t₁ : ιᵤ → PlacedTile ps}
    {t₂ : ιᵤ' → PlacedTile ps} (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁)
    (h₂ : Injective t₂) : f t₁ ↔ f t₂ := by
  simpa using f.eq_of_range_eq_of_injective h h₁ h₂

variable (ps H) in
/-- The constant `TileSetFunction`. -/
protected def const (a : α) : TileSetFunction ps α H :=
  ⟨fun {ιₜ} ↦ const (ιₜ → PlacedTile ps) a, by simp, by simp⟩

variable (H) in
@[simp] lemma const_apply (a : α) (t : ιₜ → PlacedTile ps) : TileSetFunction.const ps H a t = a :=
  rfl

instance [Nonempty α] : Nonempty (TileSetFunction ps α H) :=
  ⟨TileSetFunction.const ps H <| Classical.arbitrary _⟩

/-- Composing a `TileSetFunction` with a function on the result type. -/
protected def comp (f : TileSetFunction ps α H) (fab : α → β) : TileSetFunction ps β H :=
  ⟨fab ∘ f.toFun, by simp, fun _ hg ↦ by simp [hg]⟩

@[simp] lemma comp_apply (f : TileSetFunction ps α H) (fab : α → β) (t : ιₜ → PlacedTile ps) :
    f.comp fab t = fab (f t) :=
  rfl

lemma comp_comp (f : TileSetFunction ps α H) (fab : α → β) (fbg : β → γ) :
    f.comp (fbg ∘ fab) = (f.comp fab).comp fbg :=
  rfl

/-- Combining two `TileSetFunction`s with a function on their result types. -/
protected def comp₂ (f : TileSetFunction ps α H) (f' : TileSetFunction ps β H) (fabg : α → β → γ) :
    TileSetFunction ps γ H :=
  ⟨fun {ιₜ : Type*} (t : ιₜ → PlacedTile ps) ↦ fabg (f t) (f' t), by simp, fun _ hg ↦ by simp [hg]⟩

@[simp] lemma comp₂_apply (f : TileSetFunction ps α H) (f' : TileSetFunction ps β H)
    (fabg : α → β → γ) (t : ιₜ → PlacedTile ps) : f.comp₂ f' fabg t = fabg (f t) (f' t) :=
  rfl

/-- Converting a `TileSetFunction ps α H` to one using a subgroup of `H`. -/
protected def ofLE {H' : Subgroup G} (h : H' ≤ H) :
    TileSetFunction ps α H ↪ TileSetFunction ps α H' where
  toFun f := ⟨f.toFun, by simp, fun _ hg ↦ by simp [IsMemLE.le_iff_mem_imp_mem.1 h hg]⟩
  inj' f f' h := by simpa using h

@[simp] lemma ofLE_apply (f : TileSetFunction ps α H) {H' : Subgroup G} (h : H' ≤ H)
    (t : ιₜ → PlacedTile ps) : f.ofLE h t = f t :=
  rfl

variable (ps) in
@[simp] lemma ofLE_const (a : α) {H' : Subgroup G} (h : H' ≤ H) :
    (TileSetFunction.const ps H a).ofLE h = TileSetFunction.const ps H' a :=
  rfl

lemma ofLE_comp (f : TileSetFunction ps α H) (fab : α → β) {H' : Subgroup G} (h : H' ≤ H) :
    (f.comp fab).ofLE h = (f.ofLE h).comp fab :=
  rfl

lemma ofLE_comp₂ (f : TileSetFunction ps α H) (f' : TileSetFunction ps β H) (fabg : α → β → γ)
    {H' : Subgroup G} (h : H' ≤ H) : (f.comp₂ f' fabg).ofLE h = (f.ofLE h).comp₂ (f'.ofLE h) fabg :=
  rfl

end TileSetFunction

namespace VarTileSetFunction

instance : CoeFun (VarTileSetFunction Y ps α H) (fun _ ↦ {ιₜ : Type*} → Y → (ιₜ → PlacedTile ps)
    → α) where
  coe := toFun

attribute [coe] toFun

attribute [simp] smul_eq

@[simp] lemma comp_eq (f : VarTileSetFunction Y ps α H) (y : Y) (t : ιᵤ → PlacedTile ps) (e : Eᵤ) :
    f y (t ∘ e) = f y t :=
  f.comp_eq' (EquivLike.toEquiv e).symm y t

@[simp] lemma comp_eq_of_bijective (f : VarTileSetFunction Y ps α H) (y : Y)
    (t : ιᵤ → PlacedTile ps) {e : ιᵤ' → ιᵤ} (h : Bijective e) : f y (t ∘ e) = f y t :=
  f.comp_eq y t <| Equiv.ofBijective e h

lemma coe_mk (f : {ιₜ : Type*} → Y → (ιₜ → PlacedTile ps) → α) (hr hs) :
    (⟨f, hr, hs⟩ : VarTileSetFunction Y ps α H) = @f :=
  rfl

@[simp, norm_cast] lemma coe_inj {f₁ f₂ : VarTileSetFunction Y ps α H} :
    (@f₁ : {ιₜ : Type*} → Y → (ιₜ → PlacedTile ps) → α) = f₂ ↔ f₁ = f₂ :=
  VarTileSetFunction.ext_iff.symm

lemma coe_injective :
    Injective (VarTileSetFunction.toFun :
      VarTileSetFunction Y ps α H → {ιₜ : Type*} → Y → (ιₜ → PlacedTile ps) → α) :=
  fun _ _ ↦ coe_inj.1

lemma comp_iff {f : VarTileSetFunction Y ps Prop H} {y : Y} {t : ιᵤ → PlacedTile ps} (e : Eᵤ) :
    f y (t ∘ e) ↔ f y t :=
  by simp

lemma comp_iff_of_bijective {f : VarTileSetFunction Y ps Prop H} {y : Y} {t : ιᵤ → PlacedTile ps}
    {e : ιᵤ' → ιᵤ} (h : Bijective e) : f y (t ∘ e) ↔ f y t :=
  by simp [h]

lemma smul_iff {f : VarTileSetFunction Y ps Prop H} {g : G} {y : Y} {t : ιₜ → PlacedTile ps}
    (hg : g ∈ H) : f (g • y) (g • t) ↔ f y t :=
  by simp [hg]

lemma eq_of_range_eq_of_injective (f : VarTileSetFunction Y ps α H) (y : Y)
    {t₁ : ιᵤ → PlacedTile ps} {t₂ : ιᵤ' → PlacedTile ps} (h : Set.range t₁ = Set.range t₂)
    (h₁ : Injective t₁) (h₂ : Injective t₂) : f y t₁ = f y t₂ := by
  rw [← comp_equivOfRangeEqOfInjective h h₁ h₂]
  exact (comp_eq _ _ _ _).symm

lemma iff_of_range_eq_of_injective (f : VarTileSetFunction Y ps Prop H) {y : Y}
    {t₁ : ιᵤ → PlacedTile ps} {t₂ : ιᵤ' → PlacedTile ps} (h : Set.range t₁ = Set.range t₂)
    (h₁ : Injective t₁) (h₂ : Injective t₂) : f y t₁ ↔ f y t₂ := by
  simpa using f.eq_of_range_eq_of_injective y h h₁ h₂

variable (Y ps H) in
/-- The constant `VarTileSetFunction`. -/
protected def const (a : α) : VarTileSetFunction Y ps α H :=
  ⟨fun {ιₜ} ↦ const Y (const (ιₜ → PlacedTile ps) a), by simp, by simp⟩

variable (H) in
@[simp] lemma const_apply (a : α) (y : Y) (t : ιₜ → PlacedTile ps) :
    VarTileSetFunction.const Y ps H a y t = a :=
  rfl

instance [Nonempty α] : Nonempty (VarTileSetFunction Y ps α H) :=
  ⟨VarTileSetFunction.const Y ps H <| Classical.arbitrary _⟩

/-- Composing a `VarTileSetFunction` with a function on the result type. -/
protected def comp (f : VarTileSetFunction Y ps α H) (fab : α → β) : VarTileSetFunction Y ps β H :=
  ⟨fun y ↦ fab ∘ (f.toFun y), by simp, fun _ _ hg ↦ by simp [hg]⟩

@[simp] lemma comp_apply (f : VarTileSetFunction Y ps α H) (fab : α → β) (y : Y)
    (t : ιₜ → PlacedTile ps) : f.comp fab y t = fab (f y t) :=
  rfl

lemma comp_comp (f : VarTileSetFunction Y ps α H) (fab : α → β) (fbg : β → γ) :
    f.comp (fbg ∘ fab) = (f.comp fab).comp fbg :=
  rfl

/-- Combining two `VarTileSetFunction`s with a function on their result types. -/
protected def comp₂ (f : VarTileSetFunction Y ps α H) (f' : VarTileSetFunction Y ps β H)
    (fabg : α → β → γ) : VarTileSetFunction Y ps γ H :=
  ⟨fun {ιₜ : Type*} (y : Y) (t : ιₜ → PlacedTile ps) ↦ fabg (f y t) (f' y t),
   by simp,
   fun _ _ hg ↦ by simp [hg]⟩

@[simp] lemma comp₂_apply (f : VarTileSetFunction Y ps α H) (f' : VarTileSetFunction Y ps β H)
    (fabg : α → β → γ) (y : Y) (t : ιₜ → PlacedTile ps) :
    f.comp₂ f' fabg y t = fabg (f y t) (f' y t) :=
  rfl

/-- Converting a `VarTileSetFunction Y ps α H` to one using a subgroup of `H`. -/
protected def ofLE {H' : Subgroup G} (h : H' ≤ H) :
   VarTileSetFunction Y ps α H ↪ VarTileSetFunction Y ps α H' where
  toFun f := ⟨f.toFun, by simp, fun _ _ hg ↦ by simp [IsMemLE.le_iff_mem_imp_mem.1 h hg]⟩
  inj' f f' h := by simpa using h

@[simp] lemma ofLE_apply (f : VarTileSetFunction Y ps α H) {H' : Subgroup G} (h : H' ≤ H)
    (y : Y) (t : ιₜ → PlacedTile ps) : f.ofLE h y t = f y t :=
  rfl

variable (Y ps) in
@[simp] lemma ofLE_const (a : α) {H' : Subgroup G} (h : H' ≤ H) :
    (VarTileSetFunction.const Y ps H a).ofLE h = VarTileSetFunction.const Y ps H' a :=
  rfl

lemma ofLE_comp (f : VarTileSetFunction Y ps α H) (fab : α → β) {H' : Subgroup G} (h : H' ≤ H) :
    (f.comp fab).ofLE h = (f.ofLE h).comp fab :=
  rfl

lemma ofLE_comp₂ (f : VarTileSetFunction Y ps α H) (f' : VarTileSetFunction Y ps β H)
    (fabg : α → β → γ) {H' : Subgroup G} (h : H' ≤ H) :
    (f.comp₂ f' fabg).ofLE h = (f.ofLE h).comp₂ (f'.ofLE h) fabg :=
  rfl

/-- Converting a `VarTileSetFunction Y ps α H`, acting at `y`, to a
`TileSetFunction ps α (H ⊓ MulAction.stabilizer G y)`. -/
def toTileSetFunction (f : VarTileSetFunction Y ps α H) (y : Y) :
    TileSetFunction ps α (H ⊓ MulAction.stabilizer G y) :=
  ⟨f.toFun y,
   by simp,
   fun {ιₜ} {g} t hg ↦ by
     nth_rewrite 1 [← MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hg).2]
     rw [smul_eq _ _ _ (Subgroup.mem_inf.1 hg).1]⟩

@[simp] lemma toTileSetFunction_apply (f : VarTileSetFunction Y ps α H) (y : Y)
    (t : ιₜ → PlacedTile ps) : f.toTileSetFunction y t = f y t :=
  rfl

variable (ps H) in
@[simp] lemma toTileSetFunction_const (a : α) (y : Y) :
    (VarTileSetFunction.const Y ps H a).toTileSetFunction y = TileSetFunction.const ps _ a :=
  rfl

lemma toTileSetFunction_comp (f : VarTileSetFunction Y ps α H) (fab : α → β) (y : Y) :
    (f.comp fab).toTileSetFunction y = (f.toTileSetFunction y).comp fab :=
  rfl

lemma toTileSetFunction_comp₂ (f : VarTileSetFunction Y ps α H) (f' : VarTileSetFunction Y ps β H)
    (fabg : α → β → γ) (y : Y) : (f.comp₂ f' fabg).toTileSetFunction y =
      (f.toTileSetFunction y).comp₂ (f'.toTileSetFunction y) fabg :=
  rfl

/-- Converting a `VarTileSetFunction Y ps Prop H` to a `TileSetFunction` for whether the given
`VarTileSetFunction` is true for all `y ∈ s`. -/
protected def «forall» (f : VarTileSetFunction Y ps Prop H) (s : Set Y) :
    TileSetFunction ps Prop (H ⊓ MulAction.stabilizer G s) :=
  ⟨fun t ↦ ∀ y ∈ s, f y t,
   by simp,
   fun {ιₜ} {g} t hg ↦ by
     rw [eq_iff_iff]
     refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
     · replace h := h (g • y) ?_
       · rwa [smul_iff (Subgroup.mem_inf.1 hg).1] at h
       · rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg
         rw [← hg.2]
         exact Set.smul_mem_smul_set hy
     · replace h := h (g⁻¹ • y) ?_
       · rwa [← one_smul G y, ← mul_inv_cancel g, mul_smul, smul_iff (Subgroup.mem_inf.1 hg).1]
       · rw [← Subgroup.inv_mem_iff, Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg
         rw [← hg.2]
         exact Set.smul_mem_smul_set hy⟩

@[simp] lemma forall_apply {f : VarTileSetFunction Y ps Prop H} {s : Set Y}
    {t : ιₜ → PlacedTile ps} :
    f.forall s t ↔ ∀ y ∈ s, f y t :=
  Iff.rfl

lemma forall_ofLE (f : VarTileSetFunction Y ps Prop H) (s : Set Y) {H' : Subgroup G} (h : H' ≤ H) :
    (f.ofLE h).forall s = (f.forall s).ofLE (inf_le_inf_right _ h) :=
  rfl

lemma forall_comp₂_and (f f' : VarTileSetFunction Y ps Prop H) (s : Set Y) :
    (f.comp₂ f' (· ∧ ·)).forall s = (f.forall s).comp₂ (f'.forall s) (· ∧ ·) := by
  ext
  simp [forall_and]

/-- Converting a `VarTileSetFunction (Y × Z) ps Prop H` to a `VarTileSetFunction Z ps Prop H` for
whether the given `VarTileSetFunction` is true for all `y ∈ s`. -/
def forallVar (f : VarTileSetFunction (Y × Z) ps Prop H) (s : Set Y) :
    VarTileSetFunction Z ps Prop (H ⊓ MulAction.stabilizer G s) :=
  ⟨fun z t ↦ ∀ y ∈ s, f (y, z) t,
   by simp,
   fun {ιₜ} {g} z t hg ↦ by
     rw [eq_iff_iff]
     refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
     · replace h := h (g • y) ?_
       · rwa [← Prod.smul_mk, smul_iff (Subgroup.mem_inf.1 hg).1] at h
       · rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg
         rw [← hg.2]
         exact Set.smul_mem_smul_set hy
     · replace h := h (g⁻¹ • y) ?_
       · rwa [← one_smul G y, ← mul_inv_cancel g, mul_smul, ← Prod.smul_mk,
           smul_iff (Subgroup.mem_inf.1 hg).1]
       · rw [← Subgroup.inv_mem_iff, Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg
         rw [← hg.2]
         exact Set.smul_mem_smul_set hy⟩

@[simp] lemma forallVar_apply {f : VarTileSetFunction (Y × Z) ps Prop H} {s : Set Y} {z : Z}
    {t : ιₜ → PlacedTile ps} :
    f.forallVar s z t ↔ ∀ y ∈ s, f (y, z) t :=
  Iff.rfl

lemma forallVar_comp₂_and (f f' : VarTileSetFunction (Y × Z) ps Prop H) (s : Set Y) :
    (f.comp₂ f' (· ∧ ·)).forallVar s = (f.forallVar s).comp₂ (f'.forallVar s) (· ∧ ·) := by
  ext
  simp [forall_and]

end VarTileSetFunction

namespace TileSetFunction

variable (Y) in
/-- Converting a `TileSetFunction ps α H` to a `VarTileSetFunction Y ps α H` that ignores its
first argument. -/
def toVarTileSetFunction (f : TileSetFunction ps α H) : VarTileSetFunction Y ps α H :=
  ⟨fun {ιₜ} ↦ const Y f.toFun, by simp, fun _ _ hg ↦ by simp [hg]⟩

@[simp] lemma toVarTileSetFunction_apply (f : TileSetFunction ps α H) (y : Y)
    (t : ιₜ → PlacedTile ps) : f.toVarTileSetFunction Y y t = f t :=
  rfl

variable (Y ps H) in
@[simp] lemma toVarTileSetFunction_const (a : α) :
    (TileSetFunction.const ps H a).toVarTileSetFunction Y = VarTileSetFunction.const Y ps H a :=
  rfl

variable (Y) in
lemma toVarTileSetFunction_comp (f : TileSetFunction ps α H) (fab : α → β) :
    (f.comp fab).toVarTileSetFunction Y = (f.toVarTileSetFunction Y).comp fab :=
  rfl

variable (Y) in
lemma toVarTileSetFunction_comp₂ (f : TileSetFunction ps α H) (f' : TileSetFunction ps β H)
    (fabg : α → β → γ) : (f.comp₂ f' fabg).toVarTileSetFunction Y =
      (f.toVarTileSetFunction Y).comp₂ (f'.toVarTileSetFunction Y) fabg :=
  rfl

variable (Y) in
lemma toVarTileSetFunction_ofLE (f : TileSetFunction ps α H) {H' : Subgroup G} (h : H' ≤ H) :
    (f.ofLE h).toVarTileSetFunction Y = (f.toVarTileSetFunction Y).ofLE h :=
  rfl

@[simp] lemma toVarTileSetFunction_toTileSetFunction (f : TileSetFunction ps α H) (y : Y) :
    (f.toVarTileSetFunction Y).toTileSetFunction y = f.ofLE inf_le_left :=
  rfl

end TileSetFunction

end DiscreteTiling
