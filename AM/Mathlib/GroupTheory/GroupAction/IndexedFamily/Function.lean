/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Bundled functions on tilings

This file defines bundled functions on tilings in a discrete context.

## Main definitions

* `TileSetFunction X α H`: A bundled function from `ιₜ → X` to `α` that is invariant under change
or permutation of index type `ιₜ` and under the action of group elements in `H`.

* `VarTileSetFunction Y X α H`: A bundled function from `Y` (acted on by `G`) and
`ιₜ → X` to `α` that is invariant under change or permutation of index type `ιₜ` and under the
action of group elements in `H` on both the value from `Y` and the family of values in `X`.

## References

* [Branko Grünbaum and G. C. Shephard, *Tilings and Patterns*][GrunbaumShephard1987]
-/

@[expose] public section


noncomputable section

namespace IndexedFamily

open Function
open scoped Pointwise

variable {G Y X Z ιₚ : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction G Z]

universe u
variable {ιᵤ ιᵤ' : Type u} {ιₜ ιₜ' Eᵤ α β γ : Type*}
variable {H : Subgroup G}
variable [EquivLike Eᵤ ιᵤ' ιᵤ]

section

variable (X α H) in
/-- A `TileSetFunction X α H` is a function from `ιₜ → X` to `α` that is invariant under change or
permutation of index type `ιₜ` (within the same universe) and under the action of group elements
in `H`. -/
@[ext] structure TileSetFunction where
  /-- The function.  Use the coercion to a function rather than using `toFun` directly. -/
  toFun : {ιₜ : Type u} → (ιₜ → X) → α
  /-- The function is invariant under reindexing. -/
  comp_eq' : ∀ {ιₜ ιₜ' : Type u} (f : ιₜ ≃ ιₜ') (t : ιₜ → X),
    toFun (t ∘ f.symm) = toFun t
  /-- The function is invariant under the group action within the subgroup `H`. -/
  smul_eq : ∀ {ιₜ : Type u} {g : G} (t : ιₜ → X), g ∈ H → toFun (g • t) = toFun t

variable (Y X α H) in
/-- A `VarTileSetFunction Y X α H` is a function from `Y` and `ιₜ → X` to `α` that is
invariant under change or permutation of index type `ιₜ` (within the same universe) and under the
action (on both arguments) of group elements in `H`. -/
@[ext] structure VarTileSetFunction where
  /-- The function.  Use the coercion to a function rather than using `toFun` directly. -/
  toFun : {ιₜ : Type u} → Y → (ιₜ → X) → α
  /-- The function is invariant under reindexing. -/
  comp_eq' : ∀ {ιₜ ιₜ' : Type u} (f : ιₜ ≃ ιₜ') (y : Y) (t : ιₜ → X),
    toFun y (t ∘ f.symm) = toFun y t
  /-- The function is invariant under the group action within the subgroup `H`. -/
  smul_eq : ∀ {ιₜ : Type u} {g : G} (y : Y) (t : ιₜ → X), g ∈ H →
    toFun (g • y) (g • t) = toFun y t

end

namespace TileSetFunction

instance : CoeFun (TileSetFunction X α H) (fun _ ↦ {ιₜ : Type*} → (ιₜ → X) → α) where
  coe := toFun

attribute [coe] toFun

attribute [simp] smul_eq

@[simp] lemma comp_eq (f : TileSetFunction X α H) (t : ιᵤ → X) (e : Eᵤ) :
    f (t ∘ e) = f t :=
  f.comp_eq' (EquivLike.toEquiv e).symm t

@[simp] lemma comp_eq_of_bijective (f : TileSetFunction X α H) (t : ιᵤ → X)
    {e : ιᵤ' → ιᵤ} (h : Bijective e) : f (t ∘ e) = f t :=
  f.comp_eq t <| Equiv.ofBijective e h

lemma coe_mk (f : {ιₜ : Type*} → (ιₜ → X) → α) (hr hs) :
    (⟨f, hr, hs⟩ : TileSetFunction X α H) = @f :=
  rfl

@[simp, norm_cast] lemma coe_inj {f₁ f₂ : TileSetFunction X α H} :
    (@f₁ : {ιₜ : Type*} → (ιₜ → X) → α) = f₂ ↔ f₁ = f₂ :=
  TileSetFunction.ext_iff.symm

lemma coe_injective :
    Injective (TileSetFunction.toFun : TileSetFunction X α H → {ιₜ : Type*} →
      (ιₜ → X) → α) :=
  fun _ _ ↦ coe_inj.1

lemma comp_iff {f : TileSetFunction X Prop H} {t : ιᵤ → X} (e : Eᵤ) :
    f (t ∘ e) ↔ f t :=
  by simp

lemma comp_iff_of_bijective {f : TileSetFunction X Prop H} {t : ιᵤ → X} {e : ιᵤ' → ιᵤ}
    (h : Bijective e) : f (t ∘ e) ↔ f t :=
  by simp [h]

lemma smul_iff {f : TileSetFunction X Prop H} {g : G} {t : ιₜ → X} (hg : g ∈ H) :
    f (g • t) ↔ f t :=
  by simp [hg]

lemma eq_of_range_eq_of_injective (f : TileSetFunction X α H) {t₁ : ιᵤ → X}
    {t₂ : ιᵤ' → X} (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁)
    (h₂ : Injective t₂) : f t₁ = f t₂ := by
  rw [← Equiv.comp_ofInjectiveRange h₂ h₁ h.symm]
  exact (comp_eq _ _ _).symm

lemma iff_of_range_eq_of_injective (f : TileSetFunction X Prop H) {t₁ : ιᵤ → X}
    {t₂ : ιᵤ' → X} (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁)
    (h₂ : Injective t₂) : f t₁ ↔ f t₂ := by
  simpa using f.eq_of_range_eq_of_injective h h₁ h₂

variable (X H) in
/-- The constant `TileSetFunction`. -/
protected def const (a : α) : TileSetFunction X α H :=
  ⟨fun {ιₜ} ↦ const (ιₜ → X) a, by simp, by simp⟩

variable (H) in
@[simp] lemma const_apply (a : α) (t : ιₜ → X) : TileSetFunction.const X H a t = a :=
  rfl

instance [Nonempty α] : Nonempty (TileSetFunction X α H) :=
  ⟨TileSetFunction.const X H <| Classical.arbitrary _⟩

/-- A `TileSetFunction` for whether a given property holds for all values in the indexed family. -/
def ForallValues (p : X → Prop) (h : ∀ g ∈ H, ∀ x, p x → p (g • x)) : TileSetFunction X Prop H :=
  ⟨fun {ιₜ : Type*} (t : ιₜ → X) ↦ ∀ i, p (t i),
   by
     intro ιₜ ιₜ' f t
     simp only [comp_apply, eq_iff_iff]
     convert f.symm.forall_congr_right
     rfl,
   by
     intro ιₜ g t hg
     rw [eq_iff_iff]
     refine ⟨fun hi i ↦ ?_, fun hi i ↦ h g hg (t i) (hi i)⟩
     convert h g⁻¹ (inv_mem hg) (g • t i) (hi i)
     simp⟩

lemma forallValues_apply (p : X → Prop) (h : ∀ g ∈ H, ∀ x, p x → p (g • x)) (t : ιₜ → X) :
    ForallValues p h t ↔ ∀ i, p (t i) :=
  Iff.rfl

/-- Composing a `TileSetFunction` with a function on the result type. -/
protected def comp (f : TileSetFunction X α H) (fab : α → β) : TileSetFunction X β H :=
  ⟨fab ∘ f.toFun, by simp, fun _ hg ↦ by simp [hg]⟩

@[simp] lemma comp_apply (f : TileSetFunction X α H) (fab : α → β) (t : ιₜ → X) :
    f.comp fab t = fab (f t) :=
  rfl

lemma comp_comp (f : TileSetFunction X α H) (fab : α → β) (fbg : β → γ) :
    f.comp (fbg ∘ fab) = (f.comp fab).comp fbg :=
  rfl

/-- Combining two `TileSetFunction`s with a function on their result types. -/
protected def comp₂ (f : TileSetFunction X α H) (f' : TileSetFunction X β H) (fabg : α → β → γ) :
    TileSetFunction X γ H :=
  ⟨fun {ιₜ : Type*} (t : ιₜ → X) ↦ fabg (f t) (f' t), by simp, fun _ hg ↦ by simp [hg]⟩

@[simp] lemma comp₂_apply (f : TileSetFunction X α H) (f' : TileSetFunction X β H)
    (fabg : α → β → γ) (t : ιₜ → X) : f.comp₂ f' fabg t = fabg (f t) (f' t) :=
  rfl

/-- Converting a `TileSetFunction X α H` to one using a subgroup of `H`. -/
protected def ofLE {H' : Subgroup G} (h : H' ≤ H) :
    TileSetFunction X α H ↪ TileSetFunction X α H' where
  toFun f := ⟨f.toFun, by simp, fun _ hg ↦ by simp [IsMemLE.le_iff_mem_imp_mem.1 h hg]⟩
  inj' f f' h := by simpa using h

@[simp] lemma ofLE_apply (f : TileSetFunction X α H) {H' : Subgroup G} (h : H' ≤ H)
    (t : ιₜ → X) : f.ofLE h t = f t :=
  rfl

variable (X) in
@[simp] lemma ofLE_const (a : α) {H' : Subgroup G} (h : H' ≤ H) :
    (TileSetFunction.const X H a).ofLE h = TileSetFunction.const X H' a :=
  rfl

lemma ofLE_comp (f : TileSetFunction X α H) (fab : α → β) {H' : Subgroup G} (h : H' ≤ H) :
    (f.comp fab).ofLE h = (f.ofLE h).comp fab :=
  rfl

lemma ofLE_comp₂ (f : TileSetFunction X α H) (f' : TileSetFunction X β H) (fabg : α → β → γ)
    {H' : Subgroup G} (h : H' ≤ H) : (f.comp₂ f' fabg).ofLE h = (f.ofLE h).comp₂ (f'.ofLE h) fabg :=
  rfl

end TileSetFunction

namespace VarTileSetFunction

instance : CoeFun (VarTileSetFunction Y X α H) (fun _ ↦ {ιₜ : Type*} → Y → (ιₜ → X)
    → α) where
  coe := toFun

attribute [coe] toFun

attribute [simp] smul_eq

@[simp] lemma comp_eq (f : VarTileSetFunction Y X α H) (y : Y) (t : ιᵤ → X) (e : Eᵤ) :
    f y (t ∘ e) = f y t :=
  f.comp_eq' (EquivLike.toEquiv e).symm y t

@[simp] lemma comp_eq_of_bijective (f : VarTileSetFunction Y X α H) (y : Y)
    (t : ιᵤ → X) {e : ιᵤ' → ιᵤ} (h : Bijective e) : f y (t ∘ e) = f y t :=
  f.comp_eq y t <| Equiv.ofBijective e h

lemma coe_mk (f : {ιₜ : Type*} → Y → (ιₜ → X) → α) (hr hs) :
    (⟨f, hr, hs⟩ : VarTileSetFunction Y X α H) = @f :=
  rfl

@[simp, norm_cast] lemma coe_inj {f₁ f₂ : VarTileSetFunction Y X α H} :
    (@f₁ : {ιₜ : Type*} → Y → (ιₜ → X) → α) = f₂ ↔ f₁ = f₂ :=
  VarTileSetFunction.ext_iff.symm

lemma coe_injective :
    Injective (VarTileSetFunction.toFun :
      VarTileSetFunction Y X α H → {ιₜ : Type*} → Y → (ιₜ → X) → α) :=
  fun _ _ ↦ coe_inj.1

lemma comp_iff {f : VarTileSetFunction Y X Prop H} {y : Y} {t : ιᵤ → X} (e : Eᵤ) :
    f y (t ∘ e) ↔ f y t :=
  by simp

lemma comp_iff_of_bijective {f : VarTileSetFunction Y X Prop H} {y : Y} {t : ιᵤ → X}
    {e : ιᵤ' → ιᵤ} (h : Bijective e) : f y (t ∘ e) ↔ f y t :=
  by simp [h]

lemma smul_iff {f : VarTileSetFunction Y X Prop H} {g : G} {y : Y} {t : ιₜ → X}
    (hg : g ∈ H) : f (g • y) (g • t) ↔ f y t :=
  by simp [hg]

lemma eq_of_range_eq_of_injective (f : VarTileSetFunction Y X α H) (y : Y)
    {t₁ : ιᵤ → X} {t₂ : ιᵤ' → X} (h : Set.range t₁ = Set.range t₂)
    (h₁ : Injective t₁) (h₂ : Injective t₂) : f y t₁ = f y t₂ := by
  rw [← Equiv.comp_ofInjectiveRange h₂ h₁ h.symm]
  exact (comp_eq _ _ _ _).symm

lemma iff_of_range_eq_of_injective (f : VarTileSetFunction Y X Prop H) {y : Y}
    {t₁ : ιᵤ → X} {t₂ : ιᵤ' → X} (h : Set.range t₁ = Set.range t₂)
    (h₁ : Injective t₁) (h₂ : Injective t₂) : f y t₁ ↔ f y t₂ := by
  simpa using f.eq_of_range_eq_of_injective y h h₁ h₂

variable (Y X H) in
/-- The constant `VarTileSetFunction`. -/
protected def const (a : α) : VarTileSetFunction Y X α H :=
  ⟨fun {ιₜ} ↦ const Y (const (ιₜ → X) a), by simp, by simp⟩

variable (H) in
@[simp] lemma const_apply (a : α) (y : Y) (t : ιₜ → X) :
    VarTileSetFunction.const Y X H a y t = a :=
  rfl

instance [Nonempty α] : Nonempty (VarTileSetFunction Y X α H) :=
  ⟨VarTileSetFunction.const Y X H <| Classical.arbitrary _⟩

/-- Composing a `VarTileSetFunction` with a function on the result type. -/
protected def comp (f : VarTileSetFunction Y X α H) (fab : α → β) : VarTileSetFunction Y X β H :=
  ⟨fun y ↦ fab ∘ (f.toFun y), by simp, fun _ _ hg ↦ by simp [hg]⟩

@[simp] lemma comp_apply (f : VarTileSetFunction Y X α H) (fab : α → β) (y : Y)
    (t : ιₜ → X) : f.comp fab y t = fab (f y t) :=
  rfl

lemma comp_comp (f : VarTileSetFunction Y X α H) (fab : α → β) (fbg : β → γ) :
    f.comp (fbg ∘ fab) = (f.comp fab).comp fbg :=
  rfl

/-- Combining two `VarTileSetFunction`s with a function on their result types. -/
protected def comp₂ (f : VarTileSetFunction Y X α H) (f' : VarTileSetFunction Y X β H)
    (fabg : α → β → γ) : VarTileSetFunction Y X γ H :=
  ⟨fun {ιₜ : Type*} (y : Y) (t : ιₜ → X) ↦ fabg (f y t) (f' y t),
   by simp,
   fun _ _ hg ↦ by simp [hg]⟩

@[simp] lemma comp₂_apply (f : VarTileSetFunction Y X α H) (f' : VarTileSetFunction Y X β H)
    (fabg : α → β → γ) (y : Y) (t : ιₜ → X) :
    f.comp₂ f' fabg y t = fabg (f y t) (f' y t) :=
  rfl

/-- Converting a `VarTileSetFunction Y X α H` to one using a subgroup of `H`. -/
protected def ofLE {H' : Subgroup G} (h : H' ≤ H) :
   VarTileSetFunction Y X α H ↪ VarTileSetFunction Y X α H' where
  toFun f := ⟨f.toFun, by simp, fun _ _ hg ↦ by simp [IsMemLE.le_iff_mem_imp_mem.1 h hg]⟩
  inj' f f' h := by simpa using h

@[simp] lemma ofLE_apply (f : VarTileSetFunction Y X α H) {H' : Subgroup G} (h : H' ≤ H)
    (y : Y) (t : ιₜ → X) : f.ofLE h y t = f y t :=
  rfl

variable (Y X) in
@[simp] lemma ofLE_const (a : α) {H' : Subgroup G} (h : H' ≤ H) :
    (VarTileSetFunction.const Y X H a).ofLE h = VarTileSetFunction.const Y X H' a :=
  rfl

lemma ofLE_comp (f : VarTileSetFunction Y X α H) (fab : α → β) {H' : Subgroup G} (h : H' ≤ H) :
    (f.comp fab).ofLE h = (f.ofLE h).comp fab :=
  rfl

lemma ofLE_comp₂ (f : VarTileSetFunction Y X α H) (f' : VarTileSetFunction Y X β H)
    (fabg : α → β → γ) {H' : Subgroup G} (h : H' ≤ H) :
    (f.comp₂ f' fabg).ofLE h = (f.ofLE h).comp₂ (f'.ofLE h) fabg :=
  rfl

/-- Converting a `VarTileSetFunction Y X α H`, acting at `y`, to a
`TileSetFunction X α (H ⊓ MulAction.stabilizer G y)`. -/
def toTileSetFunction (f : VarTileSetFunction Y X α H) (y : Y) :
    TileSetFunction X α (H ⊓ MulAction.stabilizer G y) :=
  ⟨f.toFun y,
   by simp,
   fun {ιₜ} {g} t hg ↦ by
     nth_rewrite 1 [← MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hg).2]
     rw [smul_eq _ _ _ (Subgroup.mem_inf.1 hg).1]⟩

@[simp] lemma toTileSetFunction_apply (f : VarTileSetFunction Y X α H) (y : Y)
    (t : ιₜ → X) : f.toTileSetFunction y t = f y t :=
  rfl

variable (X H) in
@[simp] lemma toTileSetFunction_const (a : α) (y : Y) :
    (VarTileSetFunction.const Y X H a).toTileSetFunction y = TileSetFunction.const X _ a :=
  rfl

lemma toTileSetFunction_comp (f : VarTileSetFunction Y X α H) (fab : α → β) (y : Y) :
    (f.comp fab).toTileSetFunction y = (f.toTileSetFunction y).comp fab :=
  rfl

lemma toTileSetFunction_comp₂ (f : VarTileSetFunction Y X α H) (f' : VarTileSetFunction Y X β H)
    (fabg : α → β → γ) (y : Y) : (f.comp₂ f' fabg).toTileSetFunction y =
      (f.toTileSetFunction y).comp₂ (f'.toTileSetFunction y) fabg :=
  rfl

/-- Converting a `VarTileSetFunction Y X Prop H` to a `TileSetFunction` for whether the given
`VarTileSetFunction` is true for all `y ∈ s`. -/
protected def Forall (f : VarTileSetFunction Y X Prop H) (s : Set Y) :
    TileSetFunction X Prop (H ⊓ MulAction.stabilizer G s) :=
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

@[simp] lemma forall_apply {f : VarTileSetFunction Y X Prop H} {s : Set Y}
    {t : ιₜ → X} :
    f.Forall s t ↔ ∀ y ∈ s, f y t :=
  Iff.rfl

lemma forall_ofLE (f : VarTileSetFunction Y X Prop H) (s : Set Y) {H' : Subgroup G} (h : H' ≤ H) :
    (f.ofLE h).Forall s = (f.Forall s).ofLE (inf_le_inf_right _ h) :=
  rfl

lemma forall_comp₂_and (f f' : VarTileSetFunction Y X Prop H) (s : Set Y) :
    (f.comp₂ f' (· ∧ ·)).Forall s = (f.Forall s).comp₂ (f'.Forall s) (· ∧ ·) := by
  ext
  simp [forall_and]

/-- Converting a `VarTileSetFunction (Y × Z) X Prop H` to a `VarTileSetFunction Z X Prop H` for
whether the given `VarTileSetFunction` is true for all `y ∈ s`. -/
def ForallVar (f : VarTileSetFunction (Y × Z) X Prop H) (s : Set Y) :
    VarTileSetFunction Z X Prop (H ⊓ MulAction.stabilizer G s) :=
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

@[simp] lemma forallVar_apply {f : VarTileSetFunction (Y × Z) X Prop H} {s : Set Y} {z : Z}
    {t : ιₜ → X} :
    f.ForallVar s z t ↔ ∀ y ∈ s, f (y, z) t :=
  Iff.rfl

lemma forallVar_comp₂_and (f f' : VarTileSetFunction (Y × Z) X Prop H) (s : Set Y) :
    (f.comp₂ f' (· ∧ ·)).ForallVar s = (f.ForallVar s).comp₂ (f'.ForallVar s) (· ∧ ·) := by
  ext
  simp [forall_and]

end VarTileSetFunction

namespace TileSetFunction

variable (Y) in
/-- Converting a `TileSetFunction X α H` to a `VarTileSetFunction Y X α H` that ignores its
first argument. -/
def toVarTileSetFunction (f : TileSetFunction X α H) : VarTileSetFunction Y X α H :=
  ⟨fun {ιₜ} ↦ const Y f.toFun, by simp, fun _ _ hg ↦ by simp [hg]⟩

@[simp] lemma toVarTileSetFunction_apply (f : TileSetFunction X α H) (y : Y)
    (t : ιₜ → X) : f.toVarTileSetFunction Y y t = f t :=
  rfl

variable (Y X H) in
@[simp] lemma toVarTileSetFunction_const (a : α) :
    (TileSetFunction.const X H a).toVarTileSetFunction Y = VarTileSetFunction.const Y X H a :=
  rfl

variable (Y) in
lemma toVarTileSetFunction_comp (f : TileSetFunction X α H) (fab : α → β) :
    (f.comp fab).toVarTileSetFunction Y = (f.toVarTileSetFunction Y).comp fab :=
  rfl

variable (Y) in
lemma toVarTileSetFunction_comp₂ (f : TileSetFunction X α H) (f' : TileSetFunction X β H)
    (fabg : α → β → γ) : (f.comp₂ f' fabg).toVarTileSetFunction Y =
      (f.toVarTileSetFunction Y).comp₂ (f'.toVarTileSetFunction Y) fabg :=
  rfl

variable (Y) in
lemma toVarTileSetFunction_ofLE (f : TileSetFunction X α H) {H' : Subgroup G} (h : H' ≤ H) :
    (f.ofLE h).toVarTileSetFunction Y = (f.toVarTileSetFunction Y).ofLE h :=
  rfl

@[simp] lemma toVarTileSetFunction_toTileSetFunction (f : TileSetFunction X α H) (y : Y) :
    (f.toVarTileSetFunction Y).toTileSetFunction y = f.ofLE inf_le_left :=
  rfl

end TileSetFunction

end IndexedFamily
