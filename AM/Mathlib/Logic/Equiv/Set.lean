/-
Copyright (c) 2026 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Logic.Equiv.Set

/-! Definitions to upstream to Mathlib.Logic.Equiv.Set -/

@[expose] public section

universe u

open Function Set

namespace Equiv
variable {α β γ δ : Type*}

/-- If two functions are injective and have the same range, the corresponding equivalence between
the domains. -/
noncomputable def ofRangeEqOfInjective {f : α → γ} {g : β → γ} (h : range f = range g)
    (h₁ : Injective f) (h₂ : Injective g) : α ≃ β :=
  ((ofInjective f h₁).trans (Equiv.cast (congrArg _ h))).trans
    (ofInjective g h₂).symm

@[simp] lemma ofRangeEqOfInjective_symm {f : α → γ} {g : β → γ} (h : range f = range g)
    (h₁ : Injective f) (h₂ : Injective g) :
    (ofRangeEqOfInjective h h₁ h₂).symm = ofRangeEqOfInjective h.symm h₂ h₁ := by
  ext
  simp [ofRangeEqOfInjective, ← Equiv.cast_symm, Equiv.cast_apply]

@[simp] lemma ofRangeEqOfInjective_self {f : α → γ} (h : Injective f) :
    ofRangeEqOfInjective rfl h h = Equiv.refl _ := by
  simp [ofRangeEqOfInjective]

@[simp] lemma ofRangeEqOfInjective_trans {f₁ : α → δ} {f₂ : β → δ} {f₃ : γ → δ}
    (h₁₂ : range f₁ = range f₂) (h₂₃ : range f₂ = range f₃)
    (h₁ : Injective f₁) (h₂ : Injective f₂) (h₃ : Injective f₃) :
    (ofRangeEqOfInjective h₁₂ h₁ h₂).trans (ofRangeEqOfInjective h₂₃ h₂ h₃) =
      ofRangeEqOfInjective (h₁₂.trans h₂₃) h₁ h₃ := by
  ext
  simp [ofRangeEqOfInjective]

lemma apply_ofRangeEqOfInjective_apply {f : α → γ} {g : β → γ} (h : Set.range f = Set.range g)
    (h₁ : Injective f) (h₂ : Injective g) (x : α) :
    g (ofRangeEqOfInjective h h₁ h₂ x) = f x := by
  simp only [ofRangeEqOfInjective, Equiv.coe_trans, comp_apply,
    Equiv.ofInjective_apply, Equiv.cast_apply]
  rw [Equiv.apply_ofInjective_symm h₂]
  simp [h]

@[simp] lemma comp_ofRangeEqOfInjective {f : α → γ} {g : β → γ} (h : Set.range f = Set.range g)
    (h₁ : Injective f) (h₂ : Injective g) :
    g ∘ (ofRangeEqOfInjective h h₁ h₂) = f := by
  ext
  simp [apply_ofRangeEqOfInjective_apply]

end Equiv
