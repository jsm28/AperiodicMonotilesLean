/-
Copyright (c) 2026 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise

import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Symmetry groups

This file defines symmetry groups of indexed families acted on by a group.

## Main definitions

* `symmetryGroup`: The group of symmetries preserving an indexed family up to permutation of the
indices.

## References

* [Branko Grünbaum and G. C. Shephard, *Tilings and Patterns*][GrunbaumShephard1987]
-/


public section

namespace DiscreteTiling

open Function
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

variable {ιₜ ιₜ' E : Type*}
variable [EquivLike E ιₜ' ιₜ]

/-- If two indexed families are injective and have the same range, this equivalence maps
one index type to the other. -/
@[expose] noncomputable def equivOfRangeEqOfInjective {t₁ : ιₜ → X} {t₂ : ιₜ' → X}
    (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁) (h₂ : Injective t₂) : ιₜ' ≃ ιₜ :=
  ((Equiv.ofInjective t₂ h₂).trans (Equiv.cast (congrArg _ h.symm))).trans
    (Equiv.ofInjective t₁ h₁).symm

@[simp] lemma comp_equivOfRangeEqOfInjective {t₁ : ιₜ → X} {t₂ : ιₜ' → X}
    (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁) (h₂ : Injective t₂) :
    t₁ ∘ (equivOfRangeEqOfInjective h h₁ h₂) = t₂ := by
  ext i : 2
  simp only [equivOfRangeEqOfInjective, Equiv.coe_trans, comp_apply,
    Equiv.ofInjective_apply, Equiv.cast_apply]
  rw [Equiv.apply_ofInjective_symm h₁, Subtype.coe_eq_iff]
  refine ⟨h ▸ Set.mem_range_self _, ?_⟩
  rw [cast_eq_iff_heq, Subtype.heq_iff_coe_eq]
  simp [h]

@[simp] lemma comp_equivOfRangeEqOfInjective_symm {t₁ : ιₜ → X} {t₂ : ιₜ' → X}
    (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁) (h₂ : Injective t₂) :
    t₂ ∘ (equivOfRangeEqOfInjective h h₁ h₂).symm = t₁ := by
  ext i : 2
  simp only [equivOfRangeEqOfInjective, Equiv.symm_trans, Equiv.symm_symm, Equiv.coe_trans,
    comp_apply, Equiv.ofInjective_apply, ← Equiv.cast_symm, Equiv.cast_apply]
  rw [Equiv.apply_ofInjective_symm h₂, Subtype.coe_eq_iff]
  refine ⟨h ▸ Set.mem_range_self _, ?_⟩
  rw [cast_eq_iff_heq, Subtype.heq_iff_coe_eq]
  simp [h]

/-- The action of both a group element and a permutation of the index type on an indexed family,
used in defining the symmetry group. -/
scoped instance : MulAction (G × Equiv.Perm ιₜ) (ιₜ → X) where
  smul g t := (g.fst • t) ∘ g.snd.symm
  one_smul _ := funext <| fun _ ↦ one_smul _ _
  mul_smul g h t := funext <| fun i ↦ by
    change (g.1 * h.1) • t ((g.2 * h.2)⁻¹ i) = g.1 • h.1 • t (h.2⁻¹ (g.2⁻¹ i))
    simp [mul_smul]

lemma smul_prod_eq_reindex (g : G) (f : Equiv.Perm ιₜ) (t : ιₜ → X) :
    (g, f) • t = (g • t) ∘ f.symm :=
  rfl

lemma smul_prod_apply (g : G) (f : Equiv.Perm ιₜ) (t : ιₜ → X) (i : ιₜ) :
    ((g, f) • t) i = g • t (f.symm i) :=
  rfl

@[simp] lemma smul_prod_one (g : G) (t : ιₜ → X) : (g, (1 : Equiv.Perm ιₜ)) • t = g • t :=
  rfl

@[simp] lemma smul_prod_refl (g : G) (t : ιₜ → X) :
    (g, (Equiv.refl ιₜ : Equiv.Perm ιₜ)) • t = g • t :=
  rfl

variable (G) in
/-- The symmetry group of an indexed family is the subgroup of `G` that preserves the members of the
family up to permutation of the indices. -/
@[expose] def symmetryGroup (t : ιₜ → X) : Subgroup G :=
  (MulAction.stabilizer (G × Equiv.Perm ιₜ) t).map (MonoidHom.fst _ _)

/-- A group element is in the symmetry group if and only if there is a permutation of the indices
such that mapping by the group element and that permutation preserves the family. -/
lemma mem_symmetryGroup_iff_exists {t : ιₜ → X} {g : G} :
    g ∈ symmetryGroup G t ↔ ∃ f : Equiv.Perm ιₜ, (g • t) ∘ f = t := by
  simp_rw [symmetryGroup, Subgroup.mem_map, MulAction.mem_stabilizer_iff]
  change (∃ x : G × Equiv.Perm ιₜ, _ ∧ x.1 = g) ↔ _
  refine ⟨fun ⟨⟨g', f⟩, ⟨h, hg⟩⟩ ↦ ⟨f.symm, ?_⟩, fun ⟨f, h⟩ ↦ ⟨(g, f.symm), h, rfl⟩⟩
  dsimp only at hg
  subst hg
  exact h

/-- If `g` is in the symmetry group, the image of any member of the family `t` under `g` is in
`t`. -/
lemma exists_smul_eq_of_mem_symmetryGroup {t : ιₜ → X} {g : G} (i : ιₜ)
    (hg : g ∈ symmetryGroup G t) : ∃ j, g • (t i) = t j := by
  rw [mem_symmetryGroup_iff_exists] at hg
  rcases hg with ⟨f, h⟩
  refine ⟨f.symm i, ?_⟩
  nth_rewrite 2 [← h]
  simp

/-- If `g` is in the symmetry group, every member of the family `t` is the image under `g` of member
of `t`. -/
lemma exists_smul_eq_of_mem_symmetryGroup' {t : ιₜ → X} {g : G} (i : ιₜ)
    (hg : g ∈ symmetryGroup G t) : ∃ j, g • (t j) = t i := by
  rcases exists_smul_eq_of_mem_symmetryGroup i (inv_mem hg) with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  simp [← hj]

/-- If `g` is in the symmetry group, the image of any member of the family under `g` is in `t`. -/
lemma smul_mem_range_of_mem_range_of_mem_symmetryGroup {t : ιₜ → X} {g : G} {x : X}
    (hg : g ∈ symmetryGroup G t) (hx : x ∈ Set.range t) : g • x ∈ Set.range t := by
  rcases hx with ⟨i, rfl⟩
  rcases exists_smul_eq_of_mem_symmetryGroup i hg with ⟨j, hj⟩
  simp_rw [Set.mem_range]
  exact ⟨j, hj.symm⟩

/-- If `g` is in the symmetry group, every member of the family `t` is the image under `g` of some
member of the family. -/
lemma exists_smul_eq_of_mem_range_of_mem_symmetryGroup {t : ιₜ → X} {g : G} {x : X}
    (hg : g ∈ symmetryGroup G t) (hx : x ∈ Set.range t) : ∃ x' ∈ Set.range t, g • x' = x := by
  rcases hx with ⟨i, rfl⟩
  rcases exists_smul_eq_of_mem_symmetryGroup' i hg with ⟨j, hj⟩
  exact ⟨t j, Set.mem_range_self _, hj⟩

variable (G) in
@[simp] lemma symmetryGroup_of_isEmpty [IsEmpty ιₜ] (t : ιₜ → X) : symmetryGroup G t = ⊤ := by
  ext g
  rw [mem_symmetryGroup_iff_exists]
  simp only [Subgroup.mem_top, iff_true]
  exact ⟨Equiv.refl _, Subsingleton.elim _ _⟩

variable (G) in
@[simp] lemma symmetryGroup_comp (t : ιₜ → X) (f : E) :
    symmetryGroup G (t ∘ f) = symmetryGroup G t := by
  ext g
  simp_rw [mem_symmetryGroup_iff_exists]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · refine ⟨((EquivLike.toEquiv f).symm.trans e).trans (EquivLike.toEquiv f), ?_⟩
    ext i
    simpa using congr($he ((EquivLike.toEquiv f).symm i))
  · refine ⟨((EquivLike.toEquiv f).trans e).trans (EquivLike.toEquiv f).symm, ?_⟩
    ext i
    simpa using congr(($he ∘ f) i)

variable (G) in
@[simp] lemma symmetryGroup_comp_of_bijective (t : ιₜ → X) {f : ιₜ' → ιₜ}
    (h : Bijective f) : symmetryGroup G (t.comp f) = symmetryGroup G t :=
  symmetryGroup_comp G t <| Equiv.ofBijective f h

/-- Mapping the indexed family by a group element acts on the symmetry group by conjugation. -/
lemma symmetryGroup_smul (t : ιₜ → X) (g : G) :
    symmetryGroup G (g • t) = (ConjAct.toConjAct g) • symmetryGroup G t := by
  simp_rw [← smul_prod_one, symmetryGroup, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  ext h
  simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, Prod.inv_mk, inv_one, Prod.exists, Prod.mk_mul_mk, one_mul, mul_one,
    MonoidHom.coe_fst, Prod.mk.injEq, exists_eq_right_right, exists_and_right, exists_eq_right,
    Subgroup.mem_smul_pointwise_iff_exists, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
  rw [exists_comm]
  convert Iff.rfl
  rw [exists_and_right]

lemma mem_symmetryGroup_smul_iff {t : ιₜ → X} (g : G) {g' : G} :
    g * g' * g⁻¹ ∈ symmetryGroup G (g • t) ↔ g' ∈ symmetryGroup G t := by
  simp [symmetryGroup_smul, Subgroup.mem_smul_pointwise_iff_exists, ConjAct.smul_def]

lemma mem_symmetryGroup_smul_iff' {t : ιₜ → X} {g g' : G} :
    g' ∈ symmetryGroup G (g • t) ↔ g⁻¹ * g' * g ∈ symmetryGroup G t := by
  convert mem_symmetryGroup_smul_iff g
  simp [mul_assoc]

variable (G) in
lemma symmetryGroup_le_stabilizer_range (t : ιₜ → X) :
    symmetryGroup G t ≤ MulAction.stabilizer G (Set.range t) := by
  simp_rw [IsMemLE.le_iff_mem_imp_mem, mem_symmetryGroup_iff_exists, MulAction.mem_stabilizer_iff]
  rintro g ⟨f, hf⟩
  nth_rewrite 2 [← hf]
  simp [Set.smul_set_range, Pi.smul_def]

variable (G) in
lemma symmetryGroup_eq_stabilizer_range_of_injective (t : ιₜ → X) (h : Injective t) :
    symmetryGroup G t = MulAction.stabilizer G (Set.range t) := by
  refine le_antisymm (symmetryGroup_le_stabilizer_range G t) ?_
  simp_rw [IsMemLE.le_iff_mem_imp_mem, mem_symmetryGroup_iff_exists, MulAction.mem_stabilizer_iff]
  intro g hg
  rw [Set.smul_set_range] at hg
  exact ⟨equivOfRangeEqOfInjective hg ((MulAction.injective _).comp h) h, by simp⟩

end DiscreteTiling
