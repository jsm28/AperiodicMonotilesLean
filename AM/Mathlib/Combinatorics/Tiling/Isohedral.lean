/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import AM.Mathlib.Combinatorics.Tiling.Disjoint
public import AM.Mathlib.Combinatorics.Tiling.TileProperties
public import AM.Mathlib.Combinatorics.Tiling.Union
public import AM.Mathlib.GroupTheory.GroupAction.IndexedFamily.SymmetryGroup
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Isohedral numbers of tilings and protosets

This file defines the action of a tiling's symmetry group on the tiles of that tiling, and
isohedral numbers of tilings and protosets in a discrete context.

The isohedral number of a tiling is the number of orbits of tiles under the action of its
symmetry group.  We define this for an arbitrary indexed family of tiles.  The isohedral number of
a protoset (possibly with matching rules) is the minimum of the isohedral numbers of tilings by
that protoset (that satisfy those matching rules).

## Main definitions

* `isohedralNumber`: A `TileSetFunction` for the isohedral number of a family of tiles, as a
`Cardinal`.

* `isohedralNumberNat`: A `TileSetFunction` for the isohedral number of a family of tiles, as a
natural number.

* `Protoset.isohedralNumber`: The isohedral number of a protoset, as a `Cardinal`.

* `Protoset.isohedralNumberNat`: The isohedral number of a protoset, as a natural number.

## References

* [Branko Grünbaum and G. C. Shephard, *Tilings and Patterns*][GrunbaumShephard1987]
-/

@[expose] public section


noncomputable section

namespace DiscreteTiling

open Function IndexedFamily
open scoped Cardinal Pointwise

variable {G X ιₚ ιₜ : Type*} [Group G] [MulAction G X] {ps : Protoset G X ιₚ}

instance (t : ιₜ → X) : SMul (symmetryGroup G t) (Set.range t) where
  smul g pt := ⟨(g : G) • ↑pt,
    smul_mem_range_of_mem_symmetryGroup_of_mem_range g.property pt.property⟩

lemma coe_symmetryGroup_smul (t : ιₜ → X) (g : symmetryGroup G t)
    (pt : Set.range t) : ((g • pt : Set.range t) : X) =
      g • (pt : X) :=
  rfl

instance (t : ιₜ → X) : MulAction (symmetryGroup G t) (Set.range t) where
  __ : SMul (symmetryGroup G t) (Set.range t) := inferInstance
  one_smul pt := by
    simp [Subtype.ext_iff, coe_symmetryGroup_smul]
  mul_smul x y pt := by
    simp [Subtype.ext_iff, coe_symmetryGroup_smul, mul_smul]

lemma mem_smul_symmetryGroup_iff {t : ιₜ → PlacedTile ps} {g : symmetryGroup G t}
    {pt : Set.range t} {x : X} :
    x ∈ ((g • pt : Set.range t) : PlacedTile ps) ↔ x ∈ g • (pt : PlacedTile ps) :=
  Iff.rfl

lemma smul_mem_smul_symmetryGroup_iff {t : ιₜ → PlacedTile ps} (g : symmetryGroup G t)
    {pt : Set.range t} {x : X} :
    g • x ∈ ((g • pt : Set.range t) : PlacedTile ps) ↔
      x ∈ (pt : PlacedTile ps) := by
  simp [mem_smul_symmetryGroup_iff, Subgroup.smul_def]

lemma mem_smul_symmetryGroup_iff_smul_inv_mem {t : ιₜ → PlacedTile ps} (g : symmetryGroup G t)
    {pt : Set.range t} {x : X} :
    x ∈ ((g • pt : Set.range t) : PlacedTile ps) ↔
      g⁻¹ • x ∈ (pt : PlacedTile ps) := by
  simp_rw [mem_smul_symmetryGroup_iff, Subgroup.smul_def, Subgroup.coe_inv,
           PlacedTile.mem_smul_iff_smul_inv_mem]

lemma mem_inv_smul_symmetryGroup_iff_smul_mem {t : ιₜ → PlacedTile ps} (g : symmetryGroup G t)
    {pt : Set.range t} {x : X} :
    x ∈ ((g⁻¹ • pt : Set.range t) : PlacedTile ps) ↔
      g • x ∈ (pt : PlacedTile ps) := by
  simp_rw [mem_smul_symmetryGroup_iff, Subgroup.smul_def, Subgroup.coe_inv,
           PlacedTile.mem_inv_smul_iff_smul_mem]

/-- An equivalence between the orbits of tiles in a family acted on by a group element and the
orbits in the original family. -/
def smulOrbitEquiv (g : G) (t : ιₜ → X) :
    MulAction.orbitRel.Quotient (symmetryGroup G (g • t)) (Set.range (g • t)) ≃
      MulAction.orbitRel.Quotient (symmetryGroup G t) (Set.range t) where
  toFun pt := Quotient.liftOn' pt
    (fun x ↦ ⟦⟨g⁻¹ • ↑x, by obtain ⟨_, _, rfl⟩ := x; simp⟩⟧)
    (fun x y h ↦ by
      convert Quotient.eq''.2 ?_
      rw [MulAction.orbitRel_apply] at h ⊢
      simp only [MulAction.mem_orbit_iff, Subtype.exists, Subtype.ext_iff] at h
      simp only [MulAction.mem_orbit_iff, Subtype.exists, Subtype.ext_iff]
      rcases h with ⟨a, ha, haa⟩
      change a • (y : X) = x at haa
      refine ⟨g⁻¹ * a * g, mem_symmetryGroup_smul_iff'.1 ha, ?_⟩
      change (g⁻¹ * a * g) • (g⁻¹ • (y : X)) = g⁻¹ • ↑x
      simpa [mul_smul] using haa)
  invFun pt := Quotient.liftOn' pt
    (fun x ↦ ⟦⟨g • ↑x, by obtain ⟨_, _, rfl⟩ := x; simp⟩⟧)
    (fun x y h ↦ by
      convert Quotient.eq''.2 ?_
      rw [MulAction.orbitRel_apply] at h ⊢
      simp only [MulAction.mem_orbit_iff, Subtype.exists, Subtype.ext_iff] at h
      simp only [MulAction.mem_orbit_iff, Subtype.exists, Subtype.ext_iff]
      rcases h with ⟨a, ha, haa⟩
      change a • (y : X) = x at haa
      refine ⟨g * a * g⁻¹, (mem_symmetryGroup_smul_iff g).2 ha, ?_⟩
      change (g * a * g⁻¹) • (g • (y : X)) = g • ↑x
      simpa [mul_smul] using haa)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn
    simp only [Quotient.liftOn'_mk'']
    convert rfl
    simp
  right_inv := by
    intro x
    induction x using Quotient.inductionOn
    simp only [Quotient.liftOn'_mk'']
    convert rfl
    simp

variable (G) in
/-- The number of orbits of tiles under the action of the symmetry group of a family. This
definition actually uses the set of tiles, but it does not matter if there are duplicate tiles
because duplicate tiles are always equivalent under the symmetry group when considered to act by
the combination of a group element and a permutation of the index type. -/
def isohedralNumber : TileSetFunction X Cardinal (⊤ : Subgroup G) :=
  ⟨fun {ιₜ : Type*} (t : ιₜ → X) ↦
    #(MulAction.orbitRel.Quotient (symmetryGroup G t) (Set.range t)),
  by
    refine fun {ιₜ ιₜ'} (f t) ↦
      Cardinal.eq.2 ⟨Quotient.congr (Set.equivOfEq (by simp)) fun x y ↦ ?_⟩
    simp_rw [MulAction.orbitRel_apply]
    simp only [MulAction.mem_orbit_iff, Subtype.exists, symmetryGroup_comp,
               Set.equivOfEq_apply, Subtype.ext_iff]
    exact Iff.rfl,
  fun {ιₜ g} (t _) ↦ Cardinal.eq.2 ⟨smulOrbitEquiv g t⟩⟩

variable (G) in
lemma isohedralNumber_eq_card (t : ιₜ → X) :
    isohedralNumber G t = #(MulAction.orbitRel.Quotient (symmetryGroup G t) (Set.range t)) :=
  rfl

lemma isohedralNumber_le_one_iff {t : ιₜ → X} :
    isohedralNumber G t ≤ 1 ↔ MulAction.IsPretransitive (symmetryGroup G t)
    (Set.range t) := by
  rw [isohedralNumber_eq_card, Cardinal.le_one_iff_subsingleton,
      MulAction.pretransitive_iff_subsingleton_quotient]

lemma isohedralNumber_ne_zero_iff (t : ιₜ → X) :
    isohedralNumber G t ≠ 0 ↔ Nonempty ιₜ := by
  rw [isohedralNumber_eq_card, Cardinal.mk_ne_zero_iff, nonempty_quotient_iff,
      Set.nonempty_coe_sort, Set.range_nonempty_iff_nonempty]

lemma isohedralNumber_eq_zero_iff (t : ιₜ → X) :
    isohedralNumber G t = 0 ↔ IsEmpty ιₜ := by
  rw [← not_iff_not, not_isEmpty_iff]
  exact isohedralNumber_ne_zero_iff t

lemma isohedralNumber_eq_one_iff {t : ιₜ → X} :
    isohedralNumber G t = 1
      ↔ Nonempty ιₜ ∧ MulAction.IsPretransitive (symmetryGroup G t) (Set.range t) := by
  refine ⟨fun h ↦ ⟨(isohedralNumber_ne_zero_iff (G := G) t).1 ?_,
            isohedralNumber_le_one_iff.1 h.le⟩,
          fun ⟨hn, ht⟩ ↦ (le_antisymm
            (isohedralNumber_le_one_iff.2 ht)
            (Cardinal.one_le_iff_ne_zero.2 ((isohedralNumber_ne_zero_iff t).2 hn)))⟩
  simp [h]

lemma aleph0_le_isohedralNumber_iff {t : ιₜ → X} :
    ℵ₀ ≤ isohedralNumber G t ↔
      Infinite (MulAction.orbitRel.Quotient (symmetryGroup G t) (Set.range t)) := by
  rw [Cardinal.infinite_iff, isohedralNumber_eq_card]

lemma isohedralNumber_lt_aleph0_iff {t : ιₜ → X} :
    isohedralNumber G t < ℵ₀ ↔
      Finite (MulAction.orbitRel.Quotient (symmetryGroup G t) (Set.range t)) := by
  rw [isohedralNumber_eq_card, Cardinal.mk_lt_aleph0_iff]

variable (G) in
/-- The number of orbits of tiles under the action of the symmetry group of a family, as a
natural number; zero if infinite. -/
def isohedralNumberNat : TileSetFunction X ℕ (⊤ : Subgroup G) :=
  (isohedralNumber G).comp Cardinal.toNat

lemma isohedralNumberNat_eq_card (t : ιₜ → X) :
    isohedralNumberNat G t =
      Nat.card (MulAction.orbitRel.Quotient (symmetryGroup G t) (Set.range t)) :=
  rfl

lemma isohedralNumberNat_eq_one_iff {t : ιₜ → X} :
    isohedralNumberNat G t = 1
      ↔ Nonempty ιₜ ∧ MulAction.IsPretransitive (symmetryGroup G t) (Set.range t) := by
  rw [← isohedralNumber_eq_one_iff]
  simp [isohedralNumberNat]

lemma isohedralNumberNat_eq_zero_iff {t : ιₜ → X} :
    isohedralNumberNat G t = 0 ↔ IsEmpty ιₜ ∨
      Infinite (MulAction.orbitRel.Quotient (symmetryGroup G t) (Set.range t)) := by
  simp [isohedralNumberNat, isohedralNumber_eq_zero_iff, aleph0_le_isohedralNumber_iff]

/-- The symmetry group also acts on pairs of a tile and a point in that tile. -/
def subMulActionTilePoint (t : ιₜ → PlacedTile ps) :
    SubMulAction (symmetryGroup G t) (Prod (Set.range t) X) where
  carrier := {x | x.2 ∈ (x.1 : PlacedTile ps)}
  smul_mem' g x h := by
    rcases x with ⟨pt, x⟩
    simp only [Prod.smul_mk, Set.mem_ofPred_eq, coe_symmetryGroup_smul, Subgroup.smul_def] at h ⊢
    exact (PlacedTile.smul_mem_smul_iff ↑g).2 h

instance (t : ιₜ → PlacedTile ps) : MulAction (symmetryGroup G t)
    {x : Prod (Set.range t) X // x.2 ∈ (x.1 : PlacedTile ps)} :=
  SubMulAction.SMulMemClass.toMulAction (S' := subMulActionTilePoint t)

lemma coe_smul_tilePoint {t : ιₜ → PlacedTile ps} (g : symmetryGroup G t)
    (x : {x : Prod (Set.range t) X // x.2 ∈ (x.1 : PlacedTile ps)}) :
    ((g • x : {x : Prod (Set.range t) X // x.2 ∈ (x.1 : PlacedTile ps)}) : Prod _ _) =
      g • (x : Prod (Set.range t) X) :=
  rfl

/-- Map from the quotient by the action of the symmetry group on pairs of a tile and a point in
that tile to the quotient by the action on tiles. -/
def quotientPlacedTileOfquotientTilePoint (t : ιₜ → PlacedTile ps) :
    MulAction.orbitRel.Quotient (symmetryGroup G t)
      {x : Prod (Set.range t) X // x.2 ∈ (x.1 : PlacedTile ps)} →
        MulAction.orbitRel.Quotient (symmetryGroup G t) (Set.range t) :=
  Subtype.val ∘
  Setoid.comapQuotientEquiv _ _ ∘
  Quot.mapRight (MulAction.orbitRel_le_fst _ _ _) ∘
  Subtype.val ∘
  Setoid.comapQuotientEquiv _ _ ∘
  (Quotient.congrRight <| Setoid.ext_iff.1 <|
    SubMulAction.orbitRel_of_subMul (subMulActionTilePoint t))

/-- Map from the quotient by the action of the symmetry group on pairs of a tile and a point in
that tile to the quotient by the action on points. -/
def quotientPointOfquotientTilePoint (t : ιₜ → PlacedTile ps) :
    MulAction.orbitRel.Quotient (symmetryGroup G t)
      {x : Prod (Set.range t) X // x.2 ∈ (x.1 : PlacedTile ps)} →
        MulAction.orbitRel.Quotient (symmetryGroup G t) X :=
  Subtype.val ∘
  Setoid.comapQuotientEquiv _ _ ∘
  Quot.mapRight (MulAction.orbitRel_le_snd _ _ _) ∘
  Subtype.val ∘
  Setoid.comapQuotientEquiv _ _ ∘
  (Quotient.congrRight <| Setoid.ext_iff.1 <|
    SubMulAction.orbitRel_of_subMul (subMulActionTilePoint t))

@[simp] lemma quotientPlacedTileOfquotientTilePoint_apply_mk {t : ιₜ → PlacedTile ps}
    (x : {x : Prod (Set.range t) X // x.2 ∈ (x.1 : PlacedTile ps)}) :
    (quotientPlacedTileOfquotientTilePoint t) ⟦x⟧ = ⟦(Subtype.val x).1⟧ :=
  rfl

@[simp] lemma quotientPointOfquotientTilePoint_apply_mk {t : ιₜ → PlacedTile ps}
    (x : {x : Prod (Set.range t) X // x.2 ∈ (x.1 : PlacedTile ps)}) :
      (quotientPointOfquotientTilePoint t) ⟦x⟧ = ⟦(Subtype.val x).2⟧ :=
  rfl

lemma surjective_quotientPlacedTileOfquotientTilePoint {t : ιₜ → PlacedTile ps}
    (h : TilesNonempty t) :
    Surjective (quotientPlacedTileOfquotientTilePoint t) := by
  intro x
  induction x using Quotient.inductionOn with
  | h pt =>
    rcases pt with ⟨pt, i, rfl⟩
    obtain ⟨x, hx⟩ := h i
    exact ⟨⟦⟨(⟨t i, Set.mem_range_self _⟩, x), hx⟩⟧, rfl⟩

lemma surjective_quotientPointOfquotientTilePoint {t : ιₜ → PlacedTile ps} (h : UnionEqUniv t) :
    Surjective (quotientPointOfquotientTilePoint t) := by
  intro x
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨pt, hpt, hp⟩ := UnionEqUniv.exists_mem_mem h p
    exact ⟨⟦⟨(⟨pt, hpt⟩, p), hp⟩⟧, rfl⟩

lemma preimage_quotientPlacedTileOfquotientTilePoint_eq_range {t : ιₜ → PlacedTile ps}
    (pt : Set.range t) : (quotientPlacedTileOfquotientTilePoint t) ⁻¹' {⟦pt⟧} =
      Set.range (fun x : {x // x ∈ (pt : PlacedTile ps)} ↦ ⟦⟨(pt, x), x.property⟩⟧) := by
  refine Set.Subset.antisymm (fun x h ↦ ?_) (Set.range_subset_iff.2 fun x ↦ (Set.mem_singleton _))
  rw [Set.mem_preimage] at h
  induction x using Quotient.inductionOn with
  | h pt' =>
    rcases pt' with ⟨⟨pt', x⟩, hx⟩
    simp only [quotientPlacedTileOfquotientTilePoint_apply_mk, Set.mem_singleton_iff] at h
    rw [← @Quotient.mk''_eq_mk, Quotient.eq''] at h
    rcases h with ⟨g, rfl⟩
    dsimp only at hx
    rw [mem_smul_symmetryGroup_iff_smul_inv_mem] at hx
    refine ⟨⟨g⁻¹ • x, hx⟩, ?_⟩
    simp only
    rw [← @Quotient.mk''_eq_mk, Quotient.eq'', MulAction.orbitRel_apply]
    refine ⟨g⁻¹, Subtype.ext_iff.2 ?_⟩
    simp [coe_smul_tilePoint]

lemma preimage_quotientPointOfquotientTilePoint_eq_range {t : ιₜ → PlacedTile ps} (x : X) :
    quotientPointOfquotientTilePoint t ⁻¹' {⟦x⟧} =
      Set.range (fun pt : {pt // pt ∈ Set.range t ∧ x ∈ pt} ↦
        ⟦⟨(⟨pt, pt.property.1⟩, x), pt.property.2⟩⟧) := by
  refine Set.Subset.antisymm (fun y h ↦ ?_) (Set.range_subset_iff.2 fun y ↦ (Set.mem_singleton _))
  rw [Set.mem_preimage] at h
  induction y using Quotient.inductionOn with
  | h pt' =>
    rcases pt' with ⟨⟨pt', y⟩, hy⟩
    simp only [quotientPointOfquotientTilePoint_apply_mk, Set.mem_singleton_iff] at h
    rw [← @Quotient.mk''_eq_mk, Quotient.eq''] at h
    rcases h with ⟨g, rfl⟩
    dsimp only at hy
    rw [← mem_inv_smul_symmetryGroup_iff_smul_mem] at hy
    refine ⟨⟨(g⁻¹ • pt' : Set.range t),
             (g⁻¹ • pt' : Set.range t).property, hy⟩, ?_⟩
    simp only
    rw [← @Quotient.mk''_eq_mk, Quotient.eq'', MulAction.orbitRel_apply]
    refine ⟨g⁻¹, Subtype.ext_iff.2 ?_⟩
    simp [coe_smul_tilePoint]

lemma finite_preimage_quotientPlacedTileOfquotientTilePoint {t : ιₜ → PlacedTile ps}
    {pt : Set.range t} (h : ((pt : PlacedTile ps) : Set X).Finite) :
    (quotientPlacedTileOfquotientTilePoint t ⁻¹' {⟦pt⟧}).Finite := by
  have := h.to_subtype
  rw [preimage_quotientPlacedTileOfquotientTilePoint_eq_range]
  exact Set.finite_range _

lemma finite_preimage_quotientPointOfquotientTilePoint {t : ιₜ → PlacedTile ps} (x : X)
    (h : FiniteDistinctIntersectionsOn {x} t) :
    (quotientPointOfquotientTilePoint t ⁻¹' {⟦x⟧}).Finite := by
  have hf := (h x (Set.mem_singleton _)).to_subtype
  rw [Set.coe_ofPred] at hf
  rw [preimage_quotientPointOfquotientTilePoint_eq_range]
  exact Set.finite_range _

lemma finite_quotient_tilePoint_of_isohedralNumber_lt_aleph0 {t : ιₜ → PlacedTile ps}
    (h : isohedralNumber G t < ℵ₀) (hf : TilesFinite t) :
    Finite (MulAction.orbitRel.Quotient (symmetryGroup G t)
      {x : Prod (Set.range t) X // x.2 ∈ (x.1 : PlacedTile ps)}) := by
  rw [← Set.finite_univ_iff, ← Set.preimage_univ (f := quotientPlacedTileOfquotientTilePoint t),
    ← Set.biUnion_preimage_singleton]
  rw [isohedralNumber_lt_aleph0_iff] at h
  refine Finite.Set.finite_biUnion _ _ fun pt _ ↦ ?_
  induction pt using Quotient.inductionOn with
  | h pt =>
    refine finite_preimage_quotientPlacedTileOfquotientTilePoint ?_
    rcases pt with ⟨pt, i, rfl⟩
    exact hf i

lemma isohedralNumber_lt_aleph0_of_finite_quotient_tilePoint {t : ιₜ → PlacedTile ps}
    (hf : Finite (MulAction.orbitRel.Quotient (symmetryGroup G t)
      {x : Prod (Set.range t) X // x.2 ∈ (x.1 : PlacedTile ps)}))
    (hn : TilesNonempty t) : isohedralNumber G t < ℵ₀ := by
  rw [isohedralNumber_lt_aleph0_iff]
  rw [← Set.finite_univ_iff] at hf ⊢
  exact Set.Finite.of_surjOn (quotientPlacedTileOfquotientTilePoint t)
    (Set.surjOn_univ.2 (surjective_quotientPlacedTileOfquotientTilePoint hn)) hf

namespace Protoset

variable {H : Subgroup G}

variable (ιₜ) in
/-- The minimum number of orbits of tiles in any `ιₜ → PlacedTile ps` that satisfies the property
`p`. -/
def isohedralNumber (p : TileSetFunction (PlacedTile ps) Prop H) : Cardinal :=
  ⨅ (t : {x : ιₜ → PlacedTile ps // p x}), DiscreteTiling.isohedralNumber G (t : ιₜ → PlacedTile ps)

lemma isohedralNumber_eq_zero_iff {p : TileSetFunction (PlacedTile ps) Prop H} :
    isohedralNumber ιₜ p = 0 ↔ IsEmpty ιₜ ∨ ∀ t : ιₜ → PlacedTile ps, ¬ p t := by
  simp_rw [isohedralNumber, Cardinal.iInf_eq_zero_iff, DiscreteTiling.isohedralNumber_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨⟨_, _⟩, hi⟩
    · exact Or.inr ((isEmpty_subtype _).1 h)
    · exact Or.inl hi
  · rcases h with h | h
    · simp only [isEmpty_subtype, h, Subtype.exists, exists_prop, and_true]
      rw [← not_exists]
      exact (Classical.em _).symm
    · simp [h, isEmpty_subtype]

lemma isohedralNumber_ne_zero_iff {p : TileSetFunction (PlacedTile ps) Prop H} :
    isohedralNumber ιₜ p ≠ 0 ↔ Nonempty ιₜ ∧ ∃ t : ιₜ → PlacedTile ps, p t := by
  simp [isohedralNumber_eq_zero_iff, not_or]

lemma le_isohedralNumber_iff {p : TileSetFunction (PlacedTile ps) Prop H} {c : Cardinal}
    (h : c ≠ 0) :
    c ≤ isohedralNumber ιₜ p ↔
      (∃ t : ιₜ → PlacedTile ps, p t) ∧
        ∀ t : ιₜ → PlacedTile ps, p t → c ≤ DiscreteTiling.isohedralNumber G t := by
  rw [isohedralNumber]
  by_cases he : ∃ t : ιₜ → PlacedTile ps, p t
  · simp only [he, true_and]
    rcases he with ⟨xt, hpxt⟩
    have : Nonempty {t : ιₜ → PlacedTile ps // p t} := ⟨xt, hpxt⟩
    rw [le_ciInf_iff']
    exact ⟨fun h ↦ fun t ht ↦ h ⟨t, ht⟩, fun h ⟨t, ht⟩ ↦ h t ht⟩
  · simp only [not_exists] at he
    simp only [he, exists_false, IsEmpty.forall_iff, implies_true, and_true, iff_false, not_le,
      iInf]
    rw [← pos_iff_ne_zero] at h
    convert h
    convert Cardinal.sInf_empty
    simpa [isEmpty_subtype] using he

lemma isohedralNumber_eq_one_iff {p : TileSetFunction (PlacedTile ps) Prop H} :
    isohedralNumber ιₜ p = 1 ↔ Nonempty ιₜ ∧ ∃ t : ιₜ → PlacedTile ps, p t
      ∧ MulAction.IsPretransitive (symmetryGroup G t) (Set.range t) := by
  rw [isohedralNumber, iInf]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Set.eq_empty_or_nonempty (Set.range fun (t : {x : ιₜ → PlacedTile ps // p x}) ↦
      DiscreteTiling.isohedralNumber G (t : ιₜ → PlacedTile ps)) with he | hn
    · simp [he] at h
    · have h' := csInf_mem hn
      simp only [h, Set.mem_range, Subtype.exists,
        DiscreteTiling.isohedralNumber_eq_one_iff] at h'
      rcases h' with ⟨t, hp, hni, hm⟩
      exact ⟨hni, t, hp, hm⟩
  · rcases h with ⟨hn, t, hp, ht⟩
    have hi := DiscreteTiling.isohedralNumber_eq_one_iff.2 ⟨hn, ht⟩
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · change DiscreteTiling.isohedralNumber G
        ((⟨t, hp⟩ : {x : ιₜ → PlacedTile ps // p x}) : ιₜ → PlacedTile ps) = 1 at hi
      rw [← hi]
      exact Set.mem_range_self _
    · intro c
      rw [Set.mem_range, Cardinal.one_le_iff_ne_zero]
      rintro ⟨t', rfl⟩
      rwa [DiscreteTiling.isohedralNumber_ne_zero_iff]

variable (ιₜ) in
/-- The minimum number of orbits of tiles in any `ιₜ → PlacedTile ps` that satisfies the property
`p`, as a natural number; zero if infinite or if no such family exists. -/
def isohedralNumberNat (p : TileSetFunction (PlacedTile ps) Prop H) : ℕ :=
  Cardinal.toNat <| isohedralNumber ιₜ p

lemma isohedralNumberNat_eq_one_iff {p : TileSetFunction (PlacedTile ps) Prop H} :
    isohedralNumberNat ιₜ p = 1 ↔ Nonempty ιₜ ∧ ∃ t : ιₜ → PlacedTile ps, p t
      ∧ MulAction.IsPretransitive (symmetryGroup G t) (Set.range t) := by
  rw [← isohedralNumber_eq_one_iff]
  simp [isohedralNumberNat]

end Protoset

end DiscreteTiling
