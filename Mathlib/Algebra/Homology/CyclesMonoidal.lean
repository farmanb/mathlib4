/-
Copyright (c) 2026 Blake Farman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Farman
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# The degree-`0` cycles functor is lax monoidal

Let `C` be a monoidal preadditive category with homology, and let `c : ComplexShape I` be a
complex shape on an additive monoid `I`, satisfying the assumptions under which
`HomologicalComplex C c` is a monoidal category
(see `Mathlib/Algebra/Homology/Monoidal.lean`). In this file, we show that the functor
`HomologicalComplex.cyclesFunctor C c 0 : HomologicalComplex C c ⥤ C` is lax monoidal.

In terms of elements, write $Z^0(K)$ for the cycles of degree `0` of a complex `K`. The
object $K^0 \otimes L^0$ is a summand of $(K \otimes L)^0 = \bigoplus_{i + j = 0} K^i \otimes L^j$,
and the differential of `K ⊗ L` is given by the Leibniz rule
$d(x \otimes y) = dx \otimes y \pm x \otimes dy$. Hence, if `z` and `w` are cycles of degree `0`
in `K` and `L`, then $z \otimes w$ is a cycle of degree `0` in `K ⊗ L`. This gives a morphism
$Z^0(K) \otimes Z^0(L) \to Z^0(K \otimes L)$, which is natural in `K` and `L`, and compatible with
the associativity and unit isomorphisms. The unit of `HomologicalComplex C c` is the unit
of `C` in degree `0`, so that its cycles of degree `0` identify to the unit of `C`.

The assumptions on `C` and `c` are those of `Mathlib/Algebra/Homology/Monoidal.lean`.
They express that the coproducts $\bigoplus_{i + j = n} K^i \otimes L^j$ exist in `C`, and that
the tensor product of `C` commutes with these coproducts in each variable.

## Main definitions

* `HomologicalComplex.cyclesTensor K L`: the morphism
  $Z^0(K) \otimes Z^0(L) \to Z^0(K \otimes L)$ which sends $z \otimes w$ to $z \otimes w$.

## Main results

* The instance `(HomologicalComplex.cyclesFunctor C c 0).LaxMonoidal`. Its unit
  `𝟙_ C ⟶ (𝟙_ (HomologicalComplex C c)).cycles 0` is the inverse of
  `HomologicalComplex.singleObjCyclesSelfIso c 0 (𝟙_ C)`, and its tensorator is
  `HomologicalComplex.cyclesTensor`.
* `HomologicalComplex.cyclesTensor_natural`, `HomologicalComplex.cyclesTensor_associativity`,
  `HomologicalComplex.cyclesTensor_left_unitality` and
  `HomologicalComplex.cyclesTensor_right_unitality`: the axioms of a lax monoidal functor
  for `HomologicalComplex.cyclesTensor`.

## Implementation notes

* The morphism `cyclesTensor K L` is characterised by `cyclesTensor_i`, which computes its
  composition with the monomorphism `(K ⊗ L).iCycles 0`. Each axiom is proved by cancelling
  this monomorphism and reducing to the corresponding property of the inclusions
  `HomologicalComplex.ιTensorObj`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Category

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [CategoryWithHomology C]

/-! ### The tensorator -/

lemma cyclesTensor_aux₁ [(curriedTensor C).Additive] (K L : HomologicalComplex C c) (j : I) :
    (K.iCycles 0 ⊗ₘ L.iCycles 0) ≫ ((curriedTensor C).map (K.d 0 j)).app (L.X 0) = 0 := by
  dsimp
  rw [tensorHom_def', assoc, ← comp_whiskerRight, iCycles_d]
  have : (0 : K.cycles 0 ⟶ K.X j) ▷ L.X 0 = 0 :=
    congr_app ((curriedTensor C).map_zero (K.cycles 0) (K.X j)) (L.X 0)
  rw [this, comp_zero]

lemma cyclesTensor_aux₂ [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
    (K L : HomologicalComplex C c) (j : I) :
    (K.iCycles 0 ⊗ₘ L.iCycles 0) ≫ ((curriedTensor C).obj (K.X 0)).map (L.d 0 j) = 0 := by
  dsimp
  rw [tensorHom_def, assoc, ← whiskerLeft_comp, iCycles_d]
  have : K.X 0 ◁ (0 : L.cycles 0 ⟶ L.X j) = 0 :=
    ((curriedTensor C).obj (K.X 0)).map_zero _ _
  rw [this, comp_zero]

variable [HasZeroObject C]
  [(curriedTensor C).Additive] [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
  [c.TensorSigns]
  [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I]

omit [HasZeroObject C]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- If `z` and `w` are cycles of degree `0` in `K` and `L`, then $z \otimes w$ is a cycle of
degree `0` in `K ⊗ L`: by the Leibniz rule, $d(z \otimes w) = dz \otimes w \pm z \otimes dw = 0$. -/
lemma cyclesTensor_aux (K L : HomologicalComplex C c) :
    ((K.iCycles 0 ⊗ₘ L.iCycles 0) ≫ ιTensorObj K L 0 0 0 (add_zero 0)) ≫
      (tensorObj K L).d 0 (c.next 0) = 0 := by
  rw [assoc, mapBifunctor.d_eq, Preadditive.comp_add, Preadditive.comp_add,
    mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  by_cases h : c.Rel 0 (c.next 0)
  · rw [mapBifunctor.d₁_eq' _ _ _ _ h, mapBifunctor.d₂_eq' _ _ _ _ _ h,
      Linear.comp_units_smul, Linear.comp_units_smul,
      reassoc_of% (cyclesTensor_aux₁ K L (c.next 0)),
      reassoc_of% (cyclesTensor_aux₂ K L (c.next 0))]
    simp
  · rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ h, mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h]
    simp

/-- The morphism $Z^0(K) \otimes Z^0(L) \to Z^0(K \otimes L)$ which sends $z \otimes w$, for cycles
`z` and `w` of degree `0` in `K` and `L`, to the cycle $z \otimes w$ of `K ⊗ L`. This is the
tensorator of the degree-`0` cycles functor. -/
noncomputable def cyclesTensor (K L : HomologicalComplex C c) :
    K.cycles 0 ⊗ L.cycles 0 ⟶ (K ⊗ L).cycles 0 :=
  (tensorObj K L).liftCycles ((K.iCycles 0 ⊗ₘ L.iCycles 0) ≫ ιTensorObj K L 0 0 0 (add_zero 0))
    (c.next 0) rfl (cyclesTensor_aux K L)

@[reassoc (attr := simp)]
lemma cyclesTensor_i (K L : HomologicalComplex C c) :
    cyclesTensor K L ≫ (K ⊗ L).iCycles 0 =
      (K.iCycles 0 ⊗ₘ L.iCycles 0) ≫ ιTensorObj K L 0 0 0 (add_zero 0) :=
  liftCycles_i _ _ _ _ _

/-! ### The axioms of a lax monoidal functor -/

omit [CategoryWithHomology C] in
@[reassoc]
lemma ιTensorObj_tensorHom_f {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂)
    (i₁ i₂ j : I) (h : i₁ + i₂ = j) :
    ιTensorObj K₁ K₂ i₁ i₂ j h ≫ (f ⊗ₘ g).f j =
      (f.f i₁ ⊗ₘ g.f i₂) ≫ ιTensorObj L₁ L₂ i₁ i₂ j h := by
  refine (ι_mapBifunctorMap f g (curriedTensor C) c i₁ i₂ j h).trans ?_
  dsimp
  rw [tensorHom_def, assoc]

@[reassoc]
lemma cyclesTensor_natural {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) :
    (cyclesMap f 0 ⊗ₘ cyclesMap g 0) ≫ cyclesTensor L₁ L₂ =
      cyclesTensor K₁ K₂ ≫ cyclesMap (f ⊗ₘ g) 0 := by
  rw [← cancel_mono ((L₁ ⊗ L₂).iCycles 0), assoc, assoc, cyclesTensor_i, cyclesMap_i,
    cyclesTensor_i_assoc, ιTensorObj_tensorHom_f, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, cyclesMap_i, cyclesMap_i]

lemma cyclesTensor_associativity (K L M : HomologicalComplex C c) :
    (cyclesTensor K L ⊗ₘ 𝟙 (M.cycles 0)) ≫ cyclesTensor (K ⊗ L) M ≫ cyclesMap (α_ K L M).hom 0 =
      (α_ (K.cycles 0) (L.cycles 0) (M.cycles 0)).hom ≫
        (𝟙 (K.cycles 0) ⊗ₘ cyclesTensor L M) ≫ cyclesTensor K (L ⊗ M) := by
  rw [← cancel_mono ((K ⊗ (L ⊗ M)).iCycles 0)]
  simp only [assoc, cyclesMap_i, cyclesTensor_i, cyclesTensor_i_assoc,
    tensorHom_comp_tensorHom_assoc, id_comp]
  have h₁ : ιTensorObj K L 0 0 0 (add_zero 0) ▷ M.X 0 ≫
      ιTensorObj (K ⊗ L) M 0 0 0 (add_zero 0) ≫ (α_ K L M).hom.f 0 =
      (α_ (K.X 0) (L.X 0) (M.X 0)).hom ≫ K.X 0 ◁ ιTensorObj L M 0 0 0 (add_zero 0) ≫
        ιTensorObj K (L ⊗ M) 0 0 0 (add_zero 0) := by
    have := GradedObject.Monoidal.ιTensorObj₃'_associator_hom K.X L.X M.X 0 0 0 0 (by simp)
    rwa [GradedObject.Monoidal.ιTensorObj₃'_eq _ _ _ _ _ _ _ _ 0 (add_zero 0),
      GradedObject.Monoidal.ιTensorObj₃_eq _ _ _ _ _ _ _ _ 0 (add_zero 0), assoc] at this
  have h₂ : ((K.iCycles 0 ⊗ₘ L.iCycles 0) ≫ ιTensorObj K L 0 0 0 (add_zero 0) ⊗ₘ M.iCycles 0) =
      ((K.iCycles 0 ⊗ₘ L.iCycles 0) ⊗ₘ M.iCycles 0) ≫
        ιTensorObj K L 0 0 0 (add_zero 0) ▷ M.X 0 := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, comp_id]
  have h₃ : (K.iCycles 0 ⊗ₘ (L.iCycles 0 ⊗ₘ M.iCycles 0) ≫ ιTensorObj L M 0 0 0 (add_zero 0)) =
      (K.iCycles 0 ⊗ₘ (L.iCycles 0 ⊗ₘ M.iCycles 0)) ≫
        K.X 0 ◁ ιTensorObj L M 0 0 0 (add_zero 0) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, comp_id]
  rw [h₂, h₃, assoc, h₁, associator_naturality_assoc, assoc]

lemma cyclesTensor_left_unitality (K : HomologicalComplex C c) :
    (λ_ (K.cycles 0)).hom =
      ((singleObjCyclesSelfIso c 0 (𝟙_ C)).inv ⊗ₘ 𝟙 (K.cycles 0)) ≫
        cyclesTensor (𝟙_ (HomologicalComplex C c)) K ≫ cyclesMap (λ_ K).hom 0 := by
  have h : (singleObjXSelf c 0 (𝟙_ C)).inv ▷ K.X 0 ≫
      ιTensorObj (𝟙_ (HomologicalComplex C c)) K 0 0 0 (zero_add 0) ≫ (λ_ K).hom.f 0 =
      (λ_ (K.X 0)).hom := by
    have h₀ : (leftUnitor' K).inv 0 ≫ (λ_ K).hom.f 0 = 𝟙 _ :=
      congr_fun (leftUnitor' K).inv_hom_id 0
    rw [leftUnitor'_inv, assoc, assoc] at h₀
    rwa [← cancel_epi (λ_ (K.X 0)).inv, Iso.inv_hom_id]
  rw [← cancel_mono (K.iCycles 0)]
  have hε : (singleObjCyclesSelfIso c 0 (𝟙_ C)).inv ≫
      (𝟙_ (HomologicalComplex C c)).iCycles 0 = (singleObjXSelf c 0 (𝟙_ C)).inv :=
    singleObjCyclesSelfIso_inv_iCycles c 0 (𝟙_ C)
  simp only [assoc, cyclesMap_i, cyclesTensor_i_assoc, tensorHom_comp_tensorHom_assoc, id_comp]
  rw [tensorHom_def', assoc, hε, h, leftUnitor_naturality]

lemma cyclesTensor_right_unitality (K : HomologicalComplex C c) :
    (ρ_ (K.cycles 0)).hom =
      (𝟙 (K.cycles 0) ⊗ₘ (singleObjCyclesSelfIso c 0 (𝟙_ C)).inv) ≫
        cyclesTensor K (𝟙_ (HomologicalComplex C c)) ≫ cyclesMap (ρ_ K).hom 0 := by
  have h : K.X 0 ◁ (singleObjXSelf c 0 (𝟙_ C)).inv ≫
      ιTensorObj K (𝟙_ (HomologicalComplex C c)) 0 0 0 (add_zero 0) ≫ (ρ_ K).hom.f 0 =
      (ρ_ (K.X 0)).hom := by
    have h₀ : (rightUnitor' K).inv 0 ≫ (ρ_ K).hom.f 0 = 𝟙 _ :=
      congr_fun (rightUnitor' K).inv_hom_id 0
    rw [rightUnitor'_inv, assoc, assoc] at h₀
    rwa [← cancel_epi (ρ_ (K.X 0)).inv, Iso.inv_hom_id]
  rw [← cancel_mono (K.iCycles 0)]
  have hε : (singleObjCyclesSelfIso c 0 (𝟙_ C)).inv ≫
      (𝟙_ (HomologicalComplex C c)).iCycles 0 = (singleObjXSelf c 0 (𝟙_ C)).inv :=
    singleObjCyclesSelfIso_inv_iCycles c 0 (𝟙_ C)
  simp only [assoc, cyclesMap_i, cyclesTensor_i_assoc, tensorHom_comp_tensorHom_assoc, id_comp]
  rw [tensorHom_def, assoc, hε, h, rightUnitor_naturality]

/-! ### The lax monoidal structure -/

variable
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

noncomputable instance : (cyclesFunctor C c 0).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom
    (ε := (singleObjCyclesSelfIso c 0 (𝟙_ C)).inv)
    (μ := cyclesTensor)
    (μ_natural := cyclesTensor_natural)
    (associativity := cyclesTensor_associativity)
    (left_unitality := cyclesTensor_left_unitality)
    (right_unitality := cyclesTensor_right_unitality)

end HomologicalComplex
