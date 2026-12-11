/-
Copyright (c) 2026 Blake Farman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Farman
-/
module

public import Mathlib.Algebra.Homology.CyclesMonoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The degree-`0` homology functor is lax monoidal

Let `C` be a monoidal preadditive category with homology, and let `c : ComplexShape I` be a
complex shape on an additive monoid `I`, satisfying the assumptions under which
`HomologicalComplex C c` is a monoidal category
(see `Mathlib/Algebra/Homology/Monoidal.lean`). Assume moreover that the tensor product
of `C` preserves cokernels in each variable. In this file, we show that the functor
`HomologicalComplex.homologyFunctor C c 0 : HomologicalComplex C c ⥤ C` is lax monoidal.

In terms of elements, write $Z^0(K)$ and $H^0(K)$ for the cycles and the homology of
degree `0` of a complex `K`, and $[z]$ for the class in $H^0(K)$ of a cycle `z`. If `z` and
`w` are cycles of degree `0` in `K` and `L`, then $z \otimes w$ is a cycle of degree `0` in
`K ⊗ L` (see `Mathlib/Algebra/Homology/CyclesMonoidal.lean`). Its class only depends on
$[z]$ and $[w]$. Indeed, by the Leibniz rule
$d(x \otimes y) = dx \otimes y \pm x \otimes dy$,
the elements $dx \otimes w = \pm d(x \otimes w)$ and $z \otimes dy = \pm d(z \otimes y)$
are boundaries. As $H^0(K) \otimes H^0(L)$ is the quotient of $Z^0(K) \otimes Z^0(L)$
by the elements $dx \otimes w$ and $z \otimes dy$ (this is where we use that the tensor
product preserves cokernels), we obtain a morphism
$H^0(K) \otimes H^0(L) \to H^0(K \otimes L)$
which sends $[z] \otimes [w]$ to $[z \otimes w]$. The axioms of a lax monoidal functor
follow from those for the cycles, because the projections from cycles to homology are
epimorphisms, and so are their tensor products.

## Main definitions

* `HomologicalComplex.homologyTensor K L`: the morphism
  $H^0(K) \otimes H^0(L) \to H^0(K \otimes L)$ which sends $[z] \otimes [w]$ to $[z \otimes w]$.

## Main results

* The instance `(HomologicalComplex.homologyFunctor C c 0).LaxMonoidal`. Its unit
  `𝟙_ C ⟶ (𝟙_ (HomologicalComplex C c)).homology 0` is the inverse of
  `HomologicalComplex.singleObjHomologySelfIso c 0 (𝟙_ C)`, and its tensorator is
  `HomologicalComplex.homologyTensor`.
* `HomologicalComplex.homologyπ_tensorHom_homologyTensor`: the morphism `homologyTensor K L`
  is compatible with `cyclesTensor K L` and the projections `homologyπ`.
* `HomologicalComplex.homologyTensor_natural`,
  `HomologicalComplex.homologyTensor_associativity`,
  `HomologicalComplex.homologyTensor_left_unitality` and
  `HomologicalComplex.homologyTensor_right_unitality`: the axioms of a lax monoidal functor
  for `HomologicalComplex.homologyTensor`.

## Implementation notes

* The assumption on cokernels is stated as `PreservesColimit (parallelPair f 0)` for all
  morphisms `f` in `C`, for the functors `(curriedTensor C).obj X₁` and
  `(curriedTensor C).flip.obj X₂`, as in `Mathlib/CategoryTheory/Monoidal/Limits/Cokernels.lean`.
  It is not enough to assume this for the morphisms `K.toCycles (c.prev 0) 0`: the
  proof of `epi_homologyπ_tensorHom_tensorHom` uses cokernels of morphisms which are
  already tensor products.
* The morphism `homologyTensor K L` is obtained by factoring
  `cyclesTensor K L ≫ (K ⊗ L).homologyπ 0` through the cokernel `K.homologyπ 0 ▷ L.cycles 0`,
  and then through the cokernel `K.homology 0 ◁ L.homologyπ 0`. We do not use
  `CategoryTheory.Limits.CokernelCofork.isColimitTensor`, which would require a binary
  coproduct in `C`. The definition involves a choice: `homologyTensor K L` should only be
  used through `homologyπ_tensorHom_homologyTensor`.
* Each axiom is proved by cancelling an epimorphism which is a tensor product of
  projections `homologyπ`, and reducing to the corresponding property of
  `HomologicalComplex.cyclesTensor`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Category

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [CategoryWithHomology C]

/-! ### Tensor products of the projections to homology are epimorphisms -/

lemma epi_homologyπ_whiskerRight [(curriedTensor C).Additive]
    [∀ (X₂ : C) {Y Z : C} (f : Y ⟶ Z),
      PreservesColimit (parallelPair f 0) ((curriedTensor C).flip.obj X₂)]
    (K : HomologicalComplex C c) (X : C) :
    Epi (K.homologyπ 0 ▷ X) :=
  epi_of_isColimit_cofork (CokernelCofork.mapIsColimit _ (K.homologyIsCokernel _ 0 rfl)
    ((curriedTensor C).flip.obj X))

lemma epi_whiskerLeft_homologyπ [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
    [∀ (X₁ : C) {Y Z : C} (f : Y ⟶ Z),
      PreservesColimit (parallelPair f 0) ((curriedTensor C).obj X₁)]
    (X : C) (K : HomologicalComplex C c) :
    Epi (X ◁ K.homologyπ 0) :=
  epi_of_isColimit_cofork (CokernelCofork.mapIsColimit _ (K.homologyIsCokernel _ 0 rfl)
    ((curriedTensor C).obj X))

section

variable [(curriedTensor C).Additive] [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
  [∀ (X₁ : C) {Y Z : C} (f : Y ⟶ Z),
    PreservesColimit (parallelPair f 0) ((curriedTensor C).obj X₁)]
  [∀ (X₂ : C) {Y Z : C} (f : Y ⟶ Z),
    PreservesColimit (parallelPair f 0) ((curriedTensor C).flip.obj X₂)]

lemma epi_homologyπ_tensorHom (K L : HomologicalComplex C c) :
    Epi (K.homologyπ 0 ⊗ₘ L.homologyπ 0) := by
  have := epi_homologyπ_whiskerRight K (L.cycles 0)
  have := epi_whiskerLeft_homologyπ (K.homology 0) L
  rw [tensorHom_def]
  infer_instance

lemma epi_homologyπ_tensorHom_tensorHom (K L M : HomologicalComplex C c) :
    Epi ((K.homologyπ 0 ⊗ₘ L.homologyπ 0) ⊗ₘ M.homologyπ 0) := by
  have : Epi ((K.homologyπ 0 ▷ L.cycles 0) ▷ M.cycles 0) :=
    epi_of_isColimit_cofork (CokernelCofork.mapIsColimit _
      (CokernelCofork.mapIsColimit _ (K.homologyIsCokernel _ 0 rfl)
        ((curriedTensor C).flip.obj (L.cycles 0))) ((curriedTensor C).flip.obj (M.cycles 0)))
  have : Epi ((K.homology 0 ◁ L.homologyπ 0) ▷ M.cycles 0) :=
    epi_of_isColimit_cofork (CokernelCofork.mapIsColimit _
      (CokernelCofork.mapIsColimit _ (L.homologyIsCokernel _ 0 rfl)
        ((curriedTensor C).obj (K.homology 0))) ((curriedTensor C).flip.obj (M.cycles 0)))
  have := epi_whiskerLeft_homologyπ (K.homology 0 ⊗ L.homology 0) M
  rw [tensorHom_def, tensorHom_def, comp_whiskerRight, assoc]
  infer_instance

end

/-! ### Boundaries -/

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
lemma iCycles_whiskerRight_d₁ (K L : HomologicalComplex C c) (i₂ j : I) :
    K.iCycles 0 ▷ L.X i₂ ≫ mapBifunctor.d₁ K L (curriedTensor C) c 0 i₂ j = 0 := by
  have h₀ : (K.iCycles 0 ≫ K.d 0 (c.next 0)) ▷ L.X i₂ = 0 := by
    rw [iCycles_d]
    exact congr_app ((curriedTensor C).map_zero _ _) _
  by_cases h : c.Rel 0 (c.next 0)
  · rw [mapBifunctor.d₁_eq' _ _ _ _ h, Linear.comp_units_smul]
    dsimp
    rw [← comp_whiskerRight_assoc, h₀, zero_comp, smul_zero]
  · rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ h, comp_zero]

omit [HasZeroObject C]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
lemma whiskerLeft_iCycles_d₂ (K L : HomologicalComplex C c) (i₁ j : I) :
    K.X i₁ ◁ L.iCycles 0 ≫ mapBifunctor.d₂ K L (curriedTensor C) c i₁ 0 j = 0 := by
  have h₀ : K.X i₁ ◁ (L.iCycles 0 ≫ L.d 0 (c.next 0)) = 0 := by
    rw [iCycles_d]
    exact ((curriedTensor C).obj (K.X i₁)).map_zero _ _
  by_cases h : c.Rel 0 (c.next 0)
  · rw [mapBifunctor.d₂_eq' _ _ _ _ _ h, Linear.comp_units_smul]
    dsimp
    rw [← whiskerLeft_comp_assoc, h₀, zero_comp, smul_zero]
  · rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h, comp_zero]

/-- If `w` is a cycle of degree `0` in `L`, then $dx \otimes w$ is a boundary in `K ⊗ L` for
any `x` in `K`: by the Leibniz rule,
$d(x \otimes w) = dx \otimes w \pm x \otimes dw = dx \otimes w$, up to a sign.
Hence the class of $dx \otimes w$ in $H^0(K \otimes L)$ is zero. -/
lemma homologyTensor_aux₁ (K L : HomologicalComplex C c) :
    K.toCycles (c.prev 0) 0 ▷ L.cycles 0 ≫ cyclesTensor K L ≫ (K ⊗ L).homologyπ 0 = 0 := by
  by_cases h : c.Rel (c.prev 0) 0
  · have hx : K.toCycles (c.prev 0) 0 ▷ L.cycles 0 ≫ (K.iCycles 0 ⊗ₘ L.iCycles 0) ≫
        ιTensorObj K L 0 0 0 (add_zero 0) =
        (ComplexShape.ε₁ c c c ⟨c.prev 0, 0⟩ • (K.X (c.prev 0) ◁ L.iCycles 0 ≫
          ιTensorObj K L (c.prev 0) 0 (c.prev 0) (add_zero _))) ≫
          (tensorObj K L).d (c.prev 0) 0 := by
      rw [Linear.units_smul_comp, assoc, mapBifunctor.d_eq, Preadditive.comp_add,
        Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, whiskerLeft_iCycles_d₂,
        add_zero, mapBifunctor.d₁_eq _ _ _ _ h _ _ (add_zero 0), Linear.comp_units_smul,
        smul_smul, Int.units_mul_self, one_smul]
      dsimp
      rw [tensorHom_def, assoc, ← comp_whiskerRight_assoc, toCycles_i, whisker_exchange_assoc]
    rw [cyclesTensor, comp_liftCycles_assoc]
    exact liftCycles_homologyπ_eq_zero_of_boundary _ _ _ _ _ hx
  · have : K.toCycles (c.prev 0) 0 = 0 := by
      rw [← cancel_mono (K.iCycles 0), toCycles_i, zero_comp, K.shape _ _ h]
    have h₀ : (0 : K.X (c.prev 0) ⟶ K.cycles 0) ▷ L.cycles 0 = 0 :=
      congr_app ((curriedTensor C).map_zero _ _) _
    rw [this, h₀, zero_comp]

/-- If `z` is a cycle of degree `0` in `K`, then $z \otimes dy$ is a boundary in `K ⊗ L` for
any `y` in `L`: by the Leibniz rule,
$d(z \otimes y) = dz \otimes y \pm z \otimes dy = \pm z \otimes dy$.
Hence the class of $z \otimes dy$ in $H^0(K \otimes L)$ is zero. -/
lemma homologyTensor_aux₂ (K L : HomologicalComplex C c) :
    K.cycles 0 ◁ L.toCycles (c.prev 0) 0 ≫ cyclesTensor K L ≫ (K ⊗ L).homologyπ 0 = 0 := by
  by_cases h : c.Rel (c.prev 0) 0
  · have hx : K.cycles 0 ◁ L.toCycles (c.prev 0) 0 ≫ (K.iCycles 0 ⊗ₘ L.iCycles 0) ≫
        ιTensorObj K L 0 0 0 (add_zero 0) =
        (ComplexShape.ε₂ c c c ⟨0, c.prev 0⟩ • (K.iCycles 0 ▷ L.X (c.prev 0) ≫
          ιTensorObj K L 0 (c.prev 0) (c.prev 0) (zero_add _))) ≫
          (tensorObj K L).d (c.prev 0) 0 := by
      rw [Linear.units_smul_comp, assoc, mapBifunctor.d_eq, Preadditive.comp_add,
        Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, iCycles_whiskerRight_d₁,
        zero_add, mapBifunctor.d₂_eq _ _ _ _ _ h _ (add_zero 0), Linear.comp_units_smul,
        smul_smul, Int.units_mul_self, one_smul]
      dsimp
      rw [tensorHom_def', assoc, ← whiskerLeft_comp_assoc, toCycles_i,
        ← whisker_exchange_assoc]
    rw [cyclesTensor, comp_liftCycles_assoc]
    exact liftCycles_homologyπ_eq_zero_of_boundary _ _ _ _ _ hx
  · have : L.toCycles (c.prev 0) 0 = 0 := by
      rw [← cancel_mono (L.iCycles 0), toCycles_i, zero_comp, L.shape _ _ h]
    have h₀ : K.cycles 0 ◁ (0 : L.X (c.prev 0) ⟶ L.cycles 0) = 0 :=
      ((curriedTensor C).obj (K.cycles 0)).map_zero _ _
    rw [this, h₀, zero_comp]

/-! ### The tensorator -/

variable
  [∀ (X₁ : C) {Y Z : C} (f : Y ⟶ Z),
    PreservesColimit (parallelPair f 0) ((curriedTensor C).obj X₁)]
  [∀ (X₂ : C) {Y Z : C} (f : Y ⟶ Z),
    PreservesColimit (parallelPair f 0) ((curriedTensor C).flip.obj X₂)]

/-- For cycles `z` and `w` of degree `0` in `K` and `L`, the class of $z \otimes w$ in
$H^0(K \otimes L)$ only depends on the classes $[z]$ and $[w]$: there is a morphism
$H^0(K) \otimes H^0(L) \to H^0(K \otimes L)$ which sends $[z] \otimes [w]$ to $[z \otimes w]$. -/
lemma exists_homologyTensor (K L : HomologicalComplex C c) :
    ∃ (l : K.homology 0 ⊗ L.homology 0 ⟶ (K ⊗ L).homology 0),
      (K.homologyπ 0 ⊗ₘ L.homologyπ 0) ≫ l = cyclesTensor K L ≫ (K ⊗ L).homologyπ 0 := by
  obtain ⟨l, hl⟩ := Cofork.IsColimit.desc'
    (CokernelCofork.mapIsColimit _ (K.homologyIsCokernel _ 0 rfl)
      ((curriedTensor C).flip.obj (L.cycles 0)))
    (cyclesTensor K L ≫ (K ⊗ L).homologyπ 0) (by
      rw [zero_comp]
      exact homologyTensor_aux₁ K L)
  obtain ⟨l', hl'⟩ := Cofork.IsColimit.desc'
    (CokernelCofork.mapIsColimit _ (L.homologyIsCokernel _ 0 rfl)
      ((curriedTensor C).obj (K.homology 0))) l (by
      apply Cofork.IsColimit.hom_ext (CokernelCofork.mapIsColimit _
        (K.homologyIsCokernel _ 0 rfl) ((curriedTensor C).flip.obj (L.X (c.prev 0))))
      dsimp at hl ⊢
      rw [zero_comp, comp_zero, ← whisker_exchange_assoc, hl, homologyTensor_aux₂])
  dsimp at hl hl'
  exact ⟨l', by rw [tensorHom_def, assoc, hl', hl]⟩

/-- The morphism $H^0(K) \otimes H^0(L) \to H^0(K \otimes L)$ which sends
$[z] \otimes [w]$, for cycles `z` and `w` of degree `0` in `K` and `L`, to the class
$[z \otimes w]$ of the cycle $z \otimes w$ of `K ⊗ L`
(see `homologyπ_tensorHom_homologyTensor`). This is the tensorator of the degree-`0`
homology functor. -/
noncomputable def homologyTensor (K L : HomologicalComplex C c) :
    K.homology 0 ⊗ L.homology 0 ⟶ (K ⊗ L).homology 0 :=
  (exists_homologyTensor K L).choose

@[reassoc (attr := simp)]
lemma homologyπ_tensorHom_homologyTensor (K L : HomologicalComplex C c) :
    (K.homologyπ 0 ⊗ₘ L.homologyπ 0) ≫ homologyTensor K L =
      cyclesTensor K L ≫ (K ⊗ L).homologyπ 0 :=
  (exists_homologyTensor K L).choose_spec

/-! ### The axioms of a lax monoidal functor -/

@[reassoc]
lemma homologyTensor_natural {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) :
    (homologyMap f 0 ⊗ₘ homologyMap g 0) ≫ homologyTensor L₁ L₂ =
      homologyTensor K₁ K₂ ≫ homologyMap (f ⊗ₘ g) 0 := by
  have := epi_homologyπ_tensorHom K₁ K₂
  rw [← cancel_epi (K₁.homologyπ 0 ⊗ₘ K₂.homologyπ 0), tensorHom_comp_tensorHom_assoc,
    homologyπ_naturality, homologyπ_naturality, ← tensorHom_comp_tensorHom_assoc,
    homologyπ_tensorHom_homologyTensor, homologyπ_tensorHom_homologyTensor_assoc,
    homologyπ_naturality, cyclesTensor_natural_assoc]

lemma homologyTensor_associativity (K L M : HomologicalComplex C c) :
    (homologyTensor K L ⊗ₘ 𝟙 (M.homology 0)) ≫ homologyTensor (K ⊗ L) M ≫
        homologyMap (α_ K L M).hom 0 =
      (α_ (K.homology 0) (L.homology 0) (M.homology 0)).hom ≫
        (𝟙 (K.homology 0) ⊗ₘ homologyTensor L M) ≫ homologyTensor K (L ⊗ M) := by
  have := epi_homologyπ_tensorHom_tensorHom K L M
  have h₁ : (cyclesTensor K L ≫ (K ⊗ L).homologyπ 0 ⊗ₘ M.homologyπ 0) =
      (cyclesTensor K L ⊗ₘ 𝟙 (M.cycles 0)) ≫ ((K ⊗ L).homologyπ 0 ⊗ₘ M.homologyπ 0) := by
    rw [tensorHom_comp_tensorHom, id_comp]
  have h₂ : (K.homologyπ 0 ⊗ₘ cyclesTensor L M ≫ (L ⊗ M).homologyπ 0) =
      (𝟙 (K.cycles 0) ⊗ₘ cyclesTensor L M) ≫ (K.homologyπ 0 ⊗ₘ (L ⊗ M).homologyπ 0) := by
    rw [tensorHom_comp_tensorHom, id_comp]
  rw [← cancel_epi ((K.homologyπ 0 ⊗ₘ L.homologyπ 0) ⊗ₘ M.homologyπ 0),
    tensorHom_comp_tensorHom_assoc, homologyπ_tensorHom_homologyTensor, comp_id, h₁, assoc,
    homologyπ_tensorHom_homologyTensor_assoc, homologyπ_naturality,
    reassoc_of% cyclesTensor_associativity K L M, associator_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, homologyπ_tensorHom_homologyTensor, comp_id, h₂, assoc,
    homologyπ_tensorHom_homologyTensor]

lemma homologyTensor_left_unitality (K : HomologicalComplex C c) :
    (λ_ (K.homology 0)).hom =
      ((singleObjHomologySelfIso c 0 (𝟙_ C)).inv ⊗ₘ 𝟙 (K.homology 0)) ≫
        homologyTensor (𝟙_ (HomologicalComplex C c)) K ≫ homologyMap (λ_ K).hom 0 := by
  have := epi_whiskerLeft_homologyπ (𝟙_ C) K
  have hε : (singleObjCyclesSelfIso c 0 (𝟙_ C)).inv ≫
      (𝟙_ (HomologicalComplex C c)).homologyπ 0 = (singleObjHomologySelfIso c 0 (𝟙_ C)).inv :=
    singleObjCyclesSelfIso_inv_homologyπ c 0 (𝟙_ C)
  have h₁ : ((singleObjHomologySelfIso c 0 (𝟙_ C)).inv ⊗ₘ K.homologyπ 0) =
      ((singleObjCyclesSelfIso c 0 (𝟙_ C)).inv ⊗ₘ 𝟙 (K.cycles 0)) ≫
        ((𝟙_ (HomologicalComplex C c)).homologyπ 0 ⊗ₘ K.homologyπ 0) := by
    rw [tensorHom_comp_tensorHom, id_comp, hε]
  rw [← cancel_epi (𝟙_ C ◁ K.homologyπ 0), leftUnitor_naturality, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, id_comp, comp_id, h₁, assoc,
    homologyπ_tensorHom_homologyTensor_assoc, homologyπ_naturality,
    cyclesTensor_left_unitality K, assoc, assoc]

lemma homologyTensor_right_unitality (K : HomologicalComplex C c) :
    (ρ_ (K.homology 0)).hom =
      (𝟙 (K.homology 0) ⊗ₘ (singleObjHomologySelfIso c 0 (𝟙_ C)).inv) ≫
        homologyTensor K (𝟙_ (HomologicalComplex C c)) ≫ homologyMap (ρ_ K).hom 0 := by
  have := epi_homologyπ_whiskerRight K (𝟙_ C)
  have hε : (singleObjCyclesSelfIso c 0 (𝟙_ C)).inv ≫
      (𝟙_ (HomologicalComplex C c)).homologyπ 0 = (singleObjHomologySelfIso c 0 (𝟙_ C)).inv :=
    singleObjCyclesSelfIso_inv_homologyπ c 0 (𝟙_ C)
  have h₁ : (K.homologyπ 0 ⊗ₘ (singleObjHomologySelfIso c 0 (𝟙_ C)).inv) =
      (𝟙 (K.cycles 0) ⊗ₘ (singleObjCyclesSelfIso c 0 (𝟙_ C)).inv) ≫
        (K.homologyπ 0 ⊗ₘ (𝟙_ (HomologicalComplex C c)).homologyπ 0) := by
    rw [tensorHom_comp_tensorHom, id_comp, hε]
  rw [← cancel_epi (K.homologyπ 0 ▷ 𝟙_ C), rightUnitor_naturality, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, id_comp, comp_id, h₁, assoc,
    homologyπ_tensorHom_homologyTensor_assoc, homologyπ_naturality,
    cyclesTensor_right_unitality K, assoc, assoc]

/-! ### The lax monoidal structure -/

variable
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

noncomputable instance : (homologyFunctor C c 0).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom
    (ε := (singleObjHomologySelfIso c 0 (𝟙_ C)).inv)
    (μ := homologyTensor)
    (μ_natural := homologyTensor_natural)
    (associativity := homologyTensor_associativity)
    (left_unitality := homologyTensor_left_unitality)
    (right_unitality := homologyTensor_right_unitality)

end HomologicalComplex
