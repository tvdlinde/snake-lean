/-
Copyright (c) 2026 Elena Caviglia, Luca Mesiti, Tim Van der Linden.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SnakeLean.Comparison

/-!
# Dinversion, homological self-duality, and the Pure Snake Lemma

This module formalises Definitions 4.7 `Def:Dinversion` and 4.17 `Def:HSD`, the equivalence
(i) ⟺ (iii) of Proposition 4.18 `Criteria HSD`, and Lemma 4.27, the `Pure Snake Lemma`.

## Orientation

The paper writes the dinversion of an antinormal pair `(m, e)` as `w = 2-cok(m) ∘ 2-ker(e)`, in
applicative order. In the diagrammatic order Lean uses this is `2-ker(e) ≫ 2-cok(m)`, and for a
pure configuration with rows `A →a Y →b C` and `X →c Y →d Z` the dinversion of `(a, d)` is
`c ≫ b : X ⟶ C`, which is the paper's `b ∘ c`.

## Dinversion as a defined notion

Definition 4.7 `Def:Dinversion` is formalised in three pieces. `IsAntinormalPair O m e` is an
antinormal pair. `IsDinverse O m e k q` says that `(k, q)` is a dinverse of `(m, e)`: `k` is a
2-kernel of `e` and `q` a 2-cokernel of `m`; the dinversion is then `k ≫ q`. And
`dinversion O m e` is the dinversion at the chosen 2-kernel and 2-cokernel of a 2-z-exact
2-category, the paper's `w`.

The predicate is what the arguments use, because the 2-kernels in hand are rarely the chosen
ones: `IsDinverse.exists_isEquiv1` says that any two dinversions of a pair differ by an
equivalence on either side, so that normality and nullity of the dinversion do not depend on the
choice (`IsDinverse.isNormal_iff`, `IsDinverse.isEssNull_iff`), and `IsDinverse.symm` is the
involutivity of the definition. Homological self-duality and condition (DPN) are stated at
`dinversion`, as the paper states them, and applied at any dinverse through `IsHSD.isNormal` and
`DPN.isNormal_comp_iff`.

## Pure configurations

`PureConfiguration O a b c d` is Definition 7.2 `Def:PureConfiguration`, a morphism of short
2-exact sequences with identity middle component. It is defined here rather than in
`SnakeLean.Naturality` because the Pure Snake Lemma and Proposition 4.18 `Criteria HSD` are
statements about it: its inner 1-cells are a dinverse of its outer ones
(`PureConfiguration.isDinverse`), and its dinversion `c ≫ b` has the left-hand vertical for
2-kernel and the right-hand one for 2-cokernel.

## The two halves of (i) ⟺ (iii)

The proof of Proposition 4.18 `Criteria HSD` derives (i) ⟺ (iii) from the identification
`2-Ker(w) ≃ f` and `2-Cok(w) ≃ h` and from its converse, that every antinormal decomposition of
the zero map arises from a pure configuration. Both halves are carried out here as in the paper.
`PureConfiguration.isTwoKernel_dinversion` and `PureConfiguration.isTwoCokernel_dinversion` are
the identification; `IsZeroAntinormal.nonempty_pureConfiguration` is the converse construction,
which takes the top row `K →m X →2-cok(m) 2-Cok(m)`, the bottom row `2-Ker(e) →2-ker(e) X →e R`
and the identity of `X` in the middle.

The two directions are not equally cheap, which is Remark 4.19 `Rem HSD Cost`: the proof of
`(i) ⟹ (iii)` forms no 2-kernel or 2-cokernel, the comparison and the two 2-kernels it compares
being part of the statement of (iii), whereas `(iii) ⟹ (i)` needs the 2-cokernel of `t` and the
2-kernel of `r` before (iii) can be applied. Both are stated in a 2-z-exact 2-category, as the
paper states the proposition and as Definition 4.17 `Def:HSD` requires.

## Exactness is the degenerate case

Conditions (i) and (ii) of Proposition 4.4 `Exactness Self-Dual` are exchanged by duality, so
neither displays the symmetry of exactness; condition (iii) is symmetric only after one notices that
`IsSES` is. Proposition 4.8 `P:NullDinversion` is the condition that is fixed by duality on the
nose: `IsZeroAntinormal.isSES_iff_isEssNull_dinversion` says that an antinormal pair `(m, e)` is
short 2-exact exactly when its dinversion `2-ker(e) ≫ 2-cok(m)` is **null**. Both directions are
the same three-line chase read in the two possible orders, and neither uses homological
self-duality; Corollary 4.9 `Cor Exact Null Dinversion` is the same for a pair of normal 1-cells.

That places exactness inside Section 4, as the paragraph after Definition 4.17 `Def:HSD` says.
Homological self-duality asks the dinversion of every antinormal pair to be **normal**; exactness
at one spot asks its dinversion to be **null**; and a null 1-cell is normal (Proposition 4.13
`P:NullNormal`, `isNormal_of_isEssNull` in `SnakeLean.Homology`). So exactness is the degenerate
case of the condition, and homological self-duality is a genuine strengthening of it — not a
hypothesis the symmetry of exactness stands in need of.

## What the hypotheses are actually for

Remark 4.28 `Rem Pure Snake Cost` says that four of the results below are pure factorisation
arguments through the universal properties of the two rows: the two identifications
`2-Ker(w) ≃ f` and `2-Cok(w) ≃ h`, and with them the assertions of the Pure Snake Lemma that `f`
is a normal 2-monomorphism and `h` a normal 2-epimorphism. They need no hypothesis on the
2-category beyond the strong bizero object that the definition of a 2-kernel asks for.
Homological self-duality enters the Pure Snake Lemma through one fact, that the dinversion
`c ≫ b` is normal (`PureConfiguration.isNormal_dinversion`), which exactness at `X` and at `C`
both consume: Definition 4.5 `Def:ExactSequence` asks both 1-cells of an exact pair to be normal.

## Main results

* `IsAntinormalPair`, `IsDinverse`, `dinversion`, `IsZeroAntinormal` — Definition 4.7
  `Def:Dinversion`.
* `IsDinverse.symm`, `IsDinverse.exists_isEquiv1` — dinversion is involutive, and well defined up
  to equivalence.
* `IsHSD` — Definition 4.17 `Def:HSD`, homological self-duality; `IsHSD.isNormal` applies it at
  any dinverse.
* `PureConfiguration` — Definition 7.2 `Def:PureConfiguration`.
* `IsPureSnake` — condition (iii) of Proposition 4.18 `Criteria HSD`.
* `isPureSnake_of_isHSD` and `isHSD_of_isPureSnake` — their equivalence.
* `PureConfiguration.isNormalMono`, `PureConfiguration.isNormalEpi`,
  `PureConfiguration.isExactAt_left`, `PureConfiguration.isExactAt_right` — the Pure Snake Lemma.
* `IsZeroAntinormal.isSES_iff_isEssNull_dinversion` — Proposition 4.8 `P:NullDinversion`: an
  antinormal pair is short 2-exact exactly when its dinversion is null.
* `isExactAt_iff_isEssNull_dinversion` — Corollary 4.9 `Cor Exact Null Dinversion`, the
  manifestly self-dual fourth condition for Proposition 4.4 `Exactness Self-Dual`.

## Not formalised

Condition (ii) of Proposition 4.18 `Criteria HSD`, which needs normal chain complexes; it is in
`SnakeLean.Homology`. Exactness of the Pure Snake sequence at its two outer positions is not
stated separately: it says exactly that `f` is a 2-monomorphism and `h` a 2-epimorphism, which
`PureConfiguration.isTwoKernel_dinversion` and its dual already record.
-/

universe w v u

namespace SnakeLean

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- **Definition 4.7 `Def:Dinversion`, antinormal pairs.** An **antinormal pair** `(m, e)` is a
normal 2-monomorphism followed by a normal 2-epimorphism; its antinormal composite is `m ≫ e`. -/
structure IsAntinormalPair (O : B) [HasBizero O] [IsStrongBizero O] {K X R : B} (m : K ⟶ X)
    (e : X ⟶ R) : Prop where
  /-- The first component is a normal 2-monomorphism. -/
  isNormalMono : IsNormalMono O m
  /-- The second component is a normal 2-epimorphism. -/
  isNormalEpi : IsNormalEpi O e

/-- **Definition 4.7 `Def:Dinversion`, the dinverse.** The pair `(k, q)` is a **dinverse** of
`(m, e)` when `k` is a 2-kernel of `e` and `q` a 2-cokernel of `m`. The **dinversion** of `(m, e)`
is then the composite `k ≫ q`, the vertical part of the cross of the definition.

The predicate holds for every choice of 2-kernel and 2-cokernel, so that the dinversion can be
taken at whichever ones are in hand; any two are related by equivalences
(`IsDinverse.exists_isEquiv1`), and `dinversion` is the one at the chosen 2-kernel and
2-cokernel. -/
structure IsDinverse (O : B) [HasBizero O] [IsStrongBizero O] {K X R N C : B} (m : K ⟶ X)
    (e : X ⟶ R) (k : N ⟶ X) (q : X ⟶ C) : Prop where
  /-- The first component of the dinverse is a 2-kernel of `e`. -/
  isTwoKernel : IsTwoKernel O e k
  /-- The second component of the dinverse is a 2-cokernel of `m`. -/
  isTwoCokernel : IsTwoCokernel O m q

/-- **Definition 4.7 `Def:Dinversion`, last clause.** An **antinormal decomposition of the zero
map**: an antinormal pair with null composite. -/
structure IsZeroAntinormal (O : B) [HasBizero O] [IsStrongBizero O] {K X R : B} (m : K ⟶ X)
    (e : X ⟶ R) : Prop extends IsAntinormalPair O m e where
  /-- The antinormal composite is null. -/
  isEssNull_comp : IsEssNull O (m ≫ e)

section Dinverse

variable [Bicategory.Strict B] {O : B} [HasBizero O] [IsStrongBizero O] {K N X R C N' C' : B}
  {m : K ⟶ X} {e : X ⟶ R} {k : N ⟶ X} {q : X ⟶ C} {k' : N' ⟶ X} {q' : X ⟶ C'}

omit [Strict B] in
/-- A dinverse is an antinormal pair. -/
theorem IsDinverse.isAntinormalPair (h : IsDinverse O m e k q) : IsAntinormalPair O k q :=
  ⟨⟨R, e, h.isTwoKernel⟩, ⟨K, m, h.isTwoCokernel⟩⟩

/-- **Dinversion is involutive**, first half: the normal 2-monomorphism of an antinormal pair is
a 2-kernel of the 2-cokernel that the dinverse pair uses. -/
theorem IsAntinormalPair.isTwoKernel_of_isTwoCokernel (hme : IsAntinormalPair O m e)
    (hq : IsTwoCokernel O m q) : IsTwoKernel O q m := by
  obtain ⟨Y, ℓ, hℓ⟩ := hme.isNormalMono
  exact hℓ.of_isTwoCokernel hq

/-- **Dinversion is involutive**, second half. -/
theorem IsAntinormalPair.isTwoCokernel_of_isTwoKernel (hme : IsAntinormalPair O m e)
    (hk : IsTwoKernel O e k) : IsTwoCokernel O k e := by
  obtain ⟨W, g, hg⟩ := hme.isNormalEpi
  exact hg.of_isTwoKernel hk

/-- **Dinversion is involutive**: the dinverse of a dinverse of `(m, e)` is `(m, e)` again. -/
theorem IsDinverse.symm (hme : IsAntinormalPair O m e) (h : IsDinverse O m e k q) :
    IsDinverse O k q m e :=
  ⟨hme.isTwoKernel_of_isTwoCokernel h.isTwoCokernel,
    hme.isTwoCokernel_of_isTwoKernel h.isTwoKernel⟩

/-- **The dinversion is well defined up to equivalence**: any two dinversions of the same pair
differ by an equivalence on either side. -/
theorem IsDinverse.exists_isEquiv1 (h : IsDinverse O m e k q) (h' : IsDinverse O m e k' q') :
    ∃ (u : N' ⟶ N) (v : C ⟶ C'), IsEquiv1 u ∧ IsEquiv1 v ∧
      Nonempty (u ≫ (k ≫ q) ≫ v ≅ k' ≫ q') := by
  obtain ⟨u, hu, ⟨θ⟩⟩ := h.isTwoKernel.exists_isEquiv1 h'.isTwoKernel
  obtain ⟨v, hv, ⟨δ⟩⟩ := h.isTwoCokernel.exists_isEquiv1 h'.isTwoCokernel
  refine ⟨u, v, hu, hv, ⟨?_⟩⟩
  calc u ≫ (k ≫ q) ≫ v ≅ (u ≫ k) ≫ q ≫ v := eqToIso (by simp)
    _ ≅ k' ≫ q ≫ v := Bicategory.whiskerRightIso θ (q ≫ v)
    _ ≅ k' ≫ q' := Bicategory.whiskerLeftIso k' δ

/-- Normality of the dinversion does not depend on the dinverse chosen. -/
theorem IsDinverse.isNormal_iff (h : IsDinverse O m e k q) (h' : IsDinverse O m e k' q') :
    IsNormal O (k ≫ q) ↔ IsNormal O (k' ≫ q') := by
  obtain ⟨u, v, hu, hv, ⟨θ⟩⟩ := h.exists_isEquiv1 h'
  exact ⟨fun hw => IsNormal.of_iso θ (hw.transport hu hv),
    fun hw => (isNormal_transport_iff hu hv).mp (IsNormal.of_iso θ.symm hw)⟩

/-- Nullity of the dinversion does not depend on the dinverse chosen. -/
theorem IsDinverse.isEssNull_iff (h : IsDinverse O m e k q) (h' : IsDinverse O m e k' q') :
    IsEssNull O (k ≫ q) ↔ IsEssNull O (k' ≫ q') := by
  have key : ∀ {N₁ C₁ N₂ C₂ : B} {k₁ : N₁ ⟶ X} {q₁ : X ⟶ C₁} {k₂ : N₂ ⟶ X} {q₂ : X ⟶ C₂},
      IsDinverse O m e k₁ q₁ → IsDinverse O m e k₂ q₂ → IsEssNull O (k₁ ≫ q₁) →
      IsEssNull O (k₂ ≫ q₂) := by
    intro _ _ _ _ _ _ _ _ h₁ h₂ hw
    obtain ⟨u, v, -, -, ⟨θ⟩⟩ := h₁.exists_isEquiv1 h₂
    exact ((hw.comp v).comp_left u).of_iso θ
  exact ⟨key h h', key h' h⟩

end Dinverse

section Chosen

variable [Bicategory.Strict B] {O : B} [HasBizero O] [TwoZExact O] {K N X R C : B}
  {m : K ⟶ X} {e : X ⟶ R} {k : N ⟶ X} {q : X ⟶ C}

/-- **Definition 4.7 `Def:Dinversion`, the dinversion** of a pair `(m, e)`, in the paper's
notation: `w = 2-cok(m) ∘ 2-ker(e) : 2-Ker(e) → 2-Cok(m)`, at the chosen 2-kernel and
2-cokernel. -/
noncomputable def dinversion (O : B) [HasBizero O] [TwoZExact O] {K X R : B} (m : K ⟶ X)
    (e : X ⟶ R) : twoKernelObj O e ⟶ twoCokernelObj O m :=
  twoKernel O e ≫ twoCokernel O m

omit [Strict B] in
/-- The chosen 2-kernel and 2-cokernel form a dinverse, whose composite is `dinversion`. -/
theorem isDinverse_chosen (O : B) [HasBizero O] [TwoZExact O] {K X R : B} (m : K ⟶ X)
    (e : X ⟶ R) : IsDinverse O m e (twoKernel O e) (twoCokernel O m) :=
  ⟨isTwoKernel_twoKernel O e, isTwoCokernel_twoCokernel O m⟩

/-- A dinversion taken at any 2-kernel and 2-cokernel is normal exactly when the chosen one is. -/
theorem IsDinverse.isNormal_iff_dinversion (h : IsDinverse O m e k q) :
    IsNormal O (k ≫ q) ↔ IsNormal O (dinversion O m e) :=
  h.isNormal_iff (isDinverse_chosen O m e)

/-- A dinversion taken at any 2-kernel and 2-cokernel is null exactly when the chosen one is. -/
theorem IsDinverse.isEssNull_iff_dinversion (h : IsDinverse O m e k q) :
    IsEssNull O (k ≫ q) ↔ IsEssNull O (dinversion O m e) :=
  h.isEssNull_iff (isDinverse_chosen O m e)

end Chosen

/-- **Definition 4.17 `Def:HSD`.** A 2-z-exact 2-category is **homologically self-dual** when the
dinversion of every antinormal decomposition of the zero map is normal.

The definition is stated at the chosen dinversion; `IsHSD.isNormal` applies it at whichever
2-kernel and 2-cokernel are in hand. -/
def IsHSD (O : B) [HasBizero O] [TwoZExact O] : Prop :=
  ∀ {K X R : B} {m : K ⟶ X} {e : X ⟶ R}, IsZeroAntinormal O m e → IsNormal O (dinversion O m e)

section HSD

variable [Bicategory.Strict B] {O : B} [HasBizero O] [TwoZExact O] {K N X R C : B}
  {m : K ⟶ X} {e : X ⟶ R} {k : N ⟶ X} {q : X ⟶ C}

/-- **Homological self-duality, applied at any dinverse**: the dinversion `k ≫ q` of an antinormal
decomposition of the zero map is normal, for every 2-kernel `k` of `e` and 2-cokernel `q` of
`m`. -/
theorem IsHSD.isNormal (hHSD : IsHSD O) (hme : IsZeroAntinormal O m e)
    (h : IsDinverse O m e k q) : IsNormal O (k ≫ q) :=
  h.isNormal_iff_dinversion.mpr (hHSD hme)

/-- Homological self-duality, quantified over all dinverses rather than stated at the chosen
one. -/
theorem isHSD_iff_forall : IsHSD O ↔ ∀ {K X R N C : B} {m : K ⟶ X} {e : X ⟶ R},
    IsZeroAntinormal O m e → ∀ {k : N ⟶ X} {q : X ⟶ C}, IsDinverse O m e k q →
      IsNormal O (k ≫ q) :=
  ⟨fun hHSD _ _ _ _ _ _ _ hme _ _ h => hHSD.isNormal hme h,
    fun H _ _ _ _ _ hme => H hme (isDinverse_chosen O _ _)⟩

end HSD

/-- **Definition 7.2 `Def:PureConfiguration`.** A **pure configuration** is a morphism of short
2-exact sequences whose middle component is an identity: two short 2-exact sequences
`A →a Y →b C` and `X →c Y →d Z` through a common object `Y`, with 1-cells `f : A ⟶ X` and
`h : C ⟶ Z` and invertible 2-cells `θf : a ≅ f ≫ c` and `θh : b ≫ h ≅ d`.

Its dinversion is `c ≫ b : X ⟶ C`, the paper's `b ∘ c`: the pair `(c, b)` is a dinverse of the
antinormal decomposition `(a, d)` of the zero map, by `PureConfiguration.isDinverse`. -/
structure PureConfiguration (O : B) [HasBizero O] [IsStrongBizero O] {A Y C X Z : B}
    (a : A ⟶ Y) (b : Y ⟶ C) (c : X ⟶ Y) (d : Y ⟶ Z) where
  /-- The left-hand vertical. -/
  f : A ⟶ X
  /-- The right-hand vertical. -/
  h : C ⟶ Z
  /-- The invertible 2-cell filling the left-hand triangle. -/
  θf : a ≅ f ≫ c
  /-- The invertible 2-cell filling the right-hand triangle. -/
  θh : b ≫ h ≅ d
  /-- The upper row is short 2-exact. -/
  isSES_top : IsSES O a b
  /-- The lower row is short 2-exact. -/
  isSES_bot : IsSES O c d

/-- **Condition (iii) of Proposition 4.18 `Criteria HSD`.** In every pure configuration the
comparison `2-Cok(f) → 2-Ker(h)` is an equivalence. -/
def IsPureSnake (O : B) [HasBizero O] [IsStrongBizero O] : Prop :=
  ∀ {A Y C X Z I J : B} {a : A ⟶ Y} {b : Y ⟶ C} {c : X ⟶ Y} {d : Y ⟶ Z}
    (P : PureConfiguration O a b c d) {e : X ⟶ I} {m : J ⟶ C} {j : I ⟶ J},
    IsTwoCokernel O P.f e → IsTwoKernel O P.h m → Nonempty (e ≫ j ≫ m ≅ c ≫ b) → IsEquiv1 j

section Pure

open Opposite Bicategory.Opposite

variable [Bicategory.Strict B] {O : B} [HasBizero O] [IsStrongBizero O] {A C X Y Z K N R : B}
  {a : A ⟶ Y} {b : Y ⟶ C} {c : X ⟶ Y} {d : Y ⟶ Z}

/-- **The dual pure configuration**: the two rows are exchanged and dualised, and so are the two
verticals. Its dinversion is the dual of the dinversion. -/
def PureConfiguration.op (P : PureConfiguration O a b c d) :
    PureConfiguration (op O) d.op c.op b.op a.op where
  f := P.h.op
  h := P.f.op
  θf := P.θh.op2.symm
  θh := P.θf.op2.symm
  isSES_top := isSES_op P.isSES_bot
  isSES_bot := isSES_op P.isSES_top

/-- A pure configuration is a morphism of short 2-exact sequences whose middle component is an
identity. -/
def PureConfiguration.toMorphismSES (P : PureConfiguration O a b c d) :
    MorphismSES O a b c d where
  f := P.f
  g := 𝟙 Y
  h := P.h
  φK := eqToIso (Category.comp_id a) ≪≫ P.θf
  φQ := P.θh ≪≫ (eqToIso (Category.id_comp d)).symm
  isSES_top := P.isSES_top
  isSES_bot := P.isSES_bot

omit [Strict B] in
/-- The two inner 1-cells of a pure configuration form a dinverse of the two outer ones, so that
its dinversion is `c ≫ b`. -/
theorem PureConfiguration.isDinverse (P : PureConfiguration O a b c d) : IsDinverse O a d c b :=
  ⟨P.isSES_bot.isTwoKernel, P.isSES_top.isTwoCokernel⟩

/-- The outer 1-cells of a pure configuration form an antinormal decomposition of the zero map. -/
theorem PureConfiguration.isZeroAntinormal (P : PureConfiguration O a b c d) :
    IsZeroAntinormal O a d where
  isNormalMono := ⟨C, b, P.isSES_top.isTwoKernel⟩
  isNormalEpi := ⟨X, c, P.isSES_bot.isTwoCokernel⟩
  isEssNull_comp :=
    (P.isSES_bot.isTwoKernel.isEssNull_comp.comp_left P.f).of_iso
      ((eqToIso (Category.assoc P.f c d)).symm ≪≫ (Bicategory.whiskerRightIso P.θf d).symm)

/-- **Every antinormal decomposition of the zero map arises from a pure configuration**, the
converse construction in the proof of Proposition 4.18 `Criteria HSD`: take the top row
`K →m X →q 2-Cok(m)`, the bottom row `2-Ker(e) →k X →e R`, and the identity of `X` in the
middle. -/
theorem IsZeroAntinormal.nonempty_pureConfiguration {m : K ⟶ X} {e : X ⟶ R} {k : N ⟶ X}
    {q : X ⟶ C} (hme : IsZeroAntinormal O m e) (h : IsDinverse O m e k q) :
    Nonempty (PureConfiguration O m q k e) := by
  obtain ⟨t, ⟨γ⟩⟩ := h.isTwoKernel.fac m hme.isEssNull_comp
  obtain ⟨r, ⟨δ⟩⟩ := h.isTwoCokernel.fac e hme.isEssNull_comp
  exact ⟨⟨t, r, γ.symm, δ,
    ⟨hme.toIsAntinormalPair.isTwoKernel_of_isTwoCokernel h.isTwoCokernel, h.isTwoCokernel⟩,
    ⟨h.isTwoKernel, hme.toIsAntinormalPair.isTwoCokernel_of_isTwoKernel h.isTwoKernel⟩⟩⟩

/-- **The identification `2-Ker(w) ≃ f` in the proof of Proposition 4.18 `Criteria HSD`.** In a
pure configuration the left-hand vertical is a 2-kernel of the dinversion `w = c ≫ b`.

Only the left-hand triangle is used, and of the two rows only that `a` is a 2-kernel of `b` and
that `c` is a 2-monomorphism. -/
theorem PureConfiguration.isTwoKernel_dinversion (P : PureConfiguration O a b c d) :
    IsTwoKernel O (c ≫ b) P.f := by
  have hab := P.isSES_top
  have hcd := P.isSES_bot
  haveI := hab.isTwoKernel.isTwoMono
  haveI := hcd.isTwoKernel.isTwoMono
  haveI : IsTwoMono P.f := isTwoMono_of_comp P.θf
  refine ⟨?_, ?_, inferInstance⟩
  · exact hab.isTwoKernel.isEssNull_comp.of_iso
      (Bicategory.whiskerRightIso P.θf b ≪≫ eqToIso (Category.assoc P.f c b))
  · intro T t ht
    obtain ⟨s, ⟨γ⟩⟩ := hab.isTwoKernel.fac (t ≫ c) (ht.of_iso (eqToIso (by simp)))
    exact ⟨s, ⟨IsTwoMono.preimageIso c (eqToIso (Category.assoc s P.f c) ≪≫
      Bicategory.whiskerLeftIso s P.θf.symm ≪≫ γ)⟩⟩

/-- **The dual identification `2-Cok(w) ≃ h`.** -/
theorem PureConfiguration.isTwoCokernel_dinversion (P : PureConfiguration O a b c d) :
    IsTwoCokernel O (c ≫ b) P.h :=
  isTwoCokernel_of_op P.op.isTwoKernel_dinversion

/-- **The Pure Snake Lemma**: the left-hand vertical is a normal 2-monomorphism. This needs no
hypothesis on the 2-category. -/
theorem PureConfiguration.isNormalMono (P : PureConfiguration O a b c d) : IsNormalMono O P.f :=
  ⟨C, c ≫ b, P.isTwoKernel_dinversion⟩

/-- **The Pure Snake Lemma**: the right-hand vertical is a normal 2-epimorphism. -/
theorem PureConfiguration.isNormalEpi (P : PureConfiguration O a b c d) : IsNormalEpi O P.h :=
  ⟨X, c ≫ b, P.isTwoCokernel_dinversion⟩

end Pure

section PureSnake

variable [Bicategory.Strict B] {O : B} [HasBizero O] [TwoZExact O] {A C X Y Z : B}
  {a : A ⟶ Y} {b : Y ⟶ C} {c : X ⟶ Y} {d : Y ⟶ Z}

/-- **Homological self-duality makes the dinversion of a pure configuration normal.** This is the
one point at which the Pure Snake Lemma uses homological self-duality. -/
theorem PureConfiguration.isNormal_dinversion (P : PureConfiguration O a b c d)
    (hHSD : IsHSD O) : IsNormal O (c ≫ b) :=
  hHSD.isNormal P.isZeroAntinormal P.isDinverse

/-- **Proposition 4.18 `Criteria HSD`, (i) ⟹ (iii)**, which is also a proof of the Pure Snake
Lemma. -/
theorem isPureSnake_of_isHSD (hHSD : IsHSD O) : IsPureSnake O := by
  intro A Y C X Z I J a b c d P e m j he hm ⟨θ⟩
  exact (isNormal_iff_isEquiv1_comparison P.isTwoKernel_dinversion he
    P.isTwoCokernel_dinversion hm θ).mp (P.isNormal_dinversion hHSD)

/-- **Proposition 4.18 `Criteria HSD`, (iii) ⟹ (i).** Every antinormal decomposition of the zero map
arises from a pure configuration, by `IsZeroAntinormal.nonempty_pureConfiguration`, and the
comparison of that configuration is the comparison of its dinversion. -/
theorem isHSD_of_isPureSnake (H : IsPureSnake O) : IsHSD O := by
  refine isHSD_iff_forall.mpr ?_
  intro K X R N C m e hme k q h
  obtain ⟨P⟩ := hme.nonempty_pureConfiguration h
  obtain ⟨j, ⟨θ⟩⟩ := exists_comparison P.isTwoKernel_dinversion
    (isTwoCokernel_twoCokernel O P.f) P.isTwoCokernel_dinversion (isTwoKernel_twoKernel O P.h)
  exact (isNormal_iff_isEquiv1_comparison P.isTwoKernel_dinversion
    (isTwoCokernel_twoCokernel O P.f) P.isTwoCokernel_dinversion
    (isTwoKernel_twoKernel O P.h) θ).mpr
    (H P (isTwoCokernel_twoCokernel O P.f) (isTwoKernel_twoKernel O P.h) ⟨θ⟩)

/-- **The Pure Snake Lemma**: the induced sequence is exact at `X`. The left-hand vertical is
itself a 2-kernel of the dinversion; homological self-duality supplies the normality of the
dinversion that Definition 4.5 `Def:ExactSequence` asks of the second 1-cell. -/
theorem PureConfiguration.isExactAt_left (P : PureConfiguration O a b c d) (hHSD : IsHSD O) :
    IsExactAt O P.f (c ≫ b) :=
  IsExactAt.of_isTwoKernel (isEquiv1_id A).isNormalEpi (eqToIso (Category.id_comp P.f)).symm
    P.isTwoKernel_dinversion (P.isNormal_dinversion hHSD)

/-- **The Pure Snake Lemma**: the induced sequence is exact at `C`. -/
theorem PureConfiguration.isExactAt_right (P : PureConfiguration O a b c d) (hHSD : IsHSD O) :
    IsExactAt O (c ≫ b) P.h :=
  IsExactAt.of_isTwoCokernel (P.isNormal_dinversion hHSD)
    (eqToIso (Category.comp_id P.h)).symm P.isTwoCokernel_dinversion
    (isEquiv1_id Z).isNormalMono

end PureSnake

section OppositeHSD

open Opposite Bicategory.Opposite

variable [Bicategory.Strict B] {O : B} [HasBizero O] [IsStrongBizero O] {K X R N C : B}
  {m : K ⟶ X} {e : X ⟶ R} {k : N ⟶ X} {q : X ⟶ C}

/-- An antinormal pair dualises to one with its two halves exchanged. -/
theorem isAntinormalPair_op (h : IsAntinormalPair O m e) : IsAntinormalPair (op O) e.op m.op :=
  ⟨isNormalMono_op h.isNormalEpi, isNormalEpi_op h.isNormalMono⟩

theorem isAntinormalPair_of_op (h : IsAntinormalPair (op O) e.op m.op) : IsAntinormalPair O m e :=
  ⟨isNormalMono_of_op (by simpa using h.isNormalEpi),
    isNormalEpi_of_op (by simpa using h.isNormalMono)⟩

/-- An antinormal decomposition of the zero map dualises to one with its two halves
exchanged. -/
theorem isZeroAntinormal_op (h : IsZeroAntinormal O m e) : IsZeroAntinormal (op O) e.op m.op where
  toIsAntinormalPair := isAntinormalPair_op h.toIsAntinormalPair
  isEssNull_comp := isEssNull_op h.isEssNull_comp

theorem isZeroAntinormal_of_op (h : IsZeroAntinormal (op O) e.op m.op) :
    IsZeroAntinormal O m e where
  toIsAntinormalPair := isAntinormalPair_of_op h.toIsAntinormalPair
  isEssNull_comp := isEssNull_of_op (by simpa using h.isEssNull_comp)

/-- **The dinverse of the dual pair is the dual of the dinverse**, with its two halves
exchanged; so the dinversion of the dual pair is the dual of the dinversion. -/
theorem isDinverse_op (h : IsDinverse O m e k q) : IsDinverse (op O) e.op m.op q.op k.op :=
  ⟨isTwoKernel_op h.isTwoCokernel, isTwoCokernel_op h.isTwoKernel⟩

theorem isDinverse_of_op (h : IsDinverse (op O) e.op m.op q.op k.op) : IsDinverse O m e k q :=
  ⟨isTwoKernel_of_op (by simpa using h.isTwoCokernel),
    isTwoCokernel_of_op (by simpa using h.isTwoKernel)⟩

end OppositeHSD

section OppositeHSD'

open Opposite Bicategory.Opposite

variable [Bicategory.Strict B] {O : B} [HasBizero O] [TwoZExact O]

/-- **Homological self-duality is self-dual.** The dinversion of the dual antinormal pair is the
dual of the dinversion, read backwards. -/
theorem isHSD_op (h : IsHSD O) : IsHSD (op O) := by
  refine isHSD_iff_forall.mpr ?_
  intro K X R N C m e hme k q hkq
  exact isNormal_op (h.isNormal (isZeroAntinormal_of_op (by simpa using hme))
    (isDinverse_of_op (by simpa using hkq)))

theorem isHSD_of_op (h : IsHSD (op O)) : IsHSD O := by
  refine isHSD_iff_forall.mpr ?_
  intro K X R N C m e hme k q hkq
  exact isNormal_of_op (h.isNormal (isZeroAntinormal_op hme) (isDinverse_op hkq))

theorem isHSD_op_iff : IsHSD (op O) ↔ IsHSD O :=
  ⟨isHSD_of_op, isHSD_op⟩

end OppositeHSD'

section SymmetricExactness

open Opposite Bicategory.Opposite

variable [Bicategory.Strict B] {O : B} [HasBizero O] [IsStrongBizero O] {K N X R C A A' A'' I J : B}
  {m : K ⟶ X} {e : X ⟶ R} {k : N ⟶ X} {q : X ⟶ C}

/-- **An antinormal pair is short 2-exact exactly when its dinversion is null**, first half.

Both directions are the same three-line chase read in the two possible orders. If `m` is a
2-kernel of `e` then `k` factors through `m`, so `k ≫ q` is null because `m ≫ q` is; if `k ≫ q` is
null then every `t` killed by `e` factors through `k`, hence is killed by `q`, hence factors
through `m` — which is a 2-kernel of `q` because it is a normal 2-monomorphism. -/
theorem IsZeroAntinormal.isTwoKernel_iff_isEssNull_dinversion (hme : IsZeroAntinormal O m e)
    (hkq : IsDinverse O m e k q) : IsTwoKernel O e m ↔ IsEssNull O (k ≫ q) := by
  have hk := hkq.isTwoKernel
  have hq := hkq.isTwoCokernel
  constructor
  · intro h
    obtain ⟨u, ⟨γ⟩⟩ := h.fac k hk.isEssNull_comp
    exact (hq.isEssNull_comp.comp_left u).of_iso
      ((eqToIso (Category.assoc u m q)).symm ≪≫ Bicategory.whiskerRightIso γ q)
  · intro h
    have hm : IsTwoKernel O q m := hme.toIsAntinormalPair.isTwoKernel_of_isTwoCokernel hq
    refine ⟨hme.isEssNull_comp, fun t ht => ?_, hm.isTwoMono⟩
    obtain ⟨u, ⟨γ⟩⟩ := hk.fac t ht
    exact hm.fac t ((h.comp_left u).of_iso
      ((eqToIso (Category.assoc u k q)).symm ≪≫ Bicategory.whiskerRightIso γ q))

/-- The second half, obtained by transport: the dinversion of the dual antinormal pair is the
dual of the dinversion, so the criterion is literally self-dual. -/
theorem IsZeroAntinormal.isTwoCokernel_iff_isEssNull_dinversion (hme : IsZeroAntinormal O m e)
    (hkq : IsDinverse O m e k q) : IsTwoCokernel O m e ↔ IsEssNull O (k ≫ q) := by
  have H := (isZeroAntinormal_op hme).isTwoKernel_iff_isEssNull_dinversion (isDinverse_op hkq)
  have hnull : IsEssNull (Opposite.op O) (q.op ≫ k.op) ↔ IsEssNull O (k ≫ q) :=
    isEssNull_op_iff (k ≫ q)
  exact isTwoKernel_op_iff.symm.trans (H.trans hnull)

/-- **An antinormal pair is short 2-exact exactly when its dinversion is null**, Proposition 4.8
`P:NullDinversion`. This is the one formulation of exactness that is visibly symmetric: the
dinversion `k ≫ q` is the 1-cell `2-Ker(e) → 2-Cok(m)` that homological self-duality is a statement
about, and dualising the configuration replaces it by its own opposite. -/
theorem IsZeroAntinormal.isSES_iff_isEssNull_dinversion (hme : IsZeroAntinormal O m e)
    (hkq : IsDinverse O m e k q) : IsSES O m e ↔ IsEssNull O (k ≫ q) :=
  ⟨fun h => (hme.isTwoKernel_iff_isEssNull_dinversion hkq).mp h.isTwoKernel,
    fun h => ⟨(hme.isTwoKernel_iff_isEssNull_dinversion hkq).mpr h,
      (hme.isTwoCokernel_iff_isEssNull_dinversion hkq).mpr h⟩⟩

/-- **Corollary 4.9 `Cor Exact Null Dinversion`**, a fourth condition for Proposition 4.4
`Exactness Self-Dual`: a pair `(f, g)` of composable normal 1-cells with null composite is exact
exactly when the dinversion `2-ker(2-coim(g)) ≫ 2-cok(2-img(f)) : 2-Ker(g) ⟶ 2-Cok(f)` of its
antinormal pair `(2-img(f), 2-coim(g))` is null.

Conditions (i) and (ii) of the proposition are exchanged by duality; this one is fixed by it. It
also locates exactness inside Section 4: homological self-duality asks the dinversion of an
antinormal pair to be *normal*, exactness asks it to be *null*, and a null 1-cell is normal by
Proposition 4.13 `P:NullNormal`. So exactness at a spot is the degenerate case of the condition,
and homological self-duality is the genuine strengthening — not a hypothesis the symmetry
needs. -/
theorem isExactAt_iff_isEssNull_dinversion {f : A ⟶ A'} {g : A' ⟶ A''} {ef : A ⟶ I} {mf : I ⟶ A'}
    (θf : f ≅ ef ≫ mf) (hef : IsNormalEpi O ef) (hmf : IsNormalMono O mf) {eg : A' ⟶ J}
    {mg : J ⟶ A''} (θg : g ≅ eg ≫ mg) (heg : IsNormalEpi O eg) (hmg : IsNormalMono O mg)
    (hfg : IsEssNull O (f ≫ g)) {k' : N ⟶ A'} {q' : A' ⟶ C}
    (hkq : IsDinverse O mf eg k' q') : IsExactAt O f g ↔ IsEssNull O (k' ≫ q') := by
  haveI := hef.isTwoEpi
  haveI := hmg.isTwoMono
  have hme : IsZeroAntinormal O mf eg :=
    ⟨⟨hmf, heg⟩, IsEssNull.of_comp_isTwoMono mg (IsEssNull.of_comp_isTwoEpi ef (hfg.of_iso
      (Bicategory.whiskerRightIso θf g ≪≫ Bicategory.whiskerLeftIso (ef ≫ mf) θg ≪≫
        eqToIso (by simp))))⟩
  have hses : IsTwoKernel O g mf ↔ IsSES O mf eg := (exactness_tfae θf hef hmf θg heg hmg).out 0 2
  rw [isExactAt_iff θf hef hmf θg heg hmg, hses,
    hme.isSES_iff_isEssNull_dinversion hkq]

end SymmetricExactness

end SnakeLean
