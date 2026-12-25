module

public import UnitDistance.Ihara.Genus.Dual
public import Ihara.BranchEmbedding
import UnitDistance.Ihara.Genus.Values

@[expose] public section

/-!
# Simultaneous coordinates on the affine order and all its completions

Every binary layer admits two integral bases whose images are mutually
dual for the sum of products over the embeddings. We keep the two
affine bijections and their commuting squares with every localization.
-/

namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.asClosure _root_.Ihara.Tuples
open scoped Classical
noncomputable section

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω] [CharP Ω 2]
    [Module (ZMod 2) Ω] [Module (ZMod 2) O]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    {D : ∀ i, PlaceData 2 K Ω (P i)} (C : Cover (PlaceData.places O D) 2)
    (H : Subgroup C.G) (J : Type)

def inField (x : C.lattice H) : subfield C H :=
  ⟨x.val, ((C.lattice_iff H _).mp x.property).1⟩

omit [Module (ZMod 2) O] in
theorem inField_add (x y : C.lattice H) :
    inField C H (x+y) = inField C H x + inField C H y := rfl

def entry (i : I) (x : J → O) (j : J) : (D i).F :=
  (D i).square.loc (algebraMap O K (x j))

structure Coordinates where
  basis : (J → O) ≃ₗ[ZMod 2] C.lattice H
  localBasis : ∀ i, (J → (D i).F) ≃ₗ[(D i).F] C.tuples H i
  chart : ∀ i x, localBasis i (entry (D:=D) J i x) = C.diagonal H i (inField C H (basis x))

structure Frames [Fintype J] where
  card : Fintype.card J = H.index
  left : Coordinates C H J
  right : Coordinates C H J
  paired : ∀ i, Paired (left.localBasis i) (right.localBasis i)

variable [IsIntegrallyClosed O] [IsFractionRing O K]

def initial : Coordinates C ⊤ Unit where
  basis := (single _ _).trans C.firstLattice
  localBasis i := (single _ _).trans (C.firstTuples i).toLinearEquiv
  chart i x := (C.firstLattice_diagonal i (x ())).symm

theorem paired_of_subsingleton {F Ψ G X : Type} [Field F] [Field Ψ] [Algebra F Ψ]
    [Group G] {r : Gal(Ψ/F) →* G} [MulAction G X] [CharP Ψ 2] [Fintype X]
    (x0 : X) (hsub : ∀ a : X, a = x0) (A : (Unit → F) ≃ₗ[F] space r X)
    (hA : ∀ f : Unit → F, (A f).val x0 = algebraMap F Ψ (f ())) :
    Paired A A := by
  intro f g
  rw [Finset.sum_eq_single x0 (fun a _ ha => absurd (hsub a) ha)
        (fun h => absurd (Finset.mem_univ x0) h)]
  rw [Finset.sum_eq_single () (fun a _ ha => absurd (Subsingleton.elim a ()) ha)
        (fun h => absurd (Finset.mem_univ ()) h)]
  rw [hA f, hA g, map_mul]

def first : Frames C ⊤ Unit where
  card := by simp
  left := initial C
  right := initial C
  paired i :=
    paired_of_subsingleton (QuotientGroup.mk 1)
      (fun a => QuotientGroup.subsingleton_quotient_top.elim a (QuotientGroup.mk 1))
      ((initial C).localBasis i) (fun _ => rfl)

variable {C H J} {χ : H →* Multiplicative (ZMod 2)} {z : Ω}

def Coordinates.extend (A : Coordinates C H J) (hz : C.Primitive H χ z)
    (ho : Function.Surjective χ) : Coordinates C (nextSubgroup H χ) (J ⊕ J) where
  basis := (pair A.basis).trans (hz.affineEquiv ho)
  localBasis i := (pair (A.localBasis i)).trans (hz.tupleEquiv i ho)
  chart i x :=
    (congrArg (hz.tupleEquiv i ho)
      (Prod.ext (A.chart i (x ∘ Sum.inl)) (A.chart i (x ∘ Sum.inr)))).trans
      (hz.tupleEquiv_lattice ho i (A.basis (x ∘ Sum.inl)) (A.basis (x ∘ Sum.inr)))

def Coordinates.extendDual (A : Coordinates C H J) (hz : C.Primitive H χ z)
    (ho : Function.Surjective χ) : Coordinates C (nextSubgroup H χ) (J ⊕ J) where
  basis := (dualPair A.basis).trans (hz.affineEquiv ho)
  localBasis i := (dualPair (A.localBasis i)).trans (hz.tupleEquiv i ho)
  chart i x := by
    let u := x ∘ Sum.inl
    let v := x ∘ Sum.inr
    let e := fun a : J → O => A.localBasis i (entry (D:=D) J i a)
    change hz.tupleEquiv i ho (e u + e v, e u) = _
    have add : e u + e v =
        C.diagonal H i (inField C H (A.basis u + A.basis v)) :=
      (congrArg₂ (· + ·) (A.chart i u) (A.chart i v)).trans
        (map_add (C.diagonal H i) (inField C H (A.basis u)) (inField C H (A.basis v))).symm
    exact (congrArg (hz.tupleEquiv i ho) (Prod.ext add (A.chart i u))).trans
      (hz.tupleEquiv_lattice ho i (A.basis u + A.basis v) (A.basis u))

def Frames.extend [Fintype J] (A : Frames C H J) (hz : C.Primitive H χ z)
    (ho : Function.Surjective χ) (hi : χ.ker.index = 2) :
    Frames C (nextSubgroup H χ) (J ⊕ J) where
  card := by rw [Fintype.card_sum,A.card,next_index H χ hi,two_mul]
  left := A.left.extend hz ho
  right := A.right.extendDual hz ho
  paired i := (A.paired i).step (hz.double i ho)

theorem frames (C : Cover (PlaceData.places O D) 2) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (Frames C ⊥ J) := by
  apply C.induction (fun H => ∃ (J : Type) (_ : Fintype J), Nonempty (Frames C H J))
  · exact ⟨Unit,inferInstance,⟨first C⟩⟩
  · rintro H χ ho hi z hz ⟨J,t,⟨A⟩⟩
    exact ⟨J ⊕ J,inferInstance,⟨A.extend hz ho hi⟩⟩

end
end UnitDistance.Ihara.Genus
