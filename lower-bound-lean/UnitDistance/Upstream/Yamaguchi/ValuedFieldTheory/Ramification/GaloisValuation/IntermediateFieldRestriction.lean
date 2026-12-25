module

/-
Ported from Naganori Yamaguchi, SawinTotallyRealTowers, commit
3a455e1aa9140dbbe7b7d68f508392a69c86d0f4, under Apache-2.0.
Modified by G. Du (2026) for Lean 4.36.0 / Mathlib v4.36.0;
project-local imports relocated.
Original declaration namespaces and mathematical statements are retained.
-/


public import Mathlib.FieldTheory.Galois.Basic
import UnitDistance.Ihara.GenusIndex

@[expose] public section

/-!
# Restriction between normal intermediate fields

This module packages the canonical restriction map between two intermediate
fields in a common ambient extension without requiring callers to install the
auxiliary algebra and scalar-tower instances.
-/

noncomputable section

namespace RamificationTheory

universe u v

variable {K : Type u} {Omega : Type v}
  [Field K] [Field Omega] [Algebra K Omega]

/-- Restriction `Gal(F/K) → Gal(E/K)` for two intermediate fields `E ≤ F`
in one ambient extension. -/
noncomputable def intermediateFieldRestrictNormalHom
    (E F : IntermediateField K Omega) (hEF : E ≤ F) [Normal K E] :
    (F ≃ₐ[K] F) →* (E ≃ₐ[K] E) := by
  letI : Algebra E F :=
    RingHom.toAlgebra (IntermediateField.inclusion hEF).toRingHom
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' rfl
  exact AlgEquiv.restrictNormalHom E

/-- Evaluation of the canonical intermediate-field restriction after both
sides are included in the common ambient field. -/
theorem intermediateFieldRestrictNormalHom_apply_val
    (E F : IntermediateField K Omega) (hEF : E ≤ F) [Normal K E]
    (sigma : F ≃ₐ[K] F) (x : E) :
    E.val (intermediateFieldRestrictNormalHom E F hEF sigma x) =
      F.val (sigma (IntermediateField.inclusion hEF x)) := by
  let : Algebra E F :=
    RingHom.toAlgebra (IntermediateField.inclusion hEF).toRingHom
  let : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' rfl
  have h := AlgEquiv.restrictNormal_commutes sigma E x
  exact congrArg F.val h

end RamificationTheory
