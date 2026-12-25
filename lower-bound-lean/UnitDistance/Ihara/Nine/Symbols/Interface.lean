module

public import UnitDistance.Ihara.Nine.Data
import UnitDistance.BinaryTower.MatrixTransfer

@[expose] public section

namespace UnitDistance.Ihara.Nine
open UnitDistance.BinaryTower Presentation
open Three (Flag seq)
noncomputable section

theorem AdaptedDouble.initial {K B : Type} [Field K] [Ring B] [Algebra K B] {F : Flag K B}
    {T : Delays.Frame F} {a b : B} (h : AdaptedDouble T a b) :
    Finset.range 57 ⊆ T.S :=
  fun i hi => h.mem i (Finset.mem_range.mp hi)

theorem AdaptedSide.initial {K B : Type} [Field K] [Ring B] [Algebra K B] {F : Flag K B}
    {T : Delays.Frame F} {b : B} {z : ℕ → B} {v : ℕ} (h : AdaptedSide T b z v) :
    Finset.range 37 ⊆ T.S :=
  fun i hi => h.mem i (Finset.mem_range.mp hi)

namespace Symbols

def DoubleReadings (B : Set (Free (Fin 8))) (n : ℕ) : Prop :=
  ∀ i < 57, ∃ l : Free (Fin 8) →ₗ[k] k, Presentation.ideal B ≤ LinearMap.ker l ∧
    level X (doubleDeg i + 1) ≤ LinearMap.ker l ∧
    ∀ j < 57, l (doubleSlot (seq X n 0) (seq X n 1) j) = if i = j then 1 else 0

def SideReadings (B : Set (Free (Fin 8))) (n : ℕ) : Prop :=
  ∀ i < 37, ∃ l : Free (Fin 8) →ₗ[k] k, Presentation.ideal B ≤ LinearMap.ker l ∧
    level X (sideDeg i + 1) ≤ LinearMap.ker l ∧
    ∀ j < 37, l (sideSlot (seq X n 1) (seq X n) 7 j) = if i = j then 1 else 0

end Symbols
end
end UnitDistance.Ihara.Nine
