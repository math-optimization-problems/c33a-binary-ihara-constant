module

public import Mathlib.Data.List.Basic
import UnitDistance.Ihara.Fox.Basic

@[expose] public section

namespace UnitDistance.Ihara.Nine.Coordinate

def part (F : List (List Nat)) (a b w : List Nat) : Nat :=
  if a.length + b.length ≤ w.length ∧ w.take a.length = a ∧ w.drop (w.length - b.length) = b
  then F.count ((w.drop a.length).take (w.length - (a.length + b.length))) else 0

def cancel (W F : List (List Nat)) (d : Nat) : Prop :=
  ∀ w ∈ W, ∀ i ∈ List.range (d + 1 - 4), ∀ j ∈ List.range (d - i + 1 - 4),
    (W.map (part F (w.take i) (w.drop (d - j)))).sum % 2 = 0

instance (W F : List (List Nat)) (d : Nat) : Decidable (cancel W F d) := by
  unfold cancel
  infer_instance

end UnitDistance.Ihara.Nine.Coordinate
