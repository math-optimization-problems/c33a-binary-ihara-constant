module

public import UnitDistance.Ihara.Nine.Raw.Shape
public import UnitDistance.Ihara.Nine.Raw.Index
public import UnitDistance.Ihara.Three.Presentation
import UnitDistance.Ihara.Nine.Raw.Memo

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.BinaryTower
open Trace.Raw.Code (letters)

def dist (j w : Nat) := ((letters w).map fun i => 9 + j - i).reverse

def query (j : Nat) := memo.get (2 ^ (9 + j)) (2 ^ 9 * Three.num j) 9

private theorem match_all :
    ∀ j ∈ List.range 6, 2 ^ 9 * Three.num j < 2 ^ 32 ∧
      (query j).map (List.map (dist j)) = some (words j) ∧
      ∀ w ∈ (query j).getD [], ∀ i ∈ letters w, i ≤ 9 + j := by
  decide +kernel

theorem matched {j : Nat} (hj : j < 6) :
    2 ^ 9 * Three.num j < 2 ^ 32 ∧ ∃ p, query j = some p ∧
      p.map (dist j) = words j ∧ ∀ w ∈ p, ∀ i ∈ letters w, i ≤ 9 + j := by
  obtain ⟨hb, ht, hi⟩ := match_all j (List.mem_range.mpr hj)
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp ht
  rw [hp] at hi
  exact ⟨hb, p, hp, he, hi⟩

end UnitDistance.Ihara.Nine.Raw
