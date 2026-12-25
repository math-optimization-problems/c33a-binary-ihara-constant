module

public import UnitDistance.Ihara.Nine.Raw.Data
public import UnitDistance.BinaryTower.WordPowers

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.BinaryTower.Presentation

noncomputable def turn (n : Nat) (i : Fin 8) : Free Nat :=
  if i.val < 7 then X ((n + 6 * i.val) % 7) else 0

theorem turn_mem (n : Nat) (i : Fin 8) : turn n i ∈ level X 1 := by
  unfold turn
  split
  · exact letter _ _
  exact Submodule.zero_mem _

theorem words_nil {j : Nat} (hj : 6 ≤ j) : words j = [] := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 6 := ⟨j - 6, by omega⟩
  rfl

theorem folded_nil (s : Nat) {j : Nat} (hj : 6 ≤ j) : folded s j = [] := by
  rw [folded, words_nil hj, List.map_nil]

private theorem sizes :
    ∀ j ∈ List.range 6, ∀ w ∈ words j, j + 4 ≤ w.length ∧ w.length ≤ 9 := by
  decide +kernel

theorem length_folded {s j : Nat} {w : List Nat} (hw : w ∈ folded s j) :
    j + 4 ≤ w.length ∧ w.length ≤ 9 := by
  by_cases hj : 6 ≤ j
  · rw [folded_nil _ hj] at hw
    exact False.elim (List.not_mem_nil hw)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  rw [List.length_map]
  exact sizes j (List.mem_range.mpr (by omega)) v hv

end UnitDistance.Ihara.Nine.Raw
