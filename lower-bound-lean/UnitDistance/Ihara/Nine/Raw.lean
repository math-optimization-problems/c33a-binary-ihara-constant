module

public import UnitDistance.Ihara.Nine.Raw.Fold
public import UnitDistance.Ihara.Nine.Raw.Labels
public import UnitDistance.Ihara.Ranks.HighColumns
import UnitDistance.Ihara.Three.RawImage

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.BinaryTower.Presentation
noncomputable section

variable {C : High.Cut} {N r : Nat} {p : Free (Fin 8)}

theorem relation_of_cut (hc : 383 * C.b ≤ 128 * C.a) (hN : 9 ≤ N) (n : Nat)
    (hp : p ∈ Three.constraints 6 C N (2 ^ r)) :
    eval (turn n) p ∈ level X 10 ∨ ∃ s < 7, ∃ j < 6,
      eval (turn n) p - ((folded s j).map (word X)).sum ∈ level X 10 := by
  obtain ⟨q, hq, rfl⟩ := hp
  rcases hq with hu | ⟨s, j, m, ha, rfl⟩
  · exact Or.inl (free_filtered.eval_mem (turn_mem n)
      (Three.rev_level (down X (by omega : 10 ≤ N + 1) hu)))
  rcases classify hc ha with rfl | hw
  · have h := expand (r := r) (s := s) (j := j) hN n
    by_cases hj : j < 6
    · exact Or.inr ⟨_, Nat.mod_lt _ (by decide : 0 < 7), j, hj, h⟩
    rw [folded_nil _ (Nat.le_of_not_gt hj), List.map_nil, List.sum_nil, sub_zero] at h
    exact Or.inl h
  exact Or.inl (free_filtered.eval_mem (turn_mem n)
    (Three.rev_level (down X hw (High.equation_mem 6 r s ha))))

end
end UnitDistance.Ihara.Nine.Raw
