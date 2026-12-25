module

public import UnitDistance.Ihara.Three.Labels
public import UnitDistance.Ihara.Ranks.Top
import UnitDistance.Ihara.Ranks.Precision

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.BinaryTower (ones ones_block)
open UnitDistance.BinaryTower.Slope (ones_pos)

variable {C : High.Cut} {N j m : Nat}

private theorem high_weight (hl : 383 * 2 ^ j < 128 * m) (hu : m < 3 * 2 ^ j) :
    10 ≤ High.weight j m := by
  have hj : 7 < j := by
    by_contra! h
    have hh : 2 ^ j ≤ 128 := Nat.pow_le_pow_right (by decide) h
    omega
  obtain ⟨k, rfl⟩ : ∃ k, j = 7 + k := ⟨j - 7, by omega⟩
  have he : 2 ^ (7 + k) = 128 * 2 ^ k := pow_add _ _ _
  rw [he] at hl hu
  let v := m - 383 * 2 ^ k
  have hv : v < 2 ^ k := by unfold v; omega
  have hb : v + 2 ^ k * 127 < 2 ^ (7 + k) := by omega
  have hm : m = v + 2 ^ k * 127 + 2 ^ (7 + k) * 2 := by unfold v; omega
  have hp := ones_pos (show 0 < v by unfold v; omega)
  rw [hm, High.Profile.weight_two hb, ones_block k _ _ hv, show ones 127 = 7 by decide +kernel]
  omega

theorem classify (hc : 383 * C.b ≤ 128 * C.a) (h : High.label C N j m) :
    m = Three.num j ∨ 10 ≤ High.weight j m := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hj, ho, hl, hu, _⟩
  · exact Or.inl rfl
  by_cases hm : m < 3 * 2 ^ j
  · right
    refine high_weight ?_ hm
    apply Nat.lt_of_mul_lt_mul_left (a := C.b)
    calc
      C.b * (383 * 2 ^ j) = 383 * C.b * 2 ^ j := by ring
      _ ≤ 128 * C.a * 2 ^ j := Nat.mul_le_mul_right _ hc
      _ = 128 * (C.a * 2 ^ j) := by ring
      _ < 128 * (C.b * m) := Nat.mul_lt_mul_of_pos_left hl (by decide)
      _ = C.b * (128 * m) := by ring
  left
  have ht : m < 3 * 2 ^ j + 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := C.b)
    have h' := Nat.mul_lt_mul_of_pos_right C.hi (Nat.succ_pos (2 ^ j))
    exact (hu.trans_lt h').trans_eq (by rw [Nat.succ_eq_add_one]; ring)
  have he : 2 ^ j % 2 = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ]
    omega
  unfold Three.num
  omega

end UnitDistance.Ihara.Nine.Raw
