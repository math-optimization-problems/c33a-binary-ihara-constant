module

public import UnitDistance.Ihara.Nine.Data
import UnitDistance.Ihara.Nine.Code

@[expose] public section

namespace UnitDistance.Ihara.Nine.Prices

def A (x : ℚ) : ℚ := (1 + x ^ 1) ^ 2 * (1 + x ^ 2) ^ 3 * (1 + x ^ 3) ^ 2 * (1 + x ^ 4) ^ 4 * (1 + x ^ 5) ^ 3 * (1 + x ^ 6) ^ 5 * (1 + x ^ 7) ^ 7 * (1 + x ^ 8) ^ 14 * (1 + x ^ 9) ^ 17

theorem A_eq (x : ℚ) : A x = ∏ i ∈ Finset.range 57, (1 + x ^ Nine.doubleDeg i) := by
  simp only [A, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
    Nine.doubleDeg, Nine.doubleDegList, List.getD_eq_getElem?_getD]
  norm_num
  ring

theorem A_pos {x : ℚ} (hx : 0 < x) : 0 < A x := by
  unfold A
  positivity

end UnitDistance.Ihara.Nine.Prices
