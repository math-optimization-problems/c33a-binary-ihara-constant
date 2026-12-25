module

public import UnitDistance.Ihara.Nine.Code
public import UnitDistance.Ihara.Nine.Prices.Basic
import UnitDistance.BinaryTower.LocalPlace

@[expose] public section

namespace UnitDistance.Ihara.Nine
open Prices

def Code.price (c : Code) : ℚ :=
  t ^ Code.shift c * (if Code.anchor c then cstar t else u t (Code.p c))

def rowPrice (j m : ℕ) : ℚ := Code.price (typeIndex j m)

theorem rowPrice_anchor {j m : ℕ} (ha : Code.anchor (typeIndex j m) = true) :
    rowPrice j m = t ^ Code.shift (typeIndex j m) * cstar t := by
  rw [rowPrice, Code.price, ite_eq_left ha]

theorem rowPrice_companion {j m : ℕ} (ha : Code.anchor (typeIndex j m) = false) :
    rowPrice j m = t ^ Code.shift (typeIndex j m) * u t (Code.p (typeIndex j m)) := by
  simp [rowPrice, Code.price, ha]

theorem Code.price_initial (j : Fin 10) :
    Code.price (.inl j) = t ^ (j.val + 4) * u t (9 - j.val) := rfl

theorem Code.price_anchor (n : ℕ) (b : Fin 40) :
    Code.price (.inr (n, b, 0)) = t ^ (78 * n + d b) * cstar t := rfl

theorem Code.price_companion (n : ℕ) (b : Fin 40) (a : ℕ) :
    Code.price (.inr (n, b, a + 1)) =
      t ^ (78 * n + d b) * (t ^ (a + 2) * u t (gap b - 1 - a)) := by
  change t ^ (78 * n + d b + (a + 2)) * u t (gap b - (a + 1)) = _
  rw [show gap b - (a + 1) = gap b - 1 - a by omega, pow_add, mul_assoc]

end UnitDistance.Ihara.Nine
