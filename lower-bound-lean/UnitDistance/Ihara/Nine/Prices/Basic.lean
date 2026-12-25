module

public import UnitDistance.Ihara.Nine.Prices.A
import UnitDistance.BinaryTower.FiniteClock

@[expose] public section

namespace UnitDistance.Ihara.Nine.Prices
open Finset

def t : ℚ := 984 / 2281

def h (x : ℚ) : ℚ := (1 + x) * (1 + x ^ 2)

def H (x : ℚ) (v : ℕ) : ℚ :=
  ∏ i ∈ range (Nine.sideCount v), (1 + x ^ Nine.sideDeg i)

def η (x : ℚ) (q : ℕ) : ℚ :=
  1 / h x + ∑ v ∈ range (q - 1), x ^ (v + 1) / H x v

def u (x : ℚ) : ℕ → ℚ
  | 0 => x * ((1 - x) / A x + x / h x)
  | k + 1 => 1 / h x + (∑ v ∈ range k, x ^ (2 * v + 2) / H x v) + x ^ (2 * k + 3) / H x k

def cstar (x : ℚ) : ℚ := 1 - (1 - x) * x ^ 3 / h x

def V (x : ℚ) (g : ℕ) : ℚ :=
  cstar x + ∑ a ∈ range g, x ^ (a + 2) * u x (g - 1 - a)

def initialPrice (x : ℚ) : ℚ :=
  ∑ j ∈ range 10, x ^ (j + 4) * u x (9 - j)

def periodEntries : List (ℕ × ℕ) := [
  (11, 3),
  (13, 1),
  (13, 4),
  (16, 4),
  (19, 4),
  (22, 2),
  (23, 3),
  (25, 2),
  (26, 2),
  (27, 1),
  (27, 4),
  (30, 5),
  (34, 1),
  (34, 3),
  (36, 4),
  (39, 3),
  (41, 3),
  (43, 1),
  (43, 3),
  (45, 7),
  (51, 2),
  (52, 3),
  (54, 2),
  (55, 2),
  (56, 2),
  (57, 1),
  (57, 4),
  (60, 1),
  (60, 4),
  (63, 2),
  (64, 1),
  (64, 3),
  (66, 3),
  (68, 2),
  (69, 6),
  (74, 1),
  (74, 5),
  (78, 2),
  (79, 3),
  (81, 9)
]

def periodPrice (x : ℚ) : ℚ :=
  (periodEntries.map fun p => x ^ p.1 * V x p.2).sum

def price (x : ℚ) : ℚ := initialPrice x + periodPrice x / (1 - x ^ 78)

def R : ℚ := price t

theorem t_pos : 0 < t := by decide +kernel
theorem t_lt : t < 1 := by decide +kernel

theorem η_one (x : ℚ) : η x 1 = 1 / h x := by simp [η]

theorem η_step (x : ℚ) (q : ℕ) :
    η x (q + 2) = η x (q + 1) + x ^ (q + 1) / H x q := by
  simp only [η, Nat.succ_sub_one, sum_range_succ, add_assoc]

theorem u_zero (x : ℚ) : u x 0 = x * ((1 - x) / A x + x / h x) := rfl

theorem u_succ (x : ℚ) (k : ℕ) :
    u x (k + 1) = 1 / h x + (∑ v ∈ range k, x ^ (2 * v + 2) / H x v) + x ^ (2 * k + 3) / H x k := rfl

end UnitDistance.Ihara.Nine.Prices
