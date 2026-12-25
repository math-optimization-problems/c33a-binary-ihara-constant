module

public import UnitDistance.Ihara.Nine.Data
import Mathlib.Data.List.GetD
import UnitDistance.Ihara.Nine.Discount

@[expose] public section

namespace UnitDistance.Ihara.Nine

abbrev Code := Fin 10 ⊕ (ℕ × Fin 40 × ℕ)

def r (b : Fin 40) : ℕ :=
  match b.val with
  | 0 => 9
  | 1 => 12
  | 2 => 13
  | 3 => 17
  | 4 => 21
  | 5 => 25
  | 6 => 27
  | 7 => 30
  | 8 => 32
  | 9 => 34
  | 10 => 35
  | 11 => 39
  | 12 => 44
  | 13 => 45
  | 14 => 48
  | 15 => 52
  | 16 => 55
  | 17 => 58
  | 18 => 59
  | 19 => 62
  | 20 => 69
  | 21 => 71
  | 22 => 74
  | 23 => 76
  | 24 => 78
  | 25 => 80
  | 26 => 81
  | 27 => 85
  | 28 => 86
  | 29 => 90
  | 30 => 92
  | 31 => 93
  | 32 => 96
  | 33 => 99
  | 34 => 101
  | 35 => 107
  | 36 => 108
  | 37 => 113
  | 38 => 115
  | 39 => 118
  | _ => 0

def gap (b : Fin 40) : ℕ :=
  match b.val with
  | 0 => 3
  | 1 => 1
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 5 => 2
  | 6 => 3
  | 7 => 2
  | 8 => 2
  | 9 => 1
  | 10 => 4
  | 11 => 5
  | 12 => 1
  | 13 => 3
  | 14 => 4
  | 15 => 3
  | 16 => 3
  | 17 => 1
  | 18 => 3
  | 19 => 7
  | 20 => 2
  | 21 => 3
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 1
  | 26 => 4
  | 27 => 1
  | 28 => 4
  | 29 => 2
  | 30 => 1
  | 31 => 3
  | 32 => 3
  | 33 => 2
  | 34 => 6
  | 35 => 1
  | 36 => 5
  | 37 => 2
  | 38 => 3
  | 39 => 9
  | _ => 0

def d (b : Fin 40) : ℕ :=
  match b.val with
  | 0 => 11
  | 1 => 13
  | 2 => 13
  | 3 => 16
  | 4 => 19
  | 5 => 22
  | 6 => 23
  | 7 => 25
  | 8 => 26
  | 9 => 27
  | 10 => 27
  | 11 => 30
  | 12 => 34
  | 13 => 34
  | 14 => 36
  | 15 => 39
  | 16 => 41
  | 17 => 43
  | 18 => 43
  | 19 => 45
  | 20 => 51
  | 21 => 52
  | 22 => 54
  | 23 => 55
  | 24 => 56
  | 25 => 57
  | 26 => 57
  | 27 => 60
  | 28 => 60
  | 29 => 63
  | 30 => 64
  | 31 => 64
  | 32 => 66
  | 33 => 68
  | 34 => 69
  | 35 => 74
  | 36 => 74
  | 37 => 78
  | 38 => 79
  | 39 => 81
  | _ => 0

def Code.level : Code → ℕ
  | .inl j => j.val
  | .inr (n, b, a) => 118 * n + r b + a

def Code.anchor : Code → Bool
  | .inl _ => false
  | .inr (_, _, a) => decide (a = 0)

def Code.shift : Code → ℕ
  | .inl j => j.val + 4
  | .inr (n, b, a) => 78 * n + d b + (if a = 0 then 0 else a + 1)

def Code.p : Code → ℕ
  | .inl j => 9 - j.val
  | .inr (_, b, a) => gap b - a

def Code.valid : Code → Prop
  | .inl _ => True
  | .inr (_, b, a) => a ≤ gap b

instance (u : Code) : Decidable (Code.valid u) := by
  rcases u with i | ⟨n, b, a⟩ <;> simp only [Code.valid] <;> infer_instance

def offsetList : List ℕ := [0, 3, 4, 8, 12, 16, 18, 21, 23, 25, 26, 30, 35, 36, 39, 43, 46, 49, 50, 53, 60, 62, 65, 67, 69, 71, 72, 76, 77, 81, 83, 84, 87, 90, 92, 98, 99, 104, 106, 109]

def phase (e : ℕ) : Fin 40 :=
  let idx := (List.range 40).foldl (fun acc i => if List.getD offsetList i 999 ≤ e then i else acc) 0
  if h : idx < 40 then ⟨idx, h⟩ else ⟨0, by decide⟩

def periodicIndex (j s : ℕ) : ℕ × Fin 40 × ℕ :=
  let i := j - (9 + s)
  let b := phase (i % 118)
  (i / 118, b, i % 118 + 9 + s - r b)

def typeIndex (j m : ℕ) : Code :=
  if h : j < 10 ∧ 3 * 2 ^ j < m then .inl ⟨j, h.1⟩
  else .inr (periodicIndex j (if cut.a * 2 ^ j < cut.b * (m - 1) then 1 else 0))

end UnitDistance.Ihara.Nine
