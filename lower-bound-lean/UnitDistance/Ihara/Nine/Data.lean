module

public import UnitDistance.Ihara.Three.Flags
public import UnitDistance.Ihara.Delays.Frame

@[expose] public section

namespace UnitDistance.Ihara.Nine
open Three
noncomputable section

def cut : High.Cut := ⟨996147558720317718900191298804118484, 332306998946228968225951765070086143, by decide +kernel, by decide +kernel, by decide +kernel⟩

def gaps : List Nat := [3, 1, 4, 4, 4, 2, 3, 2, 2, 1, 4, 5, 1, 3, 4, 3, 3, 1, 3, 7, 2, 3, 2, 2, 2, 1, 4, 1, 4, 2, 1, 3, 3, 2, 6, 1, 5, 2, 3, 9]

def doubleCount : Nat := 57

def doubleDegList : List Nat := [1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]

def doubleDeg (i : Nat) : Nat := doubleDegList.getD i 0

def sideCountList : List Nat := [6, 13, 21, 27, 31, 34, 36, 37]

def sideCount (v : Nat) : Nat := sideCountList.getD (min v 7) 37

def sideDegList : List Nat := [1, 2, 2, 3, 4, 8, 3, 4, 5, 6, 7, 8, 9, 4, 5, 6, 7, 8, 8, 9, 9, 5, 6, 7, 8, 9, 9, 6, 7, 8, 9, 7, 8, 9, 8, 9, 9]

def sideDeg (i : Nat) : Nat := sideDegList.getD i 0

variable {K B : Type} [Field K] [Ring B] [Algebra K B]

def iter (z : Nat → B) (v : Nat) : Nat → B
  | 0 => z v ^ 2
  | m + 1 => bracket (z v) (iter z (v - 1) m)

def doubleSlot (a b : B) (i : Nat) : B :=
  let d0 := a
  let d1 := b
  let d2 := d0 ^ 2
  let d3 := d1 ^ 2
  let d4 := bracket d0 d1
  let d5 := bracket d0 d3
  let d6 := bracket d0 d4
  let d7 := d4 ^ 2
  let d8 := bracket d0 d5
  let d9 := bracket d0 d6
  let d10 := bracket d1 d5
  let d11 := bracket d0 d7
  let d12 := bracket d0 d8
  let d13 := bracket d0 d10
  let d14 := d5 ^ 2
  let d15 := bracket d0 d11
  let d16 := bracket d0 d13
  let d17 := bracket d1 d12
  let d18 := bracket d1 d13
  let d19 := bracket d0 d14
  let d20 := bracket d0 d16
  let d21 := bracket d0 d17
  let d22 := bracket d0 d18
  let d23 := bracket d1 d14
  let d24 := bracket d1 d15
  let d25 := bracket d1 d16
  let d26 := d7 ^ 2
  let d27 := d8 ^ 2
  let d28 := d9 ^ 2
  let d29 := d10 ^ 2
  let d30 := bracket d0 d19
  let d31 := bracket d0 d21
  let d32 := bracket d0 d22
  let d33 := bracket d0 d23
  let d34 := bracket d0 d24
  let d35 := bracket d0 d25
  let d36 := bracket d1 d19
  let d37 := bracket d1 d20
  let d38 := bracket d1 d21
  let d39 := bracket d1 d22
  let d40 := bracket d0 d26
  let d41 := bracket d0 d27
  let d42 := bracket d0 d29
  let d43 := bracket d0 d31
  let d44 := bracket d0 d32
  let d45 := bracket d0 d33
  let d46 := bracket d0 d34
  let d47 := bracket d0 d35
  let d48 := bracket d0 d36
  let d49 := bracket d0 d37
  let d50 := bracket d0 d38
  let d51 := bracket d0 d39
  let d52 := bracket d1 d26
  let d53 := bracket d1 d30
  let d54 := bracket d1 d32
  let d55 := bracket d1 d33
  let d56 := bracket d1 d37
  match i with
  | 0 => d0
  | 1 => d1
  | 2 => d2
  | 3 => d3
  | 4 => d4
  | 5 => d5
  | 6 => d6
  | 7 => d7
  | 8 => d8
  | 9 => d9
  | 10 => d10
  | 11 => d11
  | 12 => d12
  | 13 => d13
  | 14 => d14
  | 15 => d15
  | 16 => d16
  | 17 => d17
  | 18 => d18
  | 19 => d19
  | 20 => d20
  | 21 => d21
  | 22 => d22
  | 23 => d23
  | 24 => d24
  | 25 => d25
  | 26 => d26
  | 27 => d27
  | 28 => d28
  | 29 => d29
  | 30 => d30
  | 31 => d31
  | 32 => d32
  | 33 => d33
  | 34 => d34
  | 35 => d35
  | 36 => d36
  | 37 => d37
  | 38 => d38
  | 39 => d39
  | 40 => d40
  | 41 => d41
  | 42 => d42
  | 43 => d43
  | 44 => d44
  | 45 => d45
  | 46 => d46
  | 47 => d47
  | 48 => d48
  | 49 => d49
  | 50 => d50
  | 51 => d51
  | 52 => d52
  | 53 => d53
  | 54 => d54
  | 55 => d55
  | 56 => d56
  | _ => 0

def sideSlot (b : B) (z : Nat → B) (v : Nat) (i : Nat) : B :=
  let s0 := b
  let s1 := iter z v 0
  let s2 := s0 ^ 2
  let s3 := bracket s0 s1
  let s4 := bracket s0 s3
  let s5 := s4 ^ 2
  let s6 := iter z v 1
  let s7 := bracket s0 s6
  let s8 := bracket s0 s7
  let s9 := bracket s1 s7
  let s10 := bracket s0 s9
  let s11 := bracket s0 s10
  let s12 := bracket s0 s11
  let s13 := iter z v 2
  let s14 := bracket s0 s13
  let s15 := bracket s0 s14
  let s16 := bracket s1 s14
  let s17 := bracket s0 s16
  let s18 := bracket s6 s14
  let s19 := bracket s0 s17
  let s20 := bracket s0 s18
  let s21 := iter z v 3
  let s22 := bracket s0 s21
  let s23 := bracket s0 s22
  let s24 := bracket s1 s22
  let s25 := bracket s0 s24
  let s26 := bracket s6 s22
  let s27 := iter z v 4
  let s28 := bracket s0 s27
  let s29 := bracket s0 s28
  let s30 := bracket s1 s28
  let s31 := iter z v 5
  let s32 := bracket s0 s31
  let s33 := bracket s0 s32
  let s34 := iter z v 6
  let s35 := bracket s0 s34
  let s36 := iter z v 7
  match i with
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5
  | 6 => s6
  | 7 => s7
  | 8 => s8
  | 9 => s9
  | 10 => s10
  | 11 => s11
  | 12 => s12
  | 13 => s13
  | 14 => s14
  | 15 => s15
  | 16 => s16
  | 17 => s17
  | 18 => s18
  | 19 => s19
  | 20 => s20
  | 21 => s21
  | 22 => s22
  | 23 => s23
  | 24 => s24
  | 25 => s25
  | 26 => s26
  | 27 => s27
  | 28 => s28
  | 29 => s29
  | 30 => s30
  | 31 => s31
  | 32 => s32
  | 33 => s33
  | 34 => s34
  | 35 => s35
  | 36 => s36
  | _ => 0

structure AdaptedDouble {F : Flag K B} (T : Delays.Frame F) (a b : B) : Prop where
  mem : ∀ i < 57, i ∈ T.S
  weight : ∀ i < 57, T.w i = doubleDeg i
  fixed : ∀ i < 57, T.y i = doubleSlot a b i

structure AdaptedSide {F : Flag K B} (T : Delays.Frame F) (b : B) (z : Nat → B) (v : Nat) : Prop where
  mem : ∀ i < 37, i ∈ T.S
  weight : ∀ i < 37, T.w i = sideDeg i
  fixed : ∀ i < 37, T.y i = sideSlot b z v i

def side (F : Flag K B) (z : Nat → B) (v : Nat) : Flag K B :=
  ⨆ m ≤ min v 7, ideal F (m + 2) (iter z v m)

def chain (F : Flag K B) (z : Nat → B) (v : Nat) : Nat → Flag K B
  | 0 => F
  | 1 => ideal F 1 (z v)
  | q + 2 => right F (chain F z (v + 1) (q + 1) ⊔ side F z v) 1 (z v)

def initial (z : Nat → B) (v m : Nat) := iter z v m * initialP z (v + 1)

end
end UnitDistance.Ihara.Nine
