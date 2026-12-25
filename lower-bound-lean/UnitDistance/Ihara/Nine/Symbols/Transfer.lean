module

public import UnitDistance.Ihara.Nine.Symbols.Frame
public import UnitDistance.Ihara.High.Symbols.Quadratic
public import UnitDistance.Ihara.High.CycleCore
public import UnitDistance.Ihara.Three.Reverse

@[expose] public section

namespace UnitDistance.Ihara.Nine.Symbols
open UnitDistance.BinaryTower GroupAugmentation Presentation
open Presentation.Cycling (Ext coeR)
open Presentation.Cycling.Reading (out out_single)
open Slope.Coordinates (ext_mul)
open High.Symbols (filtration scalar_term positive_part)
open Three (bracket seq constraints rev_level Space singleLetter)
noncomputable section

theorem map_iter {U V : Type} [Ring U] [Ring V] (f : U →+* V)
    {z₁ : ℕ → U} {z₂ : ℕ → V} (hf : ∀ i, f (z₁ i) = z₂ i) (v m : ℕ) :
    f (iter z₁ v m) = iter z₂ v m := by
  induction m generalizing v with
  | zero => change f (z₁ v ^ 2) = z₂ v ^ 2; rw [map_pow, hf]
  | succ m ih => change f (bracket (z₁ v) (iter z₁ (v - 1) m)) = bracket (z₂ v) (iter z₂ (v - 1) m); rw [bracket, bracket, map_sub, map_mul, map_mul, hf, ih]

theorem map_doubleValues {U V : Type} [Ring U] [Ring V] (f : U →+* V)
    {x : Fin 8 → U} {y : Fin 8 → V} (hf : ∀ i, f (x i) = y i) (n j : ℕ) (hj : j < 57) :
    f (doubleValues x n j) = doubleValues y n j := by
  have he (t : ℕ) : f (seq x n t) = seq y n t := hf _
  have hbr (u v : U) : f (bracket u v) = bracket (f u) (f v) := by
    simp only [bracket, map_sub, map_mul]
  let a0 := seq x n 0
  let a1 := seq x n 1
  let a2 := a0 ^ 2
  let a3 := a1 ^ 2
  let a4 := bracket a0 a1
  let a5 := bracket a0 a3
  let a6 := bracket a0 a4
  let a7 := a4 ^ 2
  let a8 := bracket a0 a5
  let a9 := bracket a0 a6
  let a10 := bracket a1 a5
  let a11 := bracket a0 a7
  let a12 := bracket a0 a8
  let a13 := bracket a0 a10
  let a14 := a5 ^ 2
  let a15 := bracket a0 a11
  let a16 := bracket a0 a13
  let a17 := bracket a1 a12
  let a18 := bracket a1 a13
  let a19 := bracket a0 a14
  let a20 := bracket a0 a16
  let a21 := bracket a0 a17
  let a22 := bracket a0 a18
  let a23 := bracket a1 a14
  let a24 := bracket a1 a15
  let a25 := bracket a1 a16
  let a26 := a7 ^ 2
  let a27 := a8 ^ 2
  let a28 := a9 ^ 2
  let a29 := a10 ^ 2
  let a30 := bracket a0 a19
  let a31 := bracket a0 a21
  let a32 := bracket a0 a22
  let a33 := bracket a0 a23
  let a34 := bracket a0 a24
  let a35 := bracket a0 a25
  let a36 := bracket a1 a19
  let a37 := bracket a1 a20
  let a38 := bracket a1 a21
  let a39 := bracket a1 a22
  let a40 := bracket a0 a26
  let a41 := bracket a0 a27
  let a42 := bracket a0 a29
  let a43 := bracket a0 a31
  let a44 := bracket a0 a32
  let a45 := bracket a0 a33
  let a46 := bracket a0 a34
  let a47 := bracket a0 a35
  let a48 := bracket a0 a36
  let a49 := bracket a0 a37
  let a50 := bracket a0 a38
  let a51 := bracket a0 a39
  let a52 := bracket a1 a26
  let a53 := bracket a1 a30
  let a54 := bracket a1 a32
  let a55 := bracket a1 a33
  let a56 := bracket a1 a37
  let b0 := seq y n 0
  let b1 := seq y n 1
  let b2 := b0 ^ 2
  let b3 := b1 ^ 2
  let b4 := bracket b0 b1
  let b5 := bracket b0 b3
  let b6 := bracket b0 b4
  let b7 := b4 ^ 2
  let b8 := bracket b0 b5
  let b9 := bracket b0 b6
  let b10 := bracket b1 b5
  let b11 := bracket b0 b7
  let b12 := bracket b0 b8
  let b13 := bracket b0 b10
  let b14 := b5 ^ 2
  let b15 := bracket b0 b11
  let b16 := bracket b0 b13
  let b17 := bracket b1 b12
  let b18 := bracket b1 b13
  let b19 := bracket b0 b14
  let b20 := bracket b0 b16
  let b21 := bracket b0 b17
  let b22 := bracket b0 b18
  let b23 := bracket b1 b14
  let b24 := bracket b1 b15
  let b25 := bracket b1 b16
  let b26 := b7 ^ 2
  let b27 := b8 ^ 2
  let b28 := b9 ^ 2
  let b29 := b10 ^ 2
  let b30 := bracket b0 b19
  let b31 := bracket b0 b21
  let b32 := bracket b0 b22
  let b33 := bracket b0 b23
  let b34 := bracket b0 b24
  let b35 := bracket b0 b25
  let b36 := bracket b1 b19
  let b37 := bracket b1 b20
  let b38 := bracket b1 b21
  let b39 := bracket b1 b22
  let b40 := bracket b0 b26
  let b41 := bracket b0 b27
  let b42 := bracket b0 b29
  let b43 := bracket b0 b31
  let b44 := bracket b0 b32
  let b45 := bracket b0 b33
  let b46 := bracket b0 b34
  let b47 := bracket b0 b35
  let b48 := bracket b0 b36
  let b49 := bracket b0 b37
  let b50 := bracket b0 b38
  let b51 := bracket b0 b39
  let b52 := bracket b1 b26
  let b53 := bracket b1 b30
  let b54 := bracket b1 b32
  let b55 := bracket b1 b33
  let b56 := bracket b1 b37
  have e0 : f a0 = b0 := he 0
  have e1 : f a1 = b1 := he 1
  have e2 : f a2 = b2 := by rw [show a2 = a0 ^ 2 from rfl, map_pow, e0]
  have e3 : f a3 = b3 := by rw [show a3 = a1 ^ 2 from rfl, map_pow, e1]
  have e4 : f a4 = b4 := by rw [show a4 = bracket a0 a1 from rfl, hbr, e0, e1]
  have e5 : f a5 = b5 := by rw [show a5 = bracket a0 a3 from rfl, hbr, e0, e3]
  have e6 : f a6 = b6 := by rw [show a6 = bracket a0 a4 from rfl, hbr, e0, e4]
  have e7 : f a7 = b7 := by rw [show a7 = a4 ^ 2 from rfl, map_pow, e4]
  have e8 : f a8 = b8 := by rw [show a8 = bracket a0 a5 from rfl, hbr, e0, e5]
  have e9 : f a9 = b9 := by rw [show a9 = bracket a0 a6 from rfl, hbr, e0, e6]
  have e10 : f a10 = b10 := by rw [show a10 = bracket a1 a5 from rfl, hbr, e1, e5]
  have e11 : f a11 = b11 := by rw [show a11 = bracket a0 a7 from rfl, hbr, e0, e7]
  have e12 : f a12 = b12 := by rw [show a12 = bracket a0 a8 from rfl, hbr, e0, e8]
  have e13 : f a13 = b13 := by rw [show a13 = bracket a0 a10 from rfl, hbr, e0, e10]
  have e14 : f a14 = b14 := by rw [show a14 = a5 ^ 2 from rfl, map_pow, e5]
  have e15 : f a15 = b15 := by rw [show a15 = bracket a0 a11 from rfl, hbr, e0, e11]
  have e16 : f a16 = b16 := by rw [show a16 = bracket a0 a13 from rfl, hbr, e0, e13]
  have e17 : f a17 = b17 := by rw [show a17 = bracket a1 a12 from rfl, hbr, e1, e12]
  have e18 : f a18 = b18 := by rw [show a18 = bracket a1 a13 from rfl, hbr, e1, e13]
  have e19 : f a19 = b19 := by rw [show a19 = bracket a0 a14 from rfl, hbr, e0, e14]
  have e20 : f a20 = b20 := by rw [show a20 = bracket a0 a16 from rfl, hbr, e0, e16]
  have e21 : f a21 = b21 := by rw [show a21 = bracket a0 a17 from rfl, hbr, e0, e17]
  have e22 : f a22 = b22 := by rw [show a22 = bracket a0 a18 from rfl, hbr, e0, e18]
  have e23 : f a23 = b23 := by rw [show a23 = bracket a1 a14 from rfl, hbr, e1, e14]
  have e24 : f a24 = b24 := by rw [show a24 = bracket a1 a15 from rfl, hbr, e1, e15]
  have e25 : f a25 = b25 := by rw [show a25 = bracket a1 a16 from rfl, hbr, e1, e16]
  have e26 : f a26 = b26 := by rw [show a26 = a7 ^ 2 from rfl, map_pow, e7]
  have e27 : f a27 = b27 := by rw [show a27 = a8 ^ 2 from rfl, map_pow, e8]
  have e28 : f a28 = b28 := by rw [show a28 = a9 ^ 2 from rfl, map_pow, e9]
  have e29 : f a29 = b29 := by rw [show a29 = a10 ^ 2 from rfl, map_pow, e10]
  have e30 : f a30 = b30 := by rw [show a30 = bracket a0 a19 from rfl, hbr, e0, e19]
  have e31 : f a31 = b31 := by rw [show a31 = bracket a0 a21 from rfl, hbr, e0, e21]
  have e32 : f a32 = b32 := by rw [show a32 = bracket a0 a22 from rfl, hbr, e0, e22]
  have e33 : f a33 = b33 := by rw [show a33 = bracket a0 a23 from rfl, hbr, e0, e23]
  have e34 : f a34 = b34 := by rw [show a34 = bracket a0 a24 from rfl, hbr, e0, e24]
  have e35 : f a35 = b35 := by rw [show a35 = bracket a0 a25 from rfl, hbr, e0, e25]
  have e36 : f a36 = b36 := by rw [show a36 = bracket a1 a19 from rfl, hbr, e1, e19]
  have e37 : f a37 = b37 := by rw [show a37 = bracket a1 a20 from rfl, hbr, e1, e20]
  have e38 : f a38 = b38 := by rw [show a38 = bracket a1 a21 from rfl, hbr, e1, e21]
  have e39 : f a39 = b39 := by rw [show a39 = bracket a1 a22 from rfl, hbr, e1, e22]
  have e40 : f a40 = b40 := by rw [show a40 = bracket a0 a26 from rfl, hbr, e0, e26]
  have e41 : f a41 = b41 := by rw [show a41 = bracket a0 a27 from rfl, hbr, e0, e27]
  have e42 : f a42 = b42 := by rw [show a42 = bracket a0 a29 from rfl, hbr, e0, e29]
  have e43 : f a43 = b43 := by rw [show a43 = bracket a0 a31 from rfl, hbr, e0, e31]
  have e44 : f a44 = b44 := by rw [show a44 = bracket a0 a32 from rfl, hbr, e0, e32]
  have e45 : f a45 = b45 := by rw [show a45 = bracket a0 a33 from rfl, hbr, e0, e33]
  have e46 : f a46 = b46 := by rw [show a46 = bracket a0 a34 from rfl, hbr, e0, e34]
  have e47 : f a47 = b47 := by rw [show a47 = bracket a0 a35 from rfl, hbr, e0, e35]
  have e48 : f a48 = b48 := by rw [show a48 = bracket a0 a36 from rfl, hbr, e0, e36]
  have e49 : f a49 = b49 := by rw [show a49 = bracket a0 a37 from rfl, hbr, e0, e37]
  have e50 : f a50 = b50 := by rw [show a50 = bracket a0 a38 from rfl, hbr, e0, e38]
  have e51 : f a51 = b51 := by rw [show a51 = bracket a0 a39 from rfl, hbr, e0, e39]
  have e52 : f a52 = b52 := by rw [show a52 = bracket a1 a26 from rfl, hbr, e1, e26]
  have e53 : f a53 = b53 := by rw [show a53 = bracket a1 a30 from rfl, hbr, e1, e30]
  have e54 : f a54 = b54 := by rw [show a54 = bracket a1 a32 from rfl, hbr, e1, e32]
  have e55 : f a55 = b55 := by rw [show a55 = bracket a1 a33 from rfl, hbr, e1, e33]
  have e56 : f a56 = b56 := by rw [show a56 = bracket a1 a37 from rfl, hbr, e1, e37]
  interval_cases j
  · change f a0 = b0; exact e0
  · change f a1 = b1; exact e1
  · change f a2 = b2; exact e2
  · change f a3 = b3; exact e3
  · change f a4 = b4; exact e4
  · change f a5 = b5; exact e5
  · change f a6 = b6; exact e6
  · change f a7 = b7; exact e7
  · change f a8 = b8; exact e8
  · change f a9 = b9; exact e9
  · change f a10 = b10; exact e10
  · change f a11 = b11; exact e11
  · change f a12 = b12; exact e12
  · change f a13 = b13; exact e13
  · change f a14 = b14; exact e14
  · change f a15 = b15; exact e15
  · change f a16 = b16; exact e16
  · change f a17 = b17; exact e17
  · change f a18 = b18; exact e18
  · change f a19 = b19; exact e19
  · change f a20 = b20; exact e20
  · change f a21 = b21; exact e21
  · change f a22 = b22; exact e22
  · change f a23 = b23; exact e23
  · change f a24 = b24; exact e24
  · change f a25 = b25; exact e25
  · change f a26 = b26; exact e26
  · change f a27 = b27; exact e27
  · change f a28 = b28; exact e28
  · change f a29 = b29; exact e29
  · change f a30 = b30; exact e30
  · change f a31 = b31; exact e31
  · change f a32 = b32; exact e32
  · change f a33 = b33; exact e33
  · change f a34 = b34; exact e34
  · change f a35 = b35; exact e35
  · change f a36 = b36; exact e36
  · change f a37 = b37; exact e37
  · change f a38 = b38; exact e38
  · change f a39 = b39; exact e39
  · change f a40 = b40; exact e40
  · change f a41 = b41; exact e41
  · change f a42 = b42; exact e42
  · change f a43 = b43; exact e43
  · change f a44 = b44; exact e44
  · change f a45 = b45; exact e45
  · change f a46 = b46; exact e46
  · change f a47 = b47; exact e47
  · change f a48 = b48; exact e48
  · change f a49 = b49; exact e49
  · change f a50 = b50; exact e50
  · change f a51 = b51; exact e51
  · change f a52 = b52; exact e52
  · change f a53 = b53; exact e53
  · change f a54 = b54; exact e54
  · change f a55 = b55; exact e55
  · change f a56 = b56; exact e56

theorem map_sideValues {U V : Type} [Ring U] [Ring V] (f : U →+* V)
    {x : Fin 8 → U} {y : Fin 8 → V} (hf : ∀ i, f (x i) = y i) (n j : ℕ) (hj : j < 37) :
    f (sideValues x n j) = sideValues y n j := by
  have he (t : ℕ) : f (seq x n t) = seq y n t := hf _
  have hit (v m : ℕ) : f (iter (seq x n) v m) = iter (seq y n) v m := map_iter f he v m
  have hbr (u v : U) : f (bracket u v) = bracket (f u) (f v) := by
    simp only [bracket, map_sub, map_mul]
  let a0 := seq x n 1
  let a1 := iter (seq x n) 7 0
  let a2 := a0 ^ 2
  let a3 := bracket a0 a1
  let a4 := bracket a0 a3
  let a5 := a4 ^ 2
  let a6 := iter (seq x n) 7 1
  let a7 := bracket a0 a6
  let a8 := bracket a0 a7
  let a9 := bracket a1 a7
  let a10 := bracket a0 a9
  let a11 := bracket a0 a10
  let a12 := bracket a0 a11
  let a13 := iter (seq x n) 7 2
  let a14 := bracket a0 a13
  let a15 := bracket a0 a14
  let a16 := bracket a1 a14
  let a17 := bracket a0 a16
  let a18 := bracket a6 a14
  let a19 := bracket a0 a17
  let a20 := bracket a0 a18
  let a21 := iter (seq x n) 7 3
  let a22 := bracket a0 a21
  let a23 := bracket a0 a22
  let a24 := bracket a1 a22
  let a25 := bracket a0 a24
  let a26 := bracket a6 a22
  let a27 := iter (seq x n) 7 4
  let a28 := bracket a0 a27
  let a29 := bracket a0 a28
  let a30 := bracket a1 a28
  let a31 := iter (seq x n) 7 5
  let a32 := bracket a0 a31
  let a33 := bracket a0 a32
  let a34 := iter (seq x n) 7 6
  let a35 := bracket a0 a34
  let a36 := iter (seq x n) 7 7
  let b0 := seq y n 1
  let b1 := iter (seq y n) 7 0
  let b2 := b0 ^ 2
  let b3 := bracket b0 b1
  let b4 := bracket b0 b3
  let b5 := b4 ^ 2
  let b6 := iter (seq y n) 7 1
  let b7 := bracket b0 b6
  let b8 := bracket b0 b7
  let b9 := bracket b1 b7
  let b10 := bracket b0 b9
  let b11 := bracket b0 b10
  let b12 := bracket b0 b11
  let b13 := iter (seq y n) 7 2
  let b14 := bracket b0 b13
  let b15 := bracket b0 b14
  let b16 := bracket b1 b14
  let b17 := bracket b0 b16
  let b18 := bracket b6 b14
  let b19 := bracket b0 b17
  let b20 := bracket b0 b18
  let b21 := iter (seq y n) 7 3
  let b22 := bracket b0 b21
  let b23 := bracket b0 b22
  let b24 := bracket b1 b22
  let b25 := bracket b0 b24
  let b26 := bracket b6 b22
  let b27 := iter (seq y n) 7 4
  let b28 := bracket b0 b27
  let b29 := bracket b0 b28
  let b30 := bracket b1 b28
  let b31 := iter (seq y n) 7 5
  let b32 := bracket b0 b31
  let b33 := bracket b0 b32
  let b34 := iter (seq y n) 7 6
  let b35 := bracket b0 b34
  let b36 := iter (seq y n) 7 7
  have e0 : f a0 = b0 := he 1
  have e1 : f a1 = b1 := hit 7 0
  have e2 : f a2 = b2 := by rw [show a2 = a0 ^ 2 from rfl, map_pow, e0]
  have e3 : f a3 = b3 := by rw [show a3 = bracket a0 a1 from rfl, hbr, e0, e1]
  have e4 : f a4 = b4 := by rw [show a4 = bracket a0 a3 from rfl, hbr, e0, e3]
  have e5 : f a5 = b5 := by rw [show a5 = a4 ^ 2 from rfl, map_pow, e4]
  have e6 : f a6 = b6 := hit 7 1
  have e7 : f a7 = b7 := by rw [show a7 = bracket a0 a6 from rfl, hbr, e0, e6]
  have e8 : f a8 = b8 := by rw [show a8 = bracket a0 a7 from rfl, hbr, e0, e7]
  have e9 : f a9 = b9 := by rw [show a9 = bracket a1 a7 from rfl, hbr, e1, e7]
  have e10 : f a10 = b10 := by rw [show a10 = bracket a0 a9 from rfl, hbr, e0, e9]
  have e11 : f a11 = b11 := by rw [show a11 = bracket a0 a10 from rfl, hbr, e0, e10]
  have e12 : f a12 = b12 := by rw [show a12 = bracket a0 a11 from rfl, hbr, e0, e11]
  have e13 : f a13 = b13 := hit 7 2
  have e14 : f a14 = b14 := by rw [show a14 = bracket a0 a13 from rfl, hbr, e0, e13]
  have e15 : f a15 = b15 := by rw [show a15 = bracket a0 a14 from rfl, hbr, e0, e14]
  have e16 : f a16 = b16 := by rw [show a16 = bracket a1 a14 from rfl, hbr, e1, e14]
  have e17 : f a17 = b17 := by rw [show a17 = bracket a0 a16 from rfl, hbr, e0, e16]
  have e18 : f a18 = b18 := by rw [show a18 = bracket a6 a14 from rfl, hbr, e6, e14]
  have e19 : f a19 = b19 := by rw [show a19 = bracket a0 a17 from rfl, hbr, e0, e17]
  have e20 : f a20 = b20 := by rw [show a20 = bracket a0 a18 from rfl, hbr, e0, e18]
  have e21 : f a21 = b21 := hit 7 3
  have e22 : f a22 = b22 := by rw [show a22 = bracket a0 a21 from rfl, hbr, e0, e21]
  have e23 : f a23 = b23 := by rw [show a23 = bracket a0 a22 from rfl, hbr, e0, e22]
  have e24 : f a24 = b24 := by rw [show a24 = bracket a1 a22 from rfl, hbr, e1, e22]
  have e25 : f a25 = b25 := by rw [show a25 = bracket a0 a24 from rfl, hbr, e0, e24]
  have e26 : f a26 = b26 := by rw [show a26 = bracket a6 a22 from rfl, hbr, e6, e22]
  have e27 : f a27 = b27 := hit 7 4
  have e28 : f a28 = b28 := by rw [show a28 = bracket a0 a27 from rfl, hbr, e0, e27]
  have e29 : f a29 = b29 := by rw [show a29 = bracket a0 a28 from rfl, hbr, e0, e28]
  have e30 : f a30 = b30 := by rw [show a30 = bracket a1 a28 from rfl, hbr, e1, e28]
  have e31 : f a31 = b31 := hit 7 5
  have e32 : f a32 = b32 := by rw [show a32 = bracket a0 a31 from rfl, hbr, e0, e31]
  have e33 : f a33 = b33 := by rw [show a33 = bracket a0 a32 from rfl, hbr, e0, e32]
  have e34 : f a34 = b34 := hit 7 6
  have e35 : f a35 = b35 := by rw [show a35 = bracket a0 a34 from rfl, hbr, e0, e34]
  have e36 : f a36 = b36 := hit 7 7
  interval_cases j
  · change f a0 = b0; exact e0
  · change f a1 = b1; exact e1
  · change f a2 = b2; exact e2
  · change f a3 = b3; exact e3
  · change f a4 = b4; exact e4
  · change f a5 = b5; exact e5
  · change f a6 = b6; exact e6
  · change f a7 = b7; exact e7
  · change f a8 = b8; exact e8
  · change f a9 = b9; exact e9
  · change f a10 = b10; exact e10
  · change f a11 = b11; exact e11
  · change f a12 = b12; exact e12
  · change f a13 = b13; exact e13
  · change f a14 = b14; exact e14
  · change f a15 = b15; exact e15
  · change f a16 = b16; exact e16
  · change f a17 = b17; exact e17
  · change f a18 = b18; exact e18
  · change f a19 = b19; exact e19
  · change f a20 = b20; exact e20
  · change f a21 = b21; exact e21
  · change f a22 = b22; exact e22
  · change f a23 = b23; exact e23
  · change f a24 = b24; exact e24
  · change f a25 = b25; exact e25
  · change f a26 = b26; exact e26
  · change f a27 = b27; exact e27
  · change f a28 = b28; exact e28
  · change f a29 = b29; exact e29
  · change f a30 = b30; exact e30
  · change f a31 = b31; exact e31
  · change f a32 = b32; exact e32
  · change f a33 = b33; exact e33
  · change f a34 = b34; exact e34
  · change f a35 = b35; exact e35
  · change f a36 = b36; exact e36

variable {K P : Type} [Field K] [Algebra k K] [Group P]
    {B : Set (Free (Fin 8))} {n : ℕ}

theorem DoubleReadings.extend (K : Type) [Field K] [Algebra k K]
    (h : DoubleReadings B n) (i : ℕ) (hi : i < 57) :
    ∃ l : Ext K (AlgebraOf B) →ₗ[K] K,
      filtration K B (doubleDeg i + 1) ≤ LinearMap.ker l ∧
      ∀ j < 57, l (doubleValues (coeR K _ ∘ gen B) n j) = if i = j then 1 else 0 := by
  obtain ⟨l, hiB, hd, ht⟩ := h i hi
  obtain ⟨f, hf⟩ := descend_linear B l hiB
  refine ⟨out K f, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    change a ∈ level (gen B) (doubleDeg i + 1) at ha
    rw [gen, ← map_level] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    change out K f (coeR K _ (project B b)) = 0
    rw [out_single, hf, LinearMap.mem_ker.mp (hd hb), map_zero]
  intro j hj
  have hq := map_doubleValues (project B).toRingHom (x := X) (y := gen B) (fun _ => rfl) n j hj
  have he := map_doubleValues (coeR K _).toRingHom (x := gen B) (y := coeR K _ ∘ gen B) (fun _ => rfl) n j hj
  change project B (doubleValues X n j) = _ at hq
  change coeR K _ (doubleValues (gen B) n j) = _ at he
  rw [← he, ← hq, out_single, hf, ht j hj]
  split <;> simp

theorem SideReadings.extend (K : Type) [Field K] [Algebra k K]
    (h : SideReadings B n) (i : ℕ) (hi : i < 37) :
    ∃ l : Ext K (AlgebraOf B) →ₗ[K] K,
      filtration K B (sideDeg i + 1) ≤ LinearMap.ker l ∧
      ∀ j < 37, l (sideValues (coeR K _ ∘ gen B) n j) = if i = j then 1 else 0 := by
  obtain ⟨l, hiB, hd, ht⟩ := h i hi
  obtain ⟨f, hf⟩ := descend_linear B l hiB
  refine ⟨out K f, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    change a ∈ level (gen B) (sideDeg i + 1) at ha
    rw [gen, ← map_level] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    change out K f (coeR K _ (project B b)) = 0
    rw [out_single, hf, LinearMap.mem_ker.mp (hd hb), map_zero]
  intro j hj
  have hq := map_sideValues (project B).toRingHom (x := X) (y := gen B) (fun _ => rfl) n j hj
  have he := map_sideValues (coeR K _).toRingHom (x := gen B) (y := coeR K _ ∘ gen B) (fun _ => rfl) n j hj
  change project B (sideValues X n j) = _ at hq
  change coeR K _ (sideValues (gen B) n j) = _ at he
  rw [← he, ← hq, out_single, hf, ht j hj]
  split <;> simp

variable [CharP K 2]

theorem DoubleReadings.dual (h : DoubleReadings B n)
    (hb : B ⊆ ↑(level (X : Fin 8 → Free (Fin 8)) 3))
    (hp : IsPGroup 2 P) (x : Fin 8 → A K P)
    (v : A K P →ₐ[K] Ext K (AlgebraOf B)) (hv : ∀ i, v (x i) = coeR K _ (gen B i)) :
    DoubleDual x n := by
  obtain ⟨ε, hε⟩ := scalar_term K hb
  have hd (g : P) : v (delta K g) - 1 ∈ filtration K B 1 := by
    have he : ε (v (delta K g)) = 1 :=
      Cycling.test_group ε (v.toMonoidHom.comp (MonoidAlgebra.of K P)) hp g
    simpa only [he, one_smul] using positive_part ε hε (v (delta K g))
  intro i hi
  have hf {a : A K P} (ha : a ∈ power K P (doubleDeg i + 1)) :
      v a ∈ filtration K B (doubleDeg i + 1) :=
    Cycling.Cubic.filtered (filtration K B)
      (fun _ _ _ ha hb => ext_mul _ (weights (gen B) (fun _ => 0)) ha hb)
      v hd (doubleDeg i) ha
  obtain ⟨l, hl, ht⟩ := h.extend K i hi
  refine ⟨l.comp v.toLinearMap, fun _ ha => hl (hf ha), ?_⟩
  intro j hj
  have he := map_doubleValues v.toRingHom (x := x) (y := coeR K _ ∘ gen B) hv n j hj
  change l (v.toRingHom (doubleValues x n j)) = _
  rw [he, ht j hj]

theorem SideReadings.dual (h : SideReadings B n)
    (hb : B ⊆ ↑(level (X : Fin 8 → Free (Fin 8)) 3))
    (hp : IsPGroup 2 P) (x : Fin 8 → A K P)
    (v : A K P →ₐ[K] Ext K (AlgebraOf B)) (hv : ∀ i, v (x i) = coeR K _ (gen B i)) :
    SideDual x n := by
  obtain ⟨ε, hε⟩ := scalar_term K hb
  have hd (g : P) : v (delta K g) - 1 ∈ filtration K B 1 := by
    have he : ε (v (delta K g)) = 1 :=
      Cycling.test_group ε (v.toMonoidHom.comp (MonoidAlgebra.of K P)) hp g
    simpa only [he, one_smul] using positive_part ε hε (v (delta K g))
  intro i hi
  have hf {a : A K P} (ha : a ∈ power K P (sideDeg i + 1)) :
      v a ∈ filtration K B (sideDeg i + 1) :=
    Cycling.Cubic.filtered (filtration K B)
      (fun _ _ _ ha hb => ext_mul _ (weights (gen B) (fun _ => 0)) ha hb)
      v hd (sideDeg i) ha
  obtain ⟨l, hl, ht⟩ := h.extend K i hi
  refine ⟨l.comp v.toLinearMap, fun _ ha => hl (hf ha), ?_⟩
  intro j hj
  have he := map_sideValues v.toRingHom (x := x) (y := coeR K _ ∘ gen B) hv n j hj
  change l (v.toRingHom (sideValues x n j)) = _
  rw [he, ht j hj]

theorem adapted_double_of_readings [Finite P] {C : High.Cut} {N r : ℕ}
    (h : DoubleReadings (constraints 6 C N (2 ^ r)) n) (hp : IsPGroup 2 P) (hn : 2 ≤ N)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 C N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 C N r i) :
    ∃ T : Delays.Frame (power K P), AdaptedDouble T (seq x n 0) (seq x n 1) := by
  have hb : constraints 6 C N (2 ^ r) ⊆ ↑(level (X : Fin 8 → Free (Fin 8)) 3) := by
    rintro _ ⟨p, hp, rfl⟩
    exact rev_level (High.Cycling.all_three 6 C (2 ^ r) hn hp)
  exact complete_double hp (independent_double hx (h.dual hb hp x v hv))

theorem adapted_side_of_readings [Finite P] {C : High.Cut} {N r : ℕ}
    (h : SideReadings (constraints 6 C N (2 ^ r)) n) (hp : IsPGroup 2 P) (hn : 2 ≤ N)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 C N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 C N r i) :
    ∃ T : Delays.Frame (power K P), AdaptedSide T (seq x n 1) (seq x n) 7 := by
  have hb : constraints 6 C N (2 ^ r) ⊆ ↑(level (X : Fin 8 → Free (Fin 8)) 3) := by
    rintro _ ⟨p, hp, rfl⟩
    exact rev_level (High.Cycling.all_three 6 C (2 ^ r) hn hp)
  exact complete_side hp (independent_side hx (h.dual hb hp x v hv))

end
end UnitDistance.Ihara.Nine.Symbols
