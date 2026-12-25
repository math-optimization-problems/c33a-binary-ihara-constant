module

public import UnitDistance.Ihara.Nine.Symbols.Interface
public import UnitDistance.Ihara.Symbols.Completion
public import UnitDistance.BinaryTower.DirectJetLaw
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace UnitDistance.Ihara.Nine.Symbols
open UnitDistance.BinaryTower GroupAugmentation
open Three (bracket seq)
open UnitDistance.Ihara.Symbols
  (Initial block primitive tangent square_direction bracket_mem)
noncomputable section

abbrev doubleValues {B : Type} [Ring B] (x : Fin 8 → B) (n : ℕ) :=
  doubleSlot (seq x n 0) (seq x n 1)

abbrev sideValues {B : Type} [Ring B] (x : Fin 8 → B) (n : ℕ) :=
  sideSlot (seq x n 1) (seq x n) 7

theorem doubleDeg_pos : ∀ i ∈ List.range 57, 0 < doubleDeg i := by decide +kernel
theorem sideDeg_pos : ∀ i ∈ List.range 37, 0 < sideDeg i := by decide +kernel

variable {K P : Type} [Field K] [Group P] [Algebra (ZMod 2) K]

private theorem primitive_sq {z : A K P} {m : ℕ} (hz : z ∈ primitive K P m) :
    z ^ 2 ∈ primitive K P (m + m) := by
  rw [pow_two]
  exact square_direction (n := m) hz

private theorem primitive_br {y z : A K P} {m l : ℕ}
    (hy : y ∈ primitive K P m) (hz : z ∈ primitive K P l) :
    bracket y z ∈ primitive K P (m + l) := bracket_mem (m := m) (n := l) hy hz

theorem primitive_double {a b : A K P} (ha : a ∈ power K P 1) (hb : b ∈ power K P 1)
    (i : ℕ) (hi : i < 57) : doubleSlot a b i ∈ primitive K P (doubleDeg i) := by
  have d0 : a ∈ primitive K P 1 := tangent ha
  have d1 : b ∈ primitive K P 1 := tangent hb
  have d2 := primitive_sq d0
  have d3 := primitive_sq d1
  have d4 := primitive_br d0 d1
  have d5 := primitive_br d0 d3
  have d6 := primitive_br d0 d4
  have d7 := primitive_sq d4
  have d8 := primitive_br d0 d5
  have d9 := primitive_br d0 d6
  have d10 := primitive_br d1 d5
  have d11 := primitive_br d0 d7
  have d12 := primitive_br d0 d8
  have d13 := primitive_br d0 d10
  have d14 := primitive_sq d5
  have d15 := primitive_br d0 d11
  have d16 := primitive_br d0 d13
  have d17 := primitive_br d1 d12
  have d18 := primitive_br d1 d13
  have d19 := primitive_br d0 d14
  have d20 := primitive_br d0 d16
  have d21 := primitive_br d0 d17
  have d22 := primitive_br d0 d18
  have d23 := primitive_br d1 d14
  have d24 := primitive_br d1 d15
  have d25 := primitive_br d1 d16
  have d26 := primitive_sq d7
  have d27 := primitive_sq d8
  have d28 := primitive_sq d9
  have d29 := primitive_sq d10
  have d30 := primitive_br d0 d19
  have d31 := primitive_br d0 d21
  have d32 := primitive_br d0 d22
  have d33 := primitive_br d0 d23
  have d34 := primitive_br d0 d24
  have d35 := primitive_br d0 d25
  have d36 := primitive_br d1 d19
  have d37 := primitive_br d1 d20
  have d38 := primitive_br d1 d21
  have d39 := primitive_br d1 d22
  have d40 := primitive_br d0 d26
  have d41 := primitive_br d0 d27
  have d42 := primitive_br d0 d29
  have d43 := primitive_br d0 d31
  have d44 := primitive_br d0 d32
  have d45 := primitive_br d0 d33
  have d46 := primitive_br d0 d34
  have d47 := primitive_br d0 d35
  have d48 := primitive_br d0 d36
  have d49 := primitive_br d0 d37
  have d50 := primitive_br d0 d38
  have d51 := primitive_br d0 d39
  have d52 := primitive_br d1 d26
  have d53 := primitive_br d1 d30
  have d54 := primitive_br d1 d32
  have d55 := primitive_br d1 d33
  have d56 := primitive_br d1 d37
  interval_cases i
  · exact d0
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact d6
  · exact d7
  · exact d8
  · exact d9
  · exact d10
  · exact d11
  · exact d12
  · exact d13
  · exact d14
  · exact d15
  · exact d16
  · exact d17
  · exact d18
  · exact d19
  · exact d20
  · exact d21
  · exact d22
  · exact d23
  · exact d24
  · exact d25
  · exact d26
  · exact d27
  · exact d28
  · exact d29
  · exact d30
  · exact d31
  · exact d32
  · exact d33
  · exact d34
  · exact d35
  · exact d36
  · exact d37
  · exact d38
  · exact d39
  · exact d40
  · exact d41
  · exact d42
  · exact d43
  · exact d44
  · exact d45
  · exact d46
  · exact d47
  · exact d48
  · exact d49
  · exact d50
  · exact d51
  · exact d52
  · exact d53
  · exact d54
  · exact d55
  · exact d56

theorem primitive_iter {z : ℕ → A K P} (hz : ∀ u, z u ∈ power K P 1) (v m : ℕ) :
    iter z v m ∈ primitive K P (m + 2) := by
  induction m generalizing v with
  | zero =>
    change z v ^ 2 ∈ primitive K P (1 + 1)
    exact primitive_sq (tangent (hz v))
  | succ m ih =>
    have h := primitive_br (tangent (hz v)) (ih (v - 1))
    rw [show 1 + (m + 2) = m + 1 + 2 by omega] at h
    exact h

theorem primitive_side {b : A K P} {z : ℕ → A K P} (hb : b ∈ power K P 1)
    (hz : ∀ u, z u ∈ power K P 1) (v i : ℕ) (hi : i < 37) :
    sideSlot b z v i ∈ primitive K P (sideDeg i) := by
  have s0 : b ∈ primitive K P 1 := tangent hb
  have s1 := primitive_iter hz v 0
  have s2 := primitive_sq s0
  have s3 := primitive_br s0 s1
  have s4 := primitive_br s0 s3
  have s5 := primitive_sq s4
  have s6 := primitive_iter hz v 1
  have s7 := primitive_br s0 s6
  have s8 := primitive_br s0 s7
  have s9 := primitive_br s1 s7
  have s10 := primitive_br s0 s9
  have s11 := primitive_br s0 s10
  have s12 := primitive_br s0 s11
  have s13 := primitive_iter hz v 2
  have s14 := primitive_br s0 s13
  have s15 := primitive_br s0 s14
  have s16 := primitive_br s1 s14
  have s17 := primitive_br s0 s16
  have s18 := primitive_br s6 s14
  have s19 := primitive_br s0 s17
  have s20 := primitive_br s0 s18
  have s21 := primitive_iter hz v 3
  have s22 := primitive_br s0 s21
  have s23 := primitive_br s0 s22
  have s24 := primitive_br s1 s22
  have s25 := primitive_br s0 s24
  have s26 := primitive_br s6 s22
  have s27 := primitive_iter hz v 4
  have s28 := primitive_br s0 s27
  have s29 := primitive_br s0 s28
  have s30 := primitive_br s1 s28
  have s31 := primitive_iter hz v 5
  have s32 := primitive_br s0 s31
  have s33 := primitive_br s0 s32
  have s34 := primitive_iter hz v 6
  have s35 := primitive_br s0 s34
  have s36 := primitive_iter hz v 7
  interval_cases i
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · exact s15
  · exact s16
  · exact s17
  · exact s18
  · exact s19
  · exact s20
  · exact s21
  · exact s22
  · exact s23
  · exact s24
  · exact s25
  · exact s26
  · exact s27
  · exact s28
  · exact s29
  · exact s30
  · exact s31
  · exact s32
  · exact s33
  · exact s34
  · exact s35
  · exact s36

open scoped Classical

def DoubleDual (x : Fin 8 → A K P) (n : ℕ) : Prop :=
  ∀ i < 57, ∃ l : A K P →ₗ[K] K,
    power K P (doubleDeg i + 1) ≤ LinearMap.ker l ∧
    ∀ j < 57, l (doubleValues x n j) = if i = j then 1 else 0

def SideDual (x : Fin 8 → A K P) (n : ℕ) : Prop :=
  ∀ i < 37, ∃ l : A K P →ₗ[K] K,
    power K P (sideDeg i + 1) ≤ LinearMap.ker l ∧
    ∀ j < 37, l (sideValues x n j) = if i = j then 1 else 0

theorem independent_double {x : Fin 8 → A K P} (hx : ∀ i, x i ∈ power K P 1)
    {n : ℕ} (hd : DoubleDual x n) : Initial 57 doubleDeg (doubleValues x n) := by
  refine ⟨fun i hi => doubleDeg_pos i (List.mem_range.mpr hi),
    primitive_double (hx _) (hx _), ?_⟩
  intro t
  apply DirectGrowth.Jet.dual
    (y := fun i : ↥(block 57 doubleDeg t) => doubleValues x n i.val) (n := t)
  intro i
  obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp i.property
  obtain ⟨l, hl, he⟩ := hd i.val (Finset.mem_range.mp hi)
  rw [hi'] at hl
  refine ⟨l, hl, fun j => ?_⟩
  have hj := (Finset.mem_filter.mp j.property).1
  rw [he j.val (Finset.mem_range.mp hj)]
  by_cases e : i = j <;> simp [e]

theorem independent_side {x : Fin 8 → A K P} (hx : ∀ i, x i ∈ power K P 1)
    {n : ℕ} (hd : SideDual x n) : Initial 37 sideDeg (sideValues x n) := by
  refine ⟨fun i hi => sideDeg_pos i (List.mem_range.mpr hi),
    primitive_side (hx _) (fun _ => hx _) 7, ?_⟩
  intro t
  apply DirectGrowth.Jet.dual
    (y := fun i : ↥(block 37 sideDeg t) => sideValues x n i.val) (n := t)
  intro i
  obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp i.property
  obtain ⟨l, hl, he⟩ := hd i.val (Finset.mem_range.mp hi)
  rw [hi'] at hl
  refine ⟨l, hl, fun j => ?_⟩
  have hj := (Finset.mem_filter.mp j.property).1
  rw [he j.val (Finset.mem_range.mp hj)]
  by_cases e : i = j <;> simp [e]

theorem complete_double [Finite P] (hp : IsPGroup 2 P) {x : Fin 8 → A K P} {n : ℕ}
    (h : Initial 57 doubleDeg (doubleValues x n)) :
    ∃ T : Delays.Frame (power K P), AdaptedDouble T (seq x n 0) (seq x n 1) := by
  let : Fintype P := Fintype.ofFinite _
  obtain ⟨y, w, S, first, ladder, card⟩ := h.complete hp
  exact ⟨⟨y, w, S, ladder, card⟩, fun i hi => (first i hi).1,
    fun i hi => (first i hi).2.1, fun i hi => (first i hi).2.2⟩

theorem complete_side [Finite P] (hp : IsPGroup 2 P) {x : Fin 8 → A K P} {n : ℕ}
    (h : Initial 37 sideDeg (sideValues x n)) :
    ∃ T : Delays.Frame (power K P), AdaptedSide T (seq x n 1) (seq x n) 7 := by
  let : Fintype P := Fintype.ofFinite _
  obtain ⟨y, w, S, first, ladder, card⟩ := h.complete hp
  exact ⟨⟨y, w, S, ladder, card⟩, fun i hi => (first i hi).1,
    fun i hi => (first i hi).2.1, fun i hi => (first i hi).2.2⟩

end
end UnitDistance.Ihara.Nine.Symbols
