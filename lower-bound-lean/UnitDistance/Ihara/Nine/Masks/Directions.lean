module

public import UnitDistance.Ihara.Nine.Recurrence.Flags
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace UnitDistance.Ihara.Nine.Masks
open Three
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F U : Flag K B} {x y : B} {i j : ℕ}

theorem sq (hu : Valid F U) (hl : Left F U) (hx : x ∈ U i) :
    x ^ 2 ∈ U (i + i) := by
  rw [pow_two]
  exact hl (hu.le i hx) hx

theorem comm (hu : Valid F U) (hl : Left F U) (hx : x ∈ U i) (hy : y ∈ U j) :
    bracket x y ∈ U (i + j) := by
  have h : y * x ∈ U (j + i) := hl (hu.le j hy) hx
  rw [Nat.add_comm j i] at h
  exact (U _).sub_mem (hl (hu.le i hx) hy) h

private theorem sideCount_req : ∀ k : Fin 8, ∀ i < sideCount k.val,
    (6 ≤ i → 1 ≤ k.val) ∧
    (13 ≤ i → 2 ≤ k.val) ∧
    (21 ≤ i → 3 ≤ k.val) ∧
    (27 ≤ i → 4 ≤ k.val) ∧
    (31 ≤ i → 5 ≤ k.val) ∧
    (34 ≤ i → 6 ≤ k.val) ∧
    (36 ≤ i → 7 ≤ k.val) ∧
    i < 37 := by decide +kernel

theorem side_directions (hu : Valid F U) (hl : Left F U) {z : ℕ → B} {v : ℕ} {b : B}
    (hb : b ∈ U 1)
    (hit : ∀ m ≤ min v 7, iter z v m ∈ U (m + 2))
    (i : ℕ) (hi : i < Nine.sideCount v) :
    sideSlot b z v i ∈ U (sideDeg i) := by
  have hk_lt : min v 7 < 8 := Nat.lt_succ_of_le (min_le_right v 7)
  have hi' : i < sideCount (min v 7) := by
    simpa only [sideCount, min_eq_left (min_le_right v 7)] using hi
  have hreq := sideCount_req ⟨min v 7, hk_lt⟩ i hi'
  have hi37 : i < 37 := hreq.2.2.2.2.2.2.2
  have s0 : b ∈ U 1 := hb
  have s1 : iter z v 0 ∈ U 2 := hit 0 (Nat.zero_le _)
  have s2 : b ^ 2 ∈ U 2 := sq hu hl s0
  have s3 : bracket b (iter z v 0) ∈ U 3 := comm hu hl s0 s1
  have s4 : bracket b (bracket b (iter z v 0)) ∈ U 4 := comm hu hl s0 s3
  have s5 : bracket b (bracket b (iter z v 0)) ^ 2 ∈ U 8 := sq hu hl s4
  have h1 (h : 6 ≤ i) : iter z v 1 ∈ U 3 := hit 1 (hreq.1 h)
  have h2 (h : 13 ≤ i) : iter z v 2 ∈ U 4 := hit 2 (hreq.2.1 h)
  have h3 (h : 21 ≤ i) : iter z v 3 ∈ U 5 := hit 3 (hreq.2.2.1 h)
  have h4 (h : 27 ≤ i) : iter z v 4 ∈ U 6 := hit 4 (hreq.2.2.2.1 h)
  have h5 (h : 31 ≤ i) : iter z v 5 ∈ U 7 := hit 5 (hreq.2.2.2.2.1 h)
  have h6 (h : 34 ≤ i) : iter z v 6 ∈ U 8 := hit 6 (hreq.2.2.2.2.2.1 h)
  have h7 (h : 36 ≤ i) : iter z v 7 ∈ U 9 := hit 7 (hreq.2.2.2.2.2.2.1 h)
  have s6 (h : 6 ≤ i) := h1 h
  interval_cases i <;> dsimp only [sideSlot, sideDeg, sideDegList, List.getD_eq_getElem?_getD]
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact h1 (by omega)
  · exact comm hu hl s0 (h1 (by omega))
  · exact comm hu hl s0 (comm hu hl s0 (h1 (by omega)))
  · exact comm hu hl s1 (comm hu hl s0 (h1 (by omega)))
  · exact comm hu hl s0 (comm hu hl s1 (comm hu hl s0 (h1 (by omega))))
  · exact comm hu hl s0 (comm hu hl s0 (comm hu hl s1 (comm hu hl s0 (h1 (by omega)))))
  · exact comm hu hl s0 (comm hu hl s0 (comm hu hl s0 (comm hu hl s1 (comm hu hl s0 (h1 (by omega))))))
  · exact h2 (by omega)
  · exact comm hu hl s0 (h2 (by omega))
  · exact comm hu hl s0 (comm hu hl s0 (h2 (by omega)))
  · exact comm hu hl s1 (comm hu hl s0 (h2 (by omega)))
  · exact comm hu hl s0 (comm hu hl s1 (comm hu hl s0 (h2 (by omega))))
  · exact comm hu hl (h1 (by omega)) (comm hu hl s0 (h2 (by omega)))
  · exact comm hu hl s0 (comm hu hl s0 (comm hu hl s1 (comm hu hl s0 (h2 (by omega)))))
  · exact comm hu hl s0 (comm hu hl (h1 (by omega)) (comm hu hl s0 (h2 (by omega))))
  · exact h3 (by omega)
  · exact comm hu hl s0 (h3 (by omega))
  · exact comm hu hl s0 (comm hu hl s0 (h3 (by omega)))
  · exact comm hu hl s1 (comm hu hl s0 (h3 (by omega)))
  · exact comm hu hl s0 (comm hu hl s1 (comm hu hl s0 (h3 (by omega))))
  · exact comm hu hl (h1 (by omega)) (comm hu hl s0 (h3 (by omega)))
  · exact h4 (by omega)
  · exact comm hu hl s0 (h4 (by omega))
  · exact comm hu hl s0 (comm hu hl s0 (h4 (by omega)))
  · exact comm hu hl s1 (comm hu hl s0 (h4 (by omega)))
  · exact h5 (by omega)
  · exact comm hu hl s0 (h5 (by omega))
  · exact comm hu hl s0 (comm hu hl s0 (h5 (by omega)))
  · exact h6 (by omega)
  · exact comm hu hl s0 (h6 (by omega))
  · exact h7 (by omega)

theorem double_directions (hu : Valid F U) (hl : Left F U) {a b : B}
    (ha : a ∈ U 1) (hb : b ∈ U 1) (i : ℕ) (hi : i < 57) :
    doubleSlot a b i ∈ U (doubleDeg i) := by
  have d0 := ha
  have d1 := hb
  have d2 := sq hu hl d0
  have d3 := sq hu hl d1
  have d4 := comm hu hl d0 d1
  have d5 := comm hu hl d0 d3
  have d6 := comm hu hl d0 d4
  have d7 := sq hu hl d4
  have d8 := comm hu hl d0 d5
  have d9 := comm hu hl d0 d6
  have d10 := comm hu hl d1 d5
  have d11 := comm hu hl d0 d7
  have d12 := comm hu hl d0 d8
  have d13 := comm hu hl d0 d10
  have d14 := sq hu hl d5
  have d15 := comm hu hl d0 d11
  have d16 := comm hu hl d0 d13
  have d17 := comm hu hl d1 d12
  have d18 := comm hu hl d1 d13
  have d19 := comm hu hl d0 d14
  have d20 := comm hu hl d0 d16
  have d21 := comm hu hl d0 d17
  have d22 := comm hu hl d0 d18
  have d23 := comm hu hl d1 d14
  have d24 := comm hu hl d1 d15
  have d25 := comm hu hl d1 d16
  have d26 := sq hu hl d7
  have d27 := sq hu hl d8
  have d28 := sq hu hl d9
  have d29 := sq hu hl d10
  have d30 := comm hu hl d0 d19
  have d31 := comm hu hl d0 d21
  have d32 := comm hu hl d0 d22
  have d33 := comm hu hl d0 d23
  have d34 := comm hu hl d0 d24
  have d35 := comm hu hl d0 d25
  have d36 := comm hu hl d1 d19
  have d37 := comm hu hl d1 d20
  have d38 := comm hu hl d1 d21
  have d39 := comm hu hl d1 d22
  have d40 := comm hu hl d0 d26
  have d41 := comm hu hl d0 d27
  have d42 := comm hu hl d0 d29
  have d43 := comm hu hl d0 d31
  have d44 := comm hu hl d0 d32
  have d45 := comm hu hl d0 d33
  have d46 := comm hu hl d0 d34
  have d47 := comm hu hl d0 d35
  have d48 := comm hu hl d0 d36
  have d49 := comm hu hl d0 d37
  have d50 := comm hu hl d0 d38
  have d51 := comm hu hl d0 d39
  have d52 := comm hu hl d1 d26
  have d53 := comm hu hl d1 d30
  have d54 := comm hu hl d1 d32
  have d55 := comm hu hl d1 d33
  have d56 := comm hu hl d1 d37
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

theorem left_side (hf : Ranks.Filtered F) (z : ℕ → B) (v : ℕ) :
    Left F (side F z v) := by
  intro i j x y hx hy
  have h : side F z v ≤ fun n => (side F z v (i + n)).comap (LinearMap.mulLeft K x) := by
    refine iSup₂_le fun m hm n w hw => ?_
    exact Recurrence.iter_le_side F z hm (i + n) (left_ideal hf _ _ hx hw)
  exact h j hy

theorem generator (hf : Ranks.Filtered F) (d : ℕ) (x : B) : x ∈ ideal F d x d := by
  have h1 : (1 : B) ∈ F 0 := by rw [hf.whole]; trivial
  simpa only [one_mul, zero_add] using mul_mem_right F d x h1

theorem side_generator (hf : Ranks.Filtered F) (z : ℕ → B) (v m : ℕ)
    (hm : m ≤ min v 7) :
    iter z v m ∈ (side F z v ⊔ ideal F 1 (z (v + 1))) (m + 2) :=
  Submodule.mem_sup_left (Recurrence.iter_le_side F z hm _ (generator hf _ _))

end
end UnitDistance.Ihara.Nine.Masks
