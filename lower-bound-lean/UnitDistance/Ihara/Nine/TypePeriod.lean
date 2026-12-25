module

public import UnitDistance.Ihara.Nine.Code
public import UnitDistance.Ihara.High.Period
import UnitDistance.Ihara.Three.Extra

@[expose] public section

namespace UnitDistance.Ihara.Nine
open High.Profile (entry)
open BinaryTower (ones ones_block)

namespace TypePeriod

variable {j m : ℕ}

private theorem pow118 : (2 : ℕ) ^ 118 = 332306998946228968225951765070086144 := by decide +kernel

theorem entry_shift (hj : 0 < j) :
    entry cut (j + 118) (m + 2 ^ j * 996147558720317718900191298804118484) ↔ entry cut j m := by
  simp only [entry, cut, pow_add, pow118]
  omega

theorem previous (hj : 0 < j) (h : entry cut (j + 118) m) :
    ∃ v, m = v + 2 ^ j * 996147558720317718900191298804118484 ∧ entry cut j v := by
  have he : m = (m - 2 ^ j * 996147558720317718900191298804118484) + 2 ^ j * 996147558720317718900191298804118484 := by
    simp only [entry, cut, pow_add, pow118] at h
    omega
  refine ⟨_, he, (entry_shift hj).mp ?_⟩
  rwa [← he]

theorem late (hj : 10 ≤ j) (h : entry cut j m) :
    2 * 2 ^ j ≤ m - 3 ∧ m < 3 * 2 ^ j := by
  have h₁ : 1024 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h₂ : 2 ^ j % 2 = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [pow_succ]; omega
  simp only [entry, cut] at h
  omega

theorem weight_shift (hl : 2 * 2 ^ j ≤ m) (hu : m < 3 * 2 ^ j) :
    High.weight (j + 118) (m + 2 ^ j * 996147558720317718900191298804118484) = High.weight j m + 78 := by
  let x := m - 2 * 2 ^ j
  have hx : x < 2 ^ j := by unfold x; omega
  have hm : m = x + 2 ^ j * 2 := by unfold x; omega
  have hb : x + 2 ^ j * 331533560827859782448287768663946198 < 2 ^ (j + 118) := by
    rw [pow_add, pow118]; omega
  have he : m + 2 ^ j * 996147558720317718900191298804118484 = (x + 2 ^ j * 331533560827859782448287768663946198) + 2 ^ (j + 118) * 2 := by
    rw [pow_add, pow118]; omega
  have hw : High.weight j m = 2 + ones x := by
    rw [hm]; exact High.Profile.weight_two hx
  rw [he, High.Profile.weight_two hb, ones_block j x _ hx,
    show ones 331533560827859782448287768663946198 = 78 by decide +kernel, hw, add_assoc]

theorem coin_shift (hj : 10 ≤ j) (h : entry cut j m) :
    High.weight (j + 118) (m + 2 ^ j * 996147558720317718900191298804118484 - 3) = High.weight j (m - 3) + 78 := by
  obtain ⟨hl, hu⟩ := late hj h
  have : 0 < 2 ^ j := by positivity
  rw [show m + 2 ^ j * 996147558720317718900191298804118484 - 3 = (m - 3) + 2 ^ j * 996147558720317718900191298804118484 by omega]
  exact weight_shift hl (by omega)

theorem threshold_shift (hm : 1 ≤ m) :
    cut.a * 2 ^ (j + 118) < cut.b * (m + 2 ^ j * 996147558720317718900191298804118484 - 1) ↔ cut.a * 2 ^ j < cut.b * (m - 1) := by
  simp only [cut, pow_add, pow118]; omega

theorem distance_shift (hm : 1 ≤ m) :
    cut.b * (m + 2 ^ j * 996147558720317718900191298804118484 - 1) - cut.a * 2 ^ (j + 118) = cut.b * (m - 1) - cut.a * 2 ^ j := by
  simp only [cut, pow_add, pow118]; omega

theorem periodic_step {s : ℕ} (hj : 9 + s ≤ j) :
    periodicIndex (j + 118) s = ((periodicIndex j s).1 + 1, (periodicIndex j s).2) := by
  have h₁ : (j + 118 - (9 + s)) / 118 = (j - (9 + s)) / 118 + 1 := by omega
  have h₂ : (j + 118 - (9 + s)) % 118 = (j - (9 + s)) % 118 := by omega
  simp only [periodicIndex, h₁, h₂]

theorem index_step (hj : 10 ≤ j) (h : entry cut j m) :
    ∃ (n : ℕ) (b : Fin 40) (a : ℕ), typeIndex j m = .inr (n, b, a) ∧
      typeIndex (j + 118) (m + 2 ^ j * 996147558720317718900191298804118484) = .inr (n + 1, b, a) := by
  have hl := (late hj h).1
  have : 0 < 2 ^ j := by positivity
  have ht := threshold_shift (j := j) (m := m) (by omega)
  unfold typeIndex
  rw [dite_eq_right (by omega), dite_eq_right (by omega), if_congr ht rfl rfl]
  let s := if cut.a * 2 ^ j < cut.b * (m - 1) then 1 else 0
  refine ⟨(periodicIndex j s).1, (periodicIndex j s).2.1, (periodicIndex j s).2.2, rfl, ?_⟩
  exact congrArg Sum.inr (periodic_step (j := j) (s := s) (by unfold s; split <;> omega))

private theorem initial_bound : ∀ i : Fin 128, ∀ a : Fin 3,
    let v := High.Profile.candidate cut i.val a.val
    entry cut i.val v → 78 * i.val ≤ 118 * High.weight i.val v + 230 := by
  decide +kernel

theorem growth (h : entry cut j m) : 78 * j ≤ 118 * High.weight j m + 230 := by
  induction j using Nat.strong_induction_on generalizing m with
  | ind j ih =>
    by_cases hj : j < 128
    · obtain ⟨a, ha, rfl⟩ := High.Profile.candidate_exists h
      exact initial_bound ⟨j, hj⟩ ⟨a, ha⟩ h
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 118 := ⟨j - 118, by omega⟩
    obtain ⟨v, rfl, hv⟩ := previous (by omega) h
    obtain ⟨hl, hu⟩ := late (by omega) hv
    have := ih i (by omega) hv
    rw [weight_shift (by omega) hu]
    omega

end TypePeriod
end UnitDistance.Ihara.Nine
