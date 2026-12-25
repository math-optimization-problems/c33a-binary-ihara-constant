module

public import UnitDistance.Ihara.Nine.Prices.Positive
import UnitDistance.Ihara.Nine.Rows

@[expose] public section

namespace UnitDistance.Ihara.Nine.Prices
open Finset

private def hLo (v : ℕ) : ℚ :=
  (match v with
  | 0 => 2253416249908049
  | 1 => 2584313806602904
  | 2 => 2748259922507005
  | 3 => 2821394560610434
  | 4 => 2852363376558764
  | 5 => 2865206038265928
  | 6 => 2870126764670988
  | 7 => 2871611774735326
  | 8 => 2871611774735326
  | 9 => 2871611774735326
  | _ => 1) / 1000000000000000

private def uHi (k : ℕ) : ℚ :=
  (match k with
  | 0 => 157121476872744
  | 1 => 624634971827448
  | 2 => 677374340351653
  | 3 => 686005881642130
  | 4 => 687522713950781
  | 5 => 687798189103447
  | 6 => 687848937682704
  | 7 => 687858342736464
  | 8 => 687860090247913
  | 9 => 687860415307363
  | _ => 1) / 1000000000000000

private theorem A_lo : (5163117944227620 : ℚ) / 1000000000000000 ≤ A t := by
  decide +kernel

private theorem H_lo : ∀ v ∈ range 10, hLo v ≤ H t v := by
  decide +kernel

private theorem hLo_pos : ∀ v ∈ range 10, 0 < hLo v := by
  decide +kernel

private theorem uHi_step : ∀ k ∈ range 9,
    1 / h t + (∑ v ∈ range k, t ^ (2 * v + 2) / hLo v) + t ^ (2 * k + 3) / hLo k ≤ uHi (k + 1) := by
  decide +kernel

private theorem u_le_uHi : ∀ k ∈ range 10, u t k ≤ uHi k := by
  intro k hk
  have hk_lt : k < 10 := mem_range.mp hk
  cases k with
  | zero =>
    have hA : (1 - t) / A t ≤ (1 - t) / ((5163117944227620 : ℚ) / 1000000000000000) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr t_lt.le) (by decide +kernel) A_lo
    have hnum : t * ((1 - t) / ((5163117944227620 : ℚ) / 1000000000000000) + t / h t) ≤ uHi 0 := by decide +kernel
    exact (mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) t_pos.le).trans hnum
  | succ k =>
    rw [u_succ]
    have hs : ∑ v ∈ range k, t ^ (2 * v + 2) / H t v ≤
        ∑ v ∈ range k, t ^ (2 * v + 2) / hLo v :=
      sum_le_sum fun v hv =>
        div_le_div_of_nonneg_left (pow_nonneg t_pos.le _)
          (hLo_pos v (mem_range.mpr (by have := mem_range.mp hv; omega)))
          (H_lo v (mem_range.mpr (by have := mem_range.mp hv; omega)))
    have ht' : t ^ (2 * k + 3) / H t k ≤ t ^ (2 * k + 3) / hLo k :=
      div_le_div_of_nonneg_left (pow_nonneg t_pos.le _)
        (hLo_pos k (mem_range.mpr (by omega)))
        (H_lo k (mem_range.mpr (by omega)))
    exact (add_le_add (add_le_add le_rfl hs) ht').trans (uHi_step k (mem_range.mpr (by omega)))

private def VHi (g : ℕ) : ℚ :=
  cstar t + ∑ a ∈ range g, t ^ (a + 2) * uHi (g - 1 - a)

private theorem V_le_VHi {g : ℕ} (hg : g ≤ 9) : V t g ≤ VHi g := by
  unfold V VHi
  refine add_le_add le_rfl (sum_le_sum fun a _ => ?_)
  exact mul_le_mul_of_nonneg_left (u_le_uHi (g - 1 - a) (mem_range.mpr (by omega))) (pow_nonneg t_pos.le _)

private def initHi : ℚ := ∑ j ∈ range 10, t ^ (j + 4) * uHi (9 - j)
private def perHi : ℚ := (periodEntries.map fun p => t ^ p.1 * VHi p.2).sum
private def rHi : ℚ := initHi + perHi / (1 - t ^ 78)

private theorem init_le : initialPrice t ≤ initHi :=
  sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (u_le_uHi (9 - j) (mem_range.mpr (by omega))) (pow_nonneg t_pos.le _)

private theorem per_le : periodPrice t ≤ perHi := by
  unfold periodPrice perHi
  have hmem : ∀ p ∈ periodEntries, p.2 ≤ 9 := by decide +kernel
  have hlist : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2 ≤ 9) →
      (l.map fun p => t ^ p.1 * V t p.2).sum ≤ (l.map fun p => t ^ p.1 * VHi p.2).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (V_le_VHi (hl p (by simp))) (pow_nonneg t_pos.le _))
        (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  exact hlist periodEntries hmem

private theorem r_le : R ≤ rHi := by
  unfold R price rHi
  exact add_le_add init_le (div_le_div_of_nonneg_right per_le denominator_pos.le)

private theorem score_hi : 1 - 3 * t + 7 * rHi < 0 := by decide +kernel

theorem sign : 1 - 3 * t + 7 * R < 0 :=
  lt_of_le_of_lt (by linarith [r_le]) score_hi

theorem cut_ratio :
    (10 : ℚ) / (7 * (1 + (Nine.cut.a : ℚ) / Nine.cut.b)) =
      3323069989462289682259517650700861430 / 9299181903665826809883001447119432389 := by decide +kernel

end UnitDistance.Ihara.Nine.Prices
