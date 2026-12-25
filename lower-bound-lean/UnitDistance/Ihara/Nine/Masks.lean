module

public import UnitDistance.Ihara.Nine.Masks.Count
public import UnitDistance.Ihara.Nine.Masks.Directions
public import UnitDistance.Ihara.Nine.Prices.Basic
import UnitDistance.Ihara.Three.Visibility.Estimate

@[expose] public section

namespace UnitDistance.Ihara.Nine
open Three Finset
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F U : Flag K B} {T : Delays.Frame F} {x : Fin 8 → B}
    {b : B} {z : ℕ → B} {t : ℚ} {m : ℕ}

namespace Masks

omit [Ring B] in
theorem period (x : Fin 8 → B) (n v : ℕ) : seq x n (v + 7) = seq x n v := by
  unfold seq
  apply congrArg x
  apply Fin.ext
  change (n + 6 * (v + 7)) % 7 = (n + 6 * v) % 7
  omega

omit [Ring B] in
theorem seq_shift (x : Fin 8 → B) (n v i : ℕ) :
    seq x (n + 6 * v) i = seq x n (v + i) := by
  unfold seq
  apply congrArg x
  apply Fin.ext
  change (n + 6 * v + 6 * i) % 7 = (n + 6 * (v + i)) % 7
  rw [Nat.mul_add, Nat.add_assoc]

private theorem iter_congr {z₁ z₂ : ℕ → B} {v₁ v₂ m : ℕ} (hm : m ≤ v₁) (hm' : m ≤ v₂)
    (h : ∀ k ≤ m, z₁ (v₁ - k) = z₂ (v₂ - k)) :
    iter z₁ v₁ m = iter z₂ v₂ m := by
  induction m generalizing v₁ v₂ with
  | zero =>
    change z₁ v₁ ^ 2 = z₂ v₂ ^ 2
    simpa using congrArg (· ^ 2) (h 0 le_rfl)
  | succ m ih =>
    change bracket (z₁ v₁) (iter z₁ (v₁ - 1) m) = bracket (z₂ v₂) (iter z₂ (v₂ - 1) m)
    have h0 : z₁ v₁ = z₂ v₂ := by simpa using h 0 (Nat.zero_le _)
    have hr := ih (v₁ := v₁ - 1) (v₂ := v₂ - 1) (by omega) (by omega) (fun k hk => by
      have hh := h (k + 1) (by omega)
      rw [show v₁ - 1 - k = v₁ - (k + 1) by omega,
        show v₂ - 1 - k = v₂ - (k + 1) by omega]
      exact hh)
    rw [h0, hr]

private theorem iter_period {z : ℕ → B} (hp : ∀ u, z (u + 7) = z u) (v m : ℕ) (hm : m ≤ v) :
    iter z (v + 7) m = iter z v m := by
  refine iter_congr (by omega) hm fun k hk => ?_
  rw [show v + 7 - k = (v - k) + 7 by omega, hp]

theorem iter_shift (x : Fin 8 → B) (n v m : ℕ) (hm : m ≤ 7) :
    iter (seq x (n + 6 * v)) 7 m = iter (seq x n) (v + 7) m := by
  refine iter_congr hm (by omega) fun k hk => ?_
  rw [seq_shift]
  have h1 : v + (7 - k) = (v + 7) - k := by omega
  rw [h1]

theorem translate_side (h : ∀ i, ∃ T : Delays.Frame F, AdaptedSide T (seq x i 1) (seq x i) 7)
    (n v : ℕ) :
    ∃ T : Delays.Frame F, AdaptedSide T (seq x n (v + 1)) (seq x n) (v + 7) := by
  obtain ⟨T, hh⟩ := h (n + 6 * v)
  have h1 : seq x (n + 6 * v) 1 = seq x n (v + 1) := seq_shift x n v 1
  have hit := iter_shift x n v
  refine ⟨T, hh.mem, hh.weight, fun i hi => ?_⟩
  rw [hh.fixed i hi, h1]
  unfold sideSlot
  simp only [hit 0 (by omega), hit 1 (by omega), hit 2 (by omega), hit 3 (by omega),
    hit 4 (by omega), hit 5 (by omega), hit 6 (by omega), hit 7 (by omega)]

theorem first_degree (h : ∀ i, ∃ T : Delays.Frame F, AdaptedSide T (seq x i 1) (seq x i) 7)
    (n v : ℕ) : seq x n v ∈ F 1 := by
  obtain ⟨_, hh⟩ := h (n + 6 * (v + 6))
  have he : seq x (n + 6 * (v + 6)) 1 = seq x n v := by
    rw [seq_shift, show v + 6 + 1 = v + 7 by omega, period]
  rw [← he]
  exact side_slot_mem hh 0 (by decide)

variable [FiniteDimensional K B]

theorem letter_aux (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    {v : ℕ} (h : AdaptedSide T b z v) (hu : Valid F U) (hl : Left F U) (hb : b ∈ U 1) :
    (1 - 1 / Prices.h t) * Ranks.hilbert F t m ≤ sz F t m U := by
  have he : (∏ i ∈ ({0, 2} : Finset ℕ), (1 + t ^ sideDeg i)) = Prices.h t := by
    norm_num [prod_insert, sideDeg, sideDegList, Prices.h]
  rw [← he]
  refine selected_side hf hm ht h {0, 2} (by simp) hu hl ?_
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact hb
  exact sq hu hl hb

theorem letter (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    {v : ℕ} (h : AdaptedSide T b z v) :
    (1 - 1 / Prices.h t) * Ranks.hilbert F t m ≤ sz F t m (ideal F 1 b) := by
  have hb : b ∈ F 1 := side_slot_mem h 0 (by decide)
  exact letter_aux hf hm ht h (valid_ideal hf hb) (left_ideal hf 1 b) (generator hf 1 b)

private theorem sideCount_lt : ∀ k : Fin 8, sideCount k.val ≤ 37 := by decide +kernel

private theorem sideCount_req : ∀ k : Fin 8, ∀ i < sideCount k.val,
    (6 ≤ i → 1 ≤ k.val) ∧
    (13 ≤ i → 2 ≤ k.val) ∧
    (21 ≤ i → 3 ≤ k.val) ∧
    (27 ≤ i → 4 ≤ k.val) ∧
    (31 ≤ i → 5 ≤ k.val) ∧
    (34 ≤ i → 6 ≤ k.val) ∧
    (36 ≤ i → 7 ≤ k.val) := by decide +kernel

theorem at_position (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    {z : ℕ → B} (hz : ∀ i, z i ∈ F 1) (hp : ∀ i, z (i + 7) = z i) (v : ℕ)
    (h : AdaptedSide T (z (v + 1)) z (v + 7)) :
    (1 - 1 / Prices.H t v) * Ranks.hilbert F t m ≤
      sz F t m (side F z v ⊔ ideal F 1 (z (v + 1))) := by
  let U := side F z v ⊔ ideal F 1 (z (v + 1))
  have hu : Valid F U := (Recurrence.valid_side hf hz v).sup (valid_ideal hf (hz _))
  have hl : Left F U := fun hx hy =>
    Left.sup (U := side F z v) (V := ideal F 1 (z (v + 1)))
      (left_side hf z v) (left_ideal hf 1 (z (v + 1))) hx hy
  have hb : z (v + 1) ∈ U 1 := Submodule.mem_sup_right (generator hf 1 _)
  have hk_lt : min v 7 < 8 := Nat.lt_succ_of_le (min_le_right v 7)
  have hs (i : ℕ) (hi : i ∈ range (Nine.sideCount v)) : i < 37 := by
    have hlt := mem_range.mp hi
    have hle := sideCount_lt ⟨min v 7, hk_lt⟩
    rw [sideCount] at hlt
    rw [sideCount] at hle
    simp only [min_eq_left (min_le_right v 7)] at hle
    omega
  have hmem : ∀ i ∈ range (Nine.sideCount v), sideSlot (z (v + 1)) z (v + 7) i ∈ U (sideDeg i) := by
    intro i hi
    have hlt : i < sideCount (min v 7) := by
      have := mem_range.mp hi
      simpa only [sideCount, min_eq_left (min_le_right v 7)] using this
    have hreq := sideCount_req ⟨min v 7, hk_lt⟩ i hlt
    have hpi (m' : ℕ) (hm' : m' ≤ min v 7) : iter z (v + 7) m' = iter z v m' :=
      iter_period hp v m' (hm'.trans (min_le_left v 7))
    have hi37 : i < 37 := hs i hi
    have hslot_eq : sideSlot (z (v + 1)) z (v + 7) i = sideSlot (z (v + 1)) z v i := by
      have e0 : iter z (v + 7) 0 = iter z v 0 := hpi 0 (Nat.zero_le _)
      interval_cases i
      · rfl
      · exact e0
      · rfl
      · change bracket _ (iter z (v + 7) 0) = bracket _ (iter z v 0); rw [e0]
      · change bracket _ (bracket _ (iter z (v + 7) 0)) = bracket _ (bracket _ (iter z v 0)); rw [e0]
      · change bracket _ (bracket _ (iter z (v + 7) 0)) ^ 2 = bracket _ (bracket _ (iter z v 0)) ^ 2; rw [e0]
      · exact hpi 1 (hreq.1 (by omega))
      all_goals
        dsimp only [sideSlot]
        rw [e0]
        rw [hpi 1 (hreq.1 (by omega))]
        try rw [hpi 2 (hreq.2.1 (by omega))]
        try rw [hpi 3 (hreq.2.2.1 (by omega))]
        try rw [hpi 4 (hreq.2.2.2.1 (by omega))]
        try rw [hpi 5 (hreq.2.2.2.2.1 (by omega))]
        try rw [hpi 6 (hreq.2.2.2.2.2.1 (by omega))]
        try rw [hpi 7 (hreq.2.2.2.2.2.2 (by omega))]
        first | done | rfl
    rw [hslot_eq]
    exact side_directions hu hl hb (fun m' hm' => side_generator hf z v m' hm') i (mem_range.mp hi)
  exact selected_side hf hm ht h (range (Nine.sideCount v)) hs hu hl hmem

end Masks

theorem single_bound [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h : ∀ i, ∃ T : Delays.Frame F, AdaptedSide T (seq x i 1) (seq x i) 7)
    (n v : ℕ) :
    (1 - 1 / Prices.h t) * Ranks.hilbert F t m ≤ sz F t m (ideal F 1 (seq x n v)) := by
  obtain ⟨_, hh⟩ := h (n + 6 * (v + 6))
  have he : seq x (n + 6 * (v + 6)) 1 = seq x n v := by
    rw [Masks.seq_shift, show v + 6 + 1 = v + 7 by omega, Masks.period]
  rw [← he]
  exact Masks.letter hf hm ht hh

theorem side_bound [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h : ∀ i, ∃ T : Delays.Frame F, AdaptedSide T (seq x i 1) (seq x i) 7)
    (n v : ℕ) :
    (1 - 1 / Prices.H t v) * Ranks.hilbert F t m ≤
      sz F t m (side F (seq x n) v ⊔ ideal F 1 (seq x n (v + 1))) := by
  obtain ⟨_, hh⟩ := Masks.translate_side h n v
  exact Masks.at_position hf hm ht (Masks.first_degree h n) (Masks.period x n) v hh

end
end UnitDistance.Ihara.Nine
