module

public import UnitDistance.Ihara.Nine.Masks
public import UnitDistance.Ihara.Nine.Prices.A
import UnitDistance.Ihara.Three.RawRealize

@[expose] public section

namespace UnitDistance.Ihara.Nine
open Three Finset
open scoped Classical
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F U : Flag K B} {T : Delays.Frame F} {x : Fin 8 → B}
    {a b : B} {t : ℚ} {m : ℕ}

namespace Double

theorem two [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    (h : AdaptedDouble T a b) (hu : Valid F U) (hl : Left F U)
    (ha : a ∈ U 1) (hb : b ∈ U 1) :
    (1 - 1 / Prices.A t) * Ranks.hilbert F t m ≤ sz F t m U := by
  rw [Prices.A_eq t]
  exact Masks.selected_double hf hm ht h (range 57) (fun _ hi => mem_range.mp hi) hu hl
    (fun i hi => Masks.double_directions hu hl ha hb i (mem_range.mp hi))

theorem from_frame [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h : AdaptedDouble T a b) :
    (1 - 1 / Prices.A t) * Ranks.hilbert F t m ≤
      sz F t m (ideal F 1 a ⊔ ideal F 1 b) := by
  have ha : a ∈ F 1 := Masks.double_slot_mem h 0 (by decide)
  have hb : b ∈ F 1 := Masks.double_slot_mem h 1 (by decide)
  have hu := (valid_ideal hf ha).sup (valid_ideal hf hb)
  have hl : Left F (ideal F 1 a ⊔ ideal F 1 b) := fun hx hy =>
    Left.sup (U := ideal F 1 a) (V := ideal F 1 b) (left_ideal hf 1 a) (left_ideal hf 1 b) hx hy
  exact two hf hm ht h hu hl (Submodule.mem_sup_left (Masks.generator hf 1 a))
    (Submodule.mem_sup_right (Masks.generator hf 1 b))

end Double

theorem double_bound [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h2 : ∀ i, ∃ T : Delays.Frame F, AdaptedDouble T (seq x i 0) (seq x i 1))
    (n : ℕ) :
    (1 - 1 / Prices.A t) * Ranks.hilbert F t m ≤
      sz F t m (ideal F 1 (seq x n 0) ⊔ ideal F 1 (seq x n 1)) := by
  obtain ⟨_, h⟩ := h2 n
  exact Double.from_frame hf hm ht h

end
end UnitDistance.Ihara.Nine
