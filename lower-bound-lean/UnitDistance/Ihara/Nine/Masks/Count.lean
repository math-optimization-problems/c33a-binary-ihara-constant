module

public import UnitDistance.Ihara.Nine.Data
public import UnitDistance.Ihara.Three.Count
public import UnitDistance.Ihara.Three.MaskSums
import UnitDistance.BinaryTower.TransportField

@[expose] public section

namespace UnitDistance.Ihara.Nine.Masks
open Three Finset
open UnitDistance.BinaryTower.Bill (weight)
open UnitDistance.BinaryTower.Bill.PBW (order)
open UnitDistance.BinaryTower.DirectGrowth (mon)
open scoped Classical
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F U : Flag K B} {T : Delays.Frame F} {a b : B} {z : ℕ → B} {v : ℕ} {t : ℚ} {m : ℕ}

theorem side_slot_mem (h : AdaptedSide T b z v) (i : ℕ) (hi : i < 37) :
    sideSlot b z v i ∈ F (sideDeg i) := by
  rw [← h.fixed i hi, ← h.weight i hi]
  exact T.ladder.member i (h.mem i hi)

theorem double_slot_mem (h : AdaptedDouble T a b) (i : ℕ) (hi : i < 57) :
    doubleSlot a b i ∈ F (doubleDeg i) := by
  rw [← h.fixed i hi, ← h.weight i hi]
  exact T.ladder.member i (h.mem i hi)

theorem selected_side [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h : AdaptedSide T b z v) (A : Finset ℕ) (ha : ∀ i ∈ A, i < 37)
    (hu : Valid F U) (hl : Left F U) (hs : ∀ i ∈ A, sideSlot b z v i ∈ U (sideDeg i)) :
    (1 - 1 / (∏ i ∈ A, (1 + t ^ sideDeg i))) * Ranks.hilbert F t m ≤ sz F t m U := by
  let M : Finset (Finset ℕ) := A.image fun i => {i}
  have he : ∀ u ∈ M, ∃ y ∈ U (T.deg u), y - T.term u ∈ T.low u := by
    intro u hmem
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hmem
    refine ⟨sideSlot b z v i, ?_, ?_⟩
    · simpa only [Delays.Frame.deg, weight, sum_singleton, h.weight i (ha i hi)] using hs i hi
    · simp [Delays.Frame.term, mon, order, h.fixed i (ha i hi)]
  have hsub : A ⊆ T.S := fun i hi => h.mem i (ha i hi)
  have hw : (∏ i ∈ A, (1 + t ^ T.w i)) = ∏ i ∈ A, (1 + t ^ sideDeg i) :=
    prod_congr rfl fun i hi => by rw [h.weight i (ha i hi)]
  have hh := Three.count T M ht hf hm hu hl he
  rwa [Three.MaskSums.singleton_sum T ht M hsub rfl, hw, frame_product T ht hf hm] at hh

theorem selected_double [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h : AdaptedDouble T a b) (A : Finset ℕ) (ha : ∀ i ∈ A, i < 57)
    (hu : Valid F U) (hl : Left F U) (hs : ∀ i ∈ A, doubleSlot a b i ∈ U (doubleDeg i)) :
    (1 - 1 / (∏ i ∈ A, (1 + t ^ doubleDeg i))) * Ranks.hilbert F t m ≤ sz F t m U := by
  let M : Finset (Finset ℕ) := A.image fun i => {i}
  have he : ∀ u ∈ M, ∃ y ∈ U (T.deg u), y - T.term u ∈ T.low u := by
    intro u hmem
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hmem
    refine ⟨doubleSlot a b i, ?_, ?_⟩
    · simpa only [Delays.Frame.deg, weight, sum_singleton, h.weight i (ha i hi)] using hs i hi
    · simp [Delays.Frame.term, mon, order, h.fixed i (ha i hi)]
  have hsub : A ⊆ T.S := fun i hi => h.mem i (ha i hi)
  have hw : (∏ i ∈ A, (1 + t ^ T.w i)) = ∏ i ∈ A, (1 + t ^ doubleDeg i) :=
    prod_congr rfl fun i hi => by rw [h.weight i (ha i hi)]
  have hh := Three.count T M ht hf hm hu hl he
  rwa [Three.MaskSums.singleton_sum T ht M hsub rfl, hw, frame_product T ht hf hm] at hh

end
end UnitDistance.Ihara.Nine.Masks
