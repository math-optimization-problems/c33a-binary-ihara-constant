module

public import UnitDistance.Ihara.Nine.Coordinate.Part
import UnitDistance.Ihara.Separating

@[expose] public section

namespace UnitDistance.Ihara.Nine.Coordinate
open UnitDistance.BinaryTower.Presentation
noncomputable section

variable {W F : List (List Nat)} {d : Nat}

def reading (W : List (List Nat)) : Free Nat →ₗ[k] k :=
  (W.map coefficient).sum

theorem reading_cons (w : List Nat) (W : List (List Nat)) (p : Free Nat) :
    reading (w :: W) p = coefficient w p + reading W p := by
  simp [reading]

theorem reading_word (W : List (List Nat)) (w : List Nat) :
    reading W (word X w) = (W.count w : k) := by
  induction W with
  | nil => simp [reading]
  | cons u W ih =>
    rw [reading_cons, read_word, ih, List.count_cons]
    by_cases hu : u = w
    · simp [hu, add_comm]
    · simp [hu]

theorem reading_word_nodup (hw : W.Nodup) (w : List Nat) :
    reading W (word X w) = if w ∈ W then 1 else 0 := by
  induction W with
  | nil => simp [reading]
  | cons u W ih =>
    obtain ⟨h, hw⟩ := List.nodup_cons.mp hw
    rw [reading_cons, read_word, ih hw]
    by_cases he : u = w
    · subst u; simp [h]
    · simp [he, Ne.symm he]

theorem reading_level (hlen : ∀ w ∈ W, w.length = d) :
    level X (d + 1) ≤ LinearMap.ker (reading W) := by
  intro p hp
  apply LinearMap.mem_ker.mpr
  induction W with
  | nil => simp [reading]
  | cons u W ih =>
    have hz := LinearMap.mem_ker.mp
      (coefficient_zero (l := u) (n := d + 1) (by rw [hlen u (by simp)]; omega) hp)
    rw [reading_cons, hz, zero_add]
    exact ih (fun w hw => hlen w (List.mem_cons_of_mem _ hw))

def template (F : List (List Nat)) : Free Nat := (F.map (word X)).sum

theorem reading_part (W F : List (List Nat)) (a b : List Nat) :
    reading W (word X a * template F * word X b) = ((W.map (part F a b)).sum : k) := by
  unfold template
  induction W with
  | nil => simp [reading]
  | cons w W ih =>
    rw [reading_cons, coefficient_part, ih, List.map_cons, List.sum_cons, Nat.cast_add]

theorem reading_part_zero (W F : List (List Nat)) (a b : List Nat) :
    reading W (word X a * template F * word X b) = 0 ↔
      (W.map (part F a b)).sum % 2 = 0 := by
  rw [reading_part, CharP.cast_eq_zero_iff k 2, Nat.dvd_iff_mod_eq_zero]

theorem extend_context {p : Free Nat}
    (h : ∀ a b : List Nat, reading W (word X a * p * word X b) = 0)
    (a b : Free Nat) : reading W (a * p * b) = 0 := by
  have ha : a ∈ level X 0 := by rw [all_words]; trivial
  induction ha using Submodule.span_induction with
  | mem a he =>
    obtain ⟨u, _, rfl⟩ := he
    have hb : b ∈ level X 0 := by rw [all_words]; trivial
    induction hb using Submodule.span_induction with
    | mem b he =>
      obtain ⟨v, _, rfl⟩ := he
      exact h u v
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_zero]
    | smul _ _ _ h₁ => rw [mul_smul_comm, map_smul, h₁, smul_zero]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul, add_mul, map_add, h₁, h₂, add_zero]
  | smul _ _ _ h₁ => rw [smul_mul_assoc, smul_mul_assoc, map_smul, h₁, smul_zero]

theorem cancel_iff (hlen : ∀ w ∈ W, w.length = d) (hF : ∀ u ∈ F, 4 ≤ u.length) :
    cancel W F d ↔ ∀ a b : Free Nat, reading W (a * template F * b) = 0 := by
  constructor
  · intro hc
    exact extend_context (fun a b => (reading_part_zero W F a b).mpr (hc.all hlen hF a b))
  · intro h w _ i _ j _
    exact (reading_part_zero W F _ _).mp (h _ _)

end
end UnitDistance.Ihara.Nine.Coordinate
