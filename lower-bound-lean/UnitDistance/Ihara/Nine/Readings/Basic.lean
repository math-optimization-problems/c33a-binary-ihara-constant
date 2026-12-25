module

public import UnitDistance.Ihara.Nine.Signatures.DoublePairing
public import UnitDistance.Ihara.Nine.Signatures.SidePairing
public import UnitDistance.Ihara.Nine.Signatures.Valid
public import UnitDistance.Ihara.Nine.Coordinate.Pullback
public import UnitDistance.Ihara.Nine.Symbols.Interface
import UnitDistance.Ihara.Nine.Prices.A

@[expose] public section

namespace UnitDistance.Ihara.Nine
open UnitDistance.BinaryTower.Presentation

private theorem double_terms_lt : ∀ j ∈ List.range 57, ∀ w ∈ DoublePairing.terms j, ∀ a ∈ w, a < 7 := by
  decide +kernel

private theorem side_terms_lt : ∀ j ∈ List.range 37, ∀ w ∈ SidePairing.terms j, ∀ a ∈ w, a < 7 := by
  decide +kernel

private theorem value_congr {B : Type} [Ring B] {z₁ z₂ : ℕ → B} {ts : List (List ℕ)}
    (h : ∀ w ∈ ts, ∀ a ∈ w, z₁ a = z₂ a) :
    (ts.map (word z₁)).sum = (ts.map (word z₂)).sum := by
  induction ts with
  | nil => rfl
  | cons w ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have hw : word z₁ w = word z₂ w := by
      have hh := h w (by simp)
      clear h ih
      induction w with
      | nil => rfl
      | cons a w ihw =>
        simp only [cons, hh a (by simp), ihw (fun b hb => hh b (by simp [hb]))]
    rw [hw, ih (fun u hu => h u (by simp [hu]))]

theorem double_readings_of_relation {R : Set (Free (Fin 8))} (n : ℕ)
    (hrel : Coordinate.Relations R n) : Symbols.DoubleReadings R n := by
  let : CharP (Free (Fin 8)) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Free (Fin 8))).injective 2
  intro i hi
  obtain ⟨l, hR, hd, hl⟩ := Coordinate.pullback_of_relation n hrel (W := doubleProbes i)
    (double_probes_deg_le i (List.mem_range.mpr hi))
    (double_probes_degree i (List.mem_range.mpr hi))
    (double_probes_nodup i (List.mem_range.mpr hi))
    (double_probes_res i (List.mem_range.mpr hi))
    (fun s hs j hj => double_probes_valid hi hs hj)
  refine ⟨l, hR, hd, fun j hj => ?_⟩
  let z := fun t => if t < 7 then Three.seq X n t else 0
  have heq : doubleSlot (Three.seq X n 0) (Three.seq X n 1) j = DoublePairing.value z (DoublePairing.terms j) := by
    have h0 : z 0 = Three.seq X n 0 := rfl
    have h1 : z 1 = Three.seq X n 1 := rfl
    rw [← h0, ← h1]
    exact DoublePairing.expansion z hj
  rw [heq, DoublePairing.pairing z l (doubleProbes i) hl (DoublePairing.terms j)]
  rw [DoublePairing.identity i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)]
  split <;> simp

theorem side_readings_of_relation {R : Set (Free (Fin 8))} (n : ℕ)
    (hrel : Coordinate.Relations R n) : Symbols.SideReadings R n := by
  let : CharP (Free (Fin 8)) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Free (Fin 8))).injective 2
  have hp : ∀ u, Three.seq X n (u + 7) = Three.seq X n u := by
    intro u; unfold Three.seq; apply congrArg X; apply Fin.ext
    change (n + 6 * (u + 7)) % 7 = (n + 6 * u) % 7; omega
  intro i hi
  obtain ⟨l, hR, hd, hl⟩ := Coordinate.pullback_of_relation n hrel (W := sideProbes i)
    (side_probes_deg_le i (List.mem_range.mpr hi))
    (side_probes_degree i (List.mem_range.mpr hi))
    (side_probes_nodup i (List.mem_range.mpr hi))
    (side_probes_res i (List.mem_range.mpr hi))
    (fun s hs j hj => side_probes_valid hi hs hj)
  refine ⟨l, hR, hd, fun j hj => ?_⟩
  let z := fun t => if t < 7 then Three.seq X n t else 0
  have heq : sideSlot (Three.seq X n 1) (Three.seq X n) 7 j = SidePairing.value z (SidePairing.terms j) := by
    have h := SidePairing.expansion (Three.seq X n) hp 7 le_rfl hj
    rw [show (7 + 1) % 7 = 1 by decide] at h
    rw [h]
    exact value_congr fun w hw a ha => by
      have ha7 : a < 7 := side_terms_lt j (List.mem_range.mpr hj) w hw a ha
      change Three.seq X n ((7 + a) % 7) = if a < 7 then Three.seq X n a else 0
      rw [ite_eq_left ha7, show (7 + a) % 7 = a by omega]
  rw [heq, SidePairing.pairing z l (sideProbes i) hl (SidePairing.terms j)]
  rw [SidePairing.identity i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)]
  split <;> simp

end UnitDistance.Ihara.Nine
