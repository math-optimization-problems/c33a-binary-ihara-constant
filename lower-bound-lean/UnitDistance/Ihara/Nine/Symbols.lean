module

public import UnitDistance.Ihara.Nine.Symbols.Transfer
public import UnitDistance.Ihara.Nine.Readings

@[expose] public section

namespace UnitDistance.Ihara.Nine.Symbols
open UnitDistance.GroupAugmentation
open Three (seq Space singleLetter)
noncomputable section

variable {K P : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [Group P] [Finite P]
    {N L r : ℕ}

theorem adapted_double (hp : IsPGroup 2 P) (hn : 12 ≤ N) (_hle : N ≤ L) (_hr : L < 2 ^ r)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 cut N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 cut N r i) (n : ℕ) :
    ∃ T : Delays.Frame (power K P), AdaptedDouble T (seq x n 0) (seq x n 1) :=
  adapted_double_of_readings (Nine.double_readings (r := r) (by omega) n) hp (by omega) x hx v hv

theorem adapted_side (hp : IsPGroup 2 P) (hn : 12 ≤ N) (_hle : N ≤ L) (_hr : L < 2 ^ r)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 cut N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 cut N r i) (n : ℕ) :
    ∃ T : Delays.Frame (power K P), AdaptedSide T (seq x n 1) (seq x n) 7 :=
  adapted_side_of_readings (Nine.side_readings (r := r) (by omega) n) hp (by omega) x hx v hv

end
end UnitDistance.Ihara.Nine.Symbols
