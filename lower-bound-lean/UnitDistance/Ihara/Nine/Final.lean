module

public import UnitDistance.Ihara.Nine.RowBound
public import UnitDistance.Ihara.Three.Criterion

@[expose] public section

namespace UnitDistance.Ihara.Nine
noncomputable section

theorem estimate : Three.Estimate cut Prices.t Prices.R := by
  intro P _ _ N L r hp hm hn hle hr x hx h0 v hv
  exact row_bound hp hm hn hle hr x hx h0 v hv

theorem slope_eq : 7 * High.charge cut / 2 = 9299181903665826809883001447119432389 / 664613997892457936451903530140172286 := by decide +kernel

theorem curves : Higher.Layers 5 (9299181903665826809883001447119432389 / 664613997892457936451903530140172286) := by
  rw [← slope_eq]
  exact Three.layers Prices.t_pos Prices.t_lt Prices.sign estimate

theorem ihara_lower :
    (((3323069989462289682259517650700861430 / 9299181903665826809883001447119432389 : ℚ) : ℝ) : EReal) ≤ Curve.ihara := by
  have h := Higher.lower (by decide +kernel : (0 : ℚ) < 9299181903665826809883001447119432389 / 664613997892457936451903530140172286) curves
  rw [show ((5 : ℕ) : ℚ) / (9299181903665826809883001447119432389 / 664613997892457936451903530140172286) = 3323069989462289682259517650700861430 / 9299181903665826809883001447119432389 by decide +kernel] at h
  exact h

end
end UnitDistance.Ihara.Nine
