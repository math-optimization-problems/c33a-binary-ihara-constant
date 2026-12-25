module

public import UnitDistance.Ihara.Nine.Final

@[expose] public section

open UnitDistance.Ihara

/-- The binary Ihara constant is at least 3323069989462289682259517650700861430/9299181903665826809883001447119432389. -/
theorem BinaryIhara.lower_bound :
    (((3323069989462289682259517650700861430 / 9299181903665826809883001447119432389 : ℚ) : ℝ) : EReal) ≤ Curve.ihara :=
  UnitDistance.Ihara.Nine.ihara_lower
