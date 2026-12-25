module

public import UnitDistance.Ihara.Nine.Readings.Basic
public import UnitDistance.Ihara.Nine.Raw

@[expose] public section

namespace UnitDistance.Ihara.Nine

theorem double_readings {N r : ℕ} (hn : 9 ≤ N) (n : ℕ) :
    Symbols.DoubleReadings (Three.constraints 6 cut N (2 ^ r)) n :=
  double_readings_of_relation n (fun _ hp => Raw.relation_of_cut (by decide +kernel) hn n hp)

theorem side_readings {N r : ℕ} (hn : 9 ≤ N) (n : ℕ) :
    Symbols.SideReadings (Three.constraints 6 cut N (2 ^ r)) n :=
  side_readings_of_relation n (fun _ hp => Raw.relation_of_cut (by decide +kernel) hn n hp)

end UnitDistance.Ihara.Nine
