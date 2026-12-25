module

public import UnitDistance.Ihara.Nine.Raw.Index
import UnitDistance.Ihara.Nine.Raw.Verify06

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node007_ok : node007.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node015_ok : node015.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node023_ok : node023.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node031_ok : node031.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node039_ok : node039.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
