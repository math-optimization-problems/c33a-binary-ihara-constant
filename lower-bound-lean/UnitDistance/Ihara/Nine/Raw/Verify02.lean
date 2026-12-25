module

public import UnitDistance.Ihara.Nine.Raw.Index
import UnitDistance.Ihara.Nine.Raw.Verify01
import UnitDistance.BinaryTower.DirectLinear

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node002_ok : node002.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node010_ok : node010.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node018_ok : node018.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node026_ok : node026.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node034_ok : node034.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
