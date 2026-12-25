module

public import UnitDistance.Ihara.Nine.Raw.Index
import UnitDistance.Ihara.Nine.Raw.Verify03
import UnitDistance.BinaryTower.TransportUnramified

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node004_ok : node004.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node012_ok : node012.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node020_ok : node020.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node028_ok : node028.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node036_ok : node036.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
