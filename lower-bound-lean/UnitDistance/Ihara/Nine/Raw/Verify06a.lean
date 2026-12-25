module

public import UnitDistance.Ihara.Nine.Raw.Index
import UnitDistance.Ihara.Nine.Raw.Verify05

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node006_ok : node006.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node014_ok : node014.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
