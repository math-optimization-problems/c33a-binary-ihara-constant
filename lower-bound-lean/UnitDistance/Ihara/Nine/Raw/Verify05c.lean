module

public import UnitDistance.Ihara.Nine.Raw.Index
import UnitDistance.Ihara.Nine.Raw.Verify05b

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node037_ok : node037.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
