module

public import UnitDistance.Ihara.Nine.Raw.Index
import UnitDistance.Ihara.Nine.Raw.Verify05a

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node021_ok : node021.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node029_ok : node029.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
