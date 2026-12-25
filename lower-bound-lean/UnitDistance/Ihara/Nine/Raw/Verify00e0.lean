module

public import UnitDistance.Ihara.Nine.Raw.Index
import UnitDistance.Ihara.Nine.Raw.Verify00d

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node040_L_ok : node040_L.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node040_RL_ok : node040_RL.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node040_RRL_ok : node040_RRL.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node040_RRRL_ok : node040_RRRL.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node040_RRRRLL_ok : node040_RRRRLL.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
