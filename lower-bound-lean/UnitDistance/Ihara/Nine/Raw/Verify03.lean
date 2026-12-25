module

public import UnitDistance.Ihara.Nine.Raw.Index
import UnitDistance.Ihara.Nine.Raw.Verify02
import UnitDistance.Ihara.Genus.Main

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node003_ok : node003.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node011_ok : node011.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node019_ok : node019.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node027_ok : node027.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node035_ok : node035.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
