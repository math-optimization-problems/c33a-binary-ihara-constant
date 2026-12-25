module

public import UnitDistance.Ihara.Nine.Raw.Index

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node000_ok : node000.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node024_ok : node024.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
