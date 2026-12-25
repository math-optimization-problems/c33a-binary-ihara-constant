module

public import UnitDistance.Ihara.Nine.Raw.Index
import UnitDistance.Ihara.Nine.Raw.Verify04
import UnitDistance.BinaryTower.ConjugateAction

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node005_ok : node005.every (Entry.check memo.get) = true := by
  decide +kernel

theorem node013_ok : node013.every (Entry.check memo.get) = true := by
  decide +kernel

end UnitDistance.Ihara.Nine.Raw
