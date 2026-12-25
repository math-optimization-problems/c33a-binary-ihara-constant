module

public import UnitDistance.Ihara.Nine.Raw.Verify00a
public import UnitDistance.Ihara.Nine.Raw.Verify00b
public import UnitDistance.Ihara.Nine.Raw.Verify00c
public import UnitDistance.Ihara.Nine.Raw.Verify00d
public import UnitDistance.Ihara.Nine.Raw.Verify00e0
public import UnitDistance.Ihara.Nine.Raw.Verify00e1
public import UnitDistance.Ihara.Nine.Raw.Verify00e2
public import UnitDistance.Ihara.Nine.Raw.Verify00e3
public import UnitDistance.Ihara.Nine.Raw.Verify00e4
public import UnitDistance.Ihara.Nine.Raw.Verify00e5
public import UnitDistance.Ihara.Nine.Raw.Verify00e6

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem node040_ok : node040.every (Entry.check memo.get) = true :=
  AssocTable.join 2148271621 node040_L_ok
    (AssocTable.join 2148275205 node040_RL_ok
      (AssocTable.join 2148276998 node040_RRL_ok
        (AssocTable.join 2148278023 node040_RRRL_ok
          (AssocTable.join 4398046617609
            (AssocTable.join 1099511660553 node040_RRRRLL_ok
              (AssocTable.join 2199023312905 node040_q0_ok node040_q1_ok))
            (AssocTable.join 17592186445833
              (AssocTable.join 8796093227017 node040_q2_ok node040_q3_ok)
              (AssocTable.join 35184372883465 node040_q4_ok node040_q5_ok))))))

end UnitDistance.Ihara.Nine.Raw
