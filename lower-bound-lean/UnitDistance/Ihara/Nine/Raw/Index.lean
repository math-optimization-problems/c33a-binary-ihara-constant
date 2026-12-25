module

public import UnitDistance.Ihara.Nine.Raw.Nodes00
public import UnitDistance.Ihara.Nine.Raw.Nodes01
public import UnitDistance.Ihara.Nine.Raw.Nodes02
public import UnitDistance.Ihara.Nine.Raw.Nodes03
public import UnitDistance.Ihara.Nine.Raw.Nodes04
public import UnitDistance.Ihara.Nine.Raw.Nodes05
public import UnitDistance.Ihara.Nine.Raw.Nodes06
public import UnitDistance.Ihara.Nine.Raw.Nodes07
import UnitDistance.Ihara.Nine.Identities.Accuracy

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

def memo : AssocTable :=
  (AssocTable.fork 589827 (AssocTable.fork 132227 (AssocTable.fork 43012 (AssocTable.fork 17925 (AssocTable.fork 9733 node000 node001) (AssocTable.fork 25606 node002 (AssocTable.fork 34307 node003 node004))) (AssocTable.fork 69634 (AssocTable.fork 53893 node005 node006) (AssocTable.fork 84741 node007 (AssocTable.fork 101381 node008 node009)))) (AssocTable.fork 278532 (AssocTable.fork 174084 (AssocTable.fork 145412 node010 node011) (AssocTable.fork 200707 node012 (AssocTable.fork 263172 node013 node014))) (AssocTable.fork 389126 (AssocTable.fork 331783 node015 node016) (AssocTable.fork 400904 node017 (AssocTable.fork 527877 node018 node019))))) (AssocTable.fork 2147565573 (AssocTable.fork 2147501444 (AssocTable.fork 753670 (AssocTable.fork 660485 node020 node021) (AssocTable.fork 792326 node022 (AssocTable.fork 2147489794 node023 node024))) (AssocTable.fork 2147521027 (AssocTable.fork 2147510275 node025 node026) (AssocTable.fork 2147532805 node027 (AssocTable.fork 2147551748 node028 node029)))) (AssocTable.fork 2147750660 (AssocTable.fork 2147619846 (AssocTable.fork 2147589382 node030 node031) (AssocTable.fork 2147654149 node032 (AssocTable.fork 2147696643 node033 node034))) (AssocTable.fork 2148009475 (AssocTable.fork 2147812355 node035 (AssocTable.fork 2147880964 node036 node037)) (AssocTable.fork 2148048899 node038 (AssocTable.fork 2148206596 node039 node040))))))

end UnitDistance.Ihara.Nine.Raw
