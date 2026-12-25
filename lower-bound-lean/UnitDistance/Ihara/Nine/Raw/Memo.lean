module

public import UnitDistance.Ihara.Nine.Raw.Verify00
public import UnitDistance.Ihara.Nine.Raw.Verify01
public import UnitDistance.Ihara.Nine.Raw.Verify02
public import UnitDistance.Ihara.Nine.Raw.Verify03
public import UnitDistance.Ihara.Nine.Raw.Verify04
public import UnitDistance.Ihara.Nine.Raw.Verify05
public import UnitDistance.Ihara.Nine.Raw.Verify06
public import UnitDistance.Ihara.Nine.Raw.Verify07
import UnitDistance.BinaryTower.TransportOrbit

@[expose] public section

namespace UnitDistance.Ihara.Nine.Raw
open UnitDistance.Ihara.Nine.Identities.Fast

theorem correct : Correct memo :=
  (AssocTable.join 589827 (AssocTable.join 132227 (AssocTable.join 43012 (AssocTable.join 17925 (AssocTable.join 9733 node000_ok node001_ok) (AssocTable.join 25606 node002_ok (AssocTable.join 34307 node003_ok node004_ok))) (AssocTable.join 69634 (AssocTable.join 53893 node005_ok node006_ok) (AssocTable.join 84741 node007_ok (AssocTable.join 101381 node008_ok node009_ok)))) (AssocTable.join 278532 (AssocTable.join 174084 (AssocTable.join 145412 node010_ok node011_ok) (AssocTable.join 200707 node012_ok (AssocTable.join 263172 node013_ok node014_ok))) (AssocTable.join 389126 (AssocTable.join 331783 node015_ok node016_ok) (AssocTable.join 400904 node017_ok (AssocTable.join 527877 node018_ok node019_ok))))) (AssocTable.join 2147565573 (AssocTable.join 2147501444 (AssocTable.join 753670 (AssocTable.join 660485 node020_ok node021_ok) (AssocTable.join 792326 node022_ok (AssocTable.join 2147489794 node023_ok node024_ok))) (AssocTable.join 2147521027 (AssocTable.join 2147510275 node025_ok node026_ok) (AssocTable.join 2147532805 node027_ok (AssocTable.join 2147551748 node028_ok node029_ok)))) (AssocTable.join 2147750660 (AssocTable.join 2147619846 (AssocTable.join 2147589382 node030_ok node031_ok) (AssocTable.join 2147654149 node032_ok (AssocTable.join 2147696643 node033_ok node034_ok))) (AssocTable.join 2148009475 (AssocTable.join 2147812355 node035_ok (AssocTable.join 2147880964 node036_ok node037_ok)) (AssocTable.join 2148048899 node038_ok (AssocTable.join 2148206596 node039_ok node040_ok))))))

end UnitDistance.Ihara.Nine.Raw
