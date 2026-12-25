module

public import UnitDistance.Ihara.Nine.Data
public import UnitDistance.Ihara.Nine.Signatures.DoubleData
public import UnitDistance.Ihara.Nine.Signatures.SideData
public import UnitDistance.Ihara.Nine.Raw.Data
public import UnitDistance.Ihara.Nine.Coordinate.Test
import UnitDistance.Ihara.Nine.Raw.Match
import UnitDistance.Ihara.Nine.Raw.Template

@[expose] public section

namespace UnitDistance.Ihara.Nine
open Coordinate

private def block : Nat → Nat → Nat → Nat → Bool
  | 0, 0, 0, 1
  | 0, 0, 0, 4
  | 0, 0, 0, 5
  | 0, 0, 0, 6
  | 0, 0, 1, 0
  | 0, 0, 1, 1
  | 0, 0, 1, 2
  | 0, 0, 1, 6
  | 0, 0, 4, 4
  | 0, 0, 5, 5
  | 0, 0, 6, 6
  | 0, 1, 0, 0
  | 0, 1, 0, 1
  | 0, 1, 0, 3
  | 0, 1, 0, 4
  | 0, 1, 0, 5
  | 0, 1, 0, 6
  | 0, 1, 1, 0
  | 0, 1, 1, 1
  | 0, 1, 1, 2
  | 0, 1, 2, 3
  | 0, 1, 6, 6
  | 0, 2, 2, 3
  | 0, 3, 3, 4
  | 0, 4, 4, 5
  | 0, 5, 5, 6
  | 0, 6, 6, 1
  | 1, 0, 0, 0
  | 1, 0, 0, 1
  | 1, 0, 1, 0
  | 1, 0, 1, 1
  | 1, 0, 3, 3
  | 1, 0, 4, 4
  | 1, 0, 5, 5
  | 1, 0, 6, 6
  | 1, 1, 0, 0
  | 1, 1, 0, 1
  | 1, 1, 0, 6
  | 1, 1, 1, 0
  | 1, 1, 2, 3
  | 1, 2, 3, 4
  | 1, 6, 5, 5
  | 1, 6, 6, 0
  | 2, 0, 0, 1
  | 2, 2, 0, 0
  | 2, 2, 3, 4
  | 2, 3, 4, 5
  | 3, 3, 4, 5
  | 3, 4, 5, 6
  | 4, 0, 0, 0
  | 4, 4, 0, 0
  | 4, 4, 5, 6
  | 4, 5, 6, 1
  | 5, 0, 0, 0
  | 5, 4, 4, 0
  | 5, 5, 0, 0
  | 5, 5, 6, 1
  | 5, 6, 1, 0
  | 5, 6, 1, 1
  | 5, 6, 1, 6
  | 6, 0, 0, 0
  | 6, 0, 1, 1
  | 6, 1, 0, 0
  | 6, 1, 0, 6
  | 6, 1, 1, 0
  | 6, 1, 6, 6
  | 6, 5, 4, 4
  | 6, 5, 5, 0
  | 6, 6, 0, 0
  | 6, 6, 0, 1
  | 6, 6, 1, 0
  | 6, 6, 1, 1 => true
  | _, _, _, _ => false

private def viable : List Nat → Bool
  | a :: b :: c :: d :: w => block a b c d && viable (b :: c :: d :: w)
  | _ => true

private def reduced : Nat → Nat → List (List Nat)
  | 0, 0 => [[0,1,0,0,1],
      [1,0,0,1,0],
      [0,1,1,0,0],
      [1,1,0,0,0],
      [0,1,0,1,1,1],
      [1,0,0,1,1,1],
      [1,1,0,0,1,1],
      [1,0,1,1,1,0],
      [2,2,0,0,1,0],
      [1,1,1,0,1,1,1],
      [2,2,0,0,1,1,1]]
  | 0, 1 => [[0,0,1,1,1],
      [1,0,0,1,1],
      [1,1,0,0,1],
      [1,1,1,0,0],
      [2,2,0,0,1,1]]
  | 0, 2 => [[2,2,0,0,1,2]]
  | 3, 3 => [[1,0,3,3,4,5,6,1,6]]
  | 3, 4 => [[3,3,4,5,6,1,0,0,1],
      [0,1,0,3,3,4,5,6,1],
      [1,0,3,3,4,5,6,1,0],
      [3,3,4,5,6,1,1,0,0]]
  | 3, 5 => [[1,0,3,3,4,5,6,1,1]]
  | 4, 2 => [[1,0,4,4,5,6,1,6],
      [0,4,4,5,6,1,0,0,1],
      [0,0,1,0,4,4,5,6,1],
      [1,0,0,0,4,4,5,6,1],
      [0,1,0,4,4,5,6,1,0],
      [0,4,4,5,6,1,1,0,0],
      [1,1,0,0,0,4,4,5,6],
      [6,1,0,0,1,0,4,4,5],
      [6,1,1,0,0,0,4,4,5]]
  | 4, 3 => [[6,5,4,4,0,0,0],
      [0,0,0,4,4,5,6],
      [4,4,5,6,1,0,0,1],
      [0,1,0,4,4,5,6,1],
      [1,0,4,4,5,6,1,0],
      [4,4,5,6,1,1,0,0],
      [0,1,0,0,1,0,4,4,5],
      [0,1,1,0,0,0,4,4,5]]
  | 4, 4 => [[1,0,4,4,5,6,1,1],
      [5,4,4,0,0,0,1,1,1]]
  | 5, 0 => [[0,0,1,0,5,5,6,1,6],
      [6,1,0,0,1,0,5,5,6],
      [6,1,1,0,0,0,5,5,6],
      [6,6,1,0,0,1,0,5,5],
      [6,6,1,1,0,0,0,5,5]]
  | 5, 1 => [[1,0,5,5,6,1,6],
      [0,5,5,6,1,0,0,1],
      [1,6,5,5,0,0,0,1],
      [0,0,1,0,5,5,6,1],
      [1,0,0,0,5,5,6,1],
      [0,1,0,5,5,6,1,0],
      [0,5,5,6,1,1,0,0],
      [1,1,0,0,0,5,5,6],
      [6,1,0,0,1,0,5,5],
      [6,1,1,0,0,0,5,5],
      [1,0,1,0,5,5,6,1,1],
      [1,1,0,1,0,5,5,6,1],
      [5,6,1,0,0,1,0,6,6],
      [5,6,1,1,0,0,0,6,6]]
  | 5, 2 => [[6,5,5,0,0,0],
      [0,0,0,5,5,6],
      [5,5,6,1,0,0,1],
      [0,1,0,5,5,6,1],
      [1,0,5,5,6,1,0],
      [5,5,6,1,1,0,0],
      [0,1,0,0,1,0,5,5],
      [0,1,1,0,0,0,5,5],
      [1,1,1,0,0,1,0,5,5]]
  | 5, 3 => [[1,0,5,5,6,1,1],
      [5,5,0,0,0,1,1,1]]
  | 6, 0 => [[6,1,6,6,0,1],
      [6,1,0,6,6,1],
      [6,1,1,0,6,6],
      [0,6,6,1,0,0,1],
      [1,6,6,0,0,0,1],
      [0,0,1,6,6,0,1],
      [0,0,1,0,6,6,1],
      [1,0,0,0,6,6,1],
      [0,1,0,6,6,1,0],
      [0,6,6,1,1,0,0],
      [1,0,0,1,6,6,0],
      [6,1,0,0,1,0,6],
      [6,1,1,0,0,0,6],
      [0,0,1,1,0,6,6],
      [1,1,0,0,0,6,6],
      [1,0,1,0,6,6,1,1],
      [1,0,1,1,0,6,6,1],
      [1,1,0,1,0,6,6,1],
      [1,1,1,0,6,6,1,0],
      [6,1,0,0,1,0,0,0],
      [2,2,0,0,1,6,6,0],
      [1,1,0,1,1,0,6,6],
      [6,1,0,0,1,0,0,1,1],
      [6,1,0,0,1,1,1,0,0],
      [0,0,1,0,0,1,0,0,0],
      [0,0,1,1,1,0,0,1,6],
      [0,1,0,1,1,0,0,1,6],
      [1,0,0,1,1,0,0,1,6],
      [0,1,1,0,1,0,0,1,6],
      [0,1,1,1,0,0,0,1,6],
      [1,0,1,0,0,1,1,0,6],
      [1,1,0,0,1,0,1,0,6],
      [0,1,1,1,0,0,1,0,6],
      [1,0,1,1,0,0,1,0,6],
      [1,1,1,0,0,0,1,0,6]]
  | 6, 1 => [[6,6,0,0,0],
      [0,0,0,6,6],
      [6,6,1,0,0,1],
      [0,1,6,6,0,1],
      [0,1,0,6,6,1],
      [1,0,6,6,1,0],
      [6,6,1,1,0,0],
      [1,0,0,1,6,6],
      [0,1,1,0,6,6],
      [1,6,6,0,1,1,1],
      [1,1,0,6,6,1,1],
      [6,1,0,0,1,0,0],
      [6,0,1,1,0,0,0],
      [0,0,1,0,0,1,6],
      [0,1,0,0,1,0,6],
      [0,1,1,0,0,0,6],
      [2,2,0,0,1,6,6],
      [6,1,1,0,0,1,0,1],
      [6,1,1,0,1,0,0,1],
      [6,1,1,0,1,1,0,0],
      [0,1,1,1,0,0,1,6],
      [1,0,1,1,0,0,1,6],
      [1,1,0,1,0,0,1,6],
      [1,1,1,0,0,0,1,6],
      [0,1,0,1,1,1,0,6],
      [1,1,1,0,0,1,0,6],
      [6,1,1,0,1,0,1,1,1],
      [0,0,1,0,1,0,0,1,1],
      [0,1,0,0,1,0,0,1,1],
      [1,0,0,0,1,0,0,1,1],
      [6,1,1,0,1,1,1,0,1],
      [0,0,1,1,0,0,1,0,1],
      [1,0,0,1,0,0,1,0,1],
      [0,0,1,0,1,1,0,0,1],
      [1,0,0,0,1,1,0,0,1],
      [0,0,1,1,0,1,0,0,1],
      [1,0,1,0,0,1,0,0,1],
      [1,1,0,0,0,1,0,0,1],
      [0,0,1,1,1,0,0,0,1],
      [1,0,0,1,1,0,0,0,1],
      [1,1,0,0,1,0,0,0,1],
      [0,1,0,1,0,0,1,1,0],
      [1,0,0,1,0,0,1,1,0],
      [0,1,1,0,0,1,0,1,0],
      [0,0,1,1,1,0,0,1,0],
      [0,1,0,1,1,0,0,1,0],
      [1,0,0,1,1,0,0,1,0],
      [0,1,1,0,1,0,0,1,0],
      [0,1,1,1,0,0,0,1,0],
      [0,1,0,0,1,1,1,0,0],
      [0,0,1,1,0,1,1,0,0],
      [1,0,1,0,0,1,1,0,0],
      [1,1,0,0,0,1,1,0,0],
      [1,1,0,0,1,0,1,0,0],
      [0,1,1,1,0,0,1,0,0],
      [1,0,1,1,0,0,1,0,0],
      [1,1,1,0,0,0,1,0,0],
      [0,1,1,0,1,1,0,0,0],
      [1,1,1,0,1,1,1,0,6]]
  | 6, 2 => [[6,6,0,1,1,1],
      [1,6,6,0,1,1],
      [1,0,6,6,1,1],
      [1,1,0,6,6,1],
      [1,1,1,0,6,6],
      [6,0,0,0,1,1,1],
      [6,1,1,0,0,1,1,1],
      [0,0,1,1,0,0,1,1,1],
      [1,0,0,1,0,0,1,1,1],
      [1,0,0,1,1,0,0,1,1],
      [1,1,0,0,1,0,0,1,1],
      [1,1,0,0,1,1,0,0,1],
      [1,1,1,0,0,1,0,0,1],
      [1,1,1,0,0,1,1,0,0]]
  | _, _ => []


private def redBucketInner : Nat → Nat → Nat → List (List Nat × Nat)
  | 5, 0, 0 => [([0,0,1,1,1], 2), ([0,0,0,6,6], 38)]
  | 5, 0, 1 => [([0,1,0,0,1], 1), ([0,1,1,0,0], 1)]
  | 5, 1, 0 => [([1,0,0,1,0], 1), ([1,0,0,1,1], 2)]
  | 5, 1, 1 => [([1,1,0,0,0], 1), ([1,1,0,0,1], 2), ([1,1,1,0,0], 2)]
  | 5, 6, 6 => [([6,6,0,0,0], 38)]
  | 6, 0, 0 => [([0,0,0,5,5,6], 33)]
  | 6, 0, 1 => [([0,1,0,1,1,1], 1), ([0,1,6,6,0,1], 38), ([0,1,0,6,6,1], 38), ([0,1,1,0,6,6], 38)]
  | 6, 1, 0 => [([1,0,0,1,1,1], 1), ([1,0,1,1,1,0], 1), ([1,0,6,6,1,0], 38), ([1,0,0,1,6,6], 38), ([1,0,6,6,1,1], 39)]
  | 6, 1, 1 => [([1,1,0,0,1,1], 1), ([1,1,0,6,6,1], 39), ([1,1,1,0,6,6], 39)]
  | 6, 1, 6 => [([1,6,6,0,1,1], 39)]
  | 6, 2, 2 => [([2,2,0,0,1,0], 1), ([2,2,0,0,1,1], 2), ([2,2,0,0,1,2], 3)]
  | 6, 6, 1 => [([6,1,6,6,0,1], 37), ([6,1,0,6,6,1], 37), ([6,1,1,0,6,6], 37)]
  | 6, 6, 5 => [([6,5,5,0,0,0], 33)]
  | 6, 6, 6 => [([6,6,1,0,0,1], 38), ([6,6,1,1,0,0], 38), ([6,6,0,1,1,1], 39)]
  | 7, 0, 0 => [([0,0,0,4,4,5,6], 28), ([0,0,1,6,6,0,1], 37), ([0,0,1,0,6,6,1], 37), ([0,0,1,1,0,6,6], 37), ([0,0,1,0,0,1,6], 38)]
  | 7, 0, 1 => [([0,1,0,5,5,6,1], 33), ([0,1,0,6,6,1,0], 37), ([0,1,0,0,1,0,6], 38), ([0,1,1,0,0,0,6], 38)]
  | 7, 0, 6 => [([0,6,6,1,0,0,1], 37), ([0,6,6,1,1,0,0], 37)]
  | 7, 1, 0 => [([1,0,5,5,6,1,6], 32), ([1,0,5,5,6,1,0], 33), ([1,0,5,5,6,1,1], 34), ([1,0,0,0,6,6,1], 37), ([1,0,0,1,6,6,0], 37)]
  | 7, 1, 1 => [([1,1,1,0,1,1,1], 1), ([1,1,0,0,0,6,6], 37), ([1,1,0,6,6,1,1], 38)]
  | 7, 1, 6 => [([1,6,6,0,0,0,1], 37), ([1,6,6,0,1,1,1], 38)]
  | 7, 2, 2 => [([2,2,0,0,1,1,1], 1), ([2,2,0,0,1,6,6], 38)]
  | 7, 5, 5 => [([5,5,6,1,0,0,1], 33), ([5,5,6,1,1,0,0], 33)]
  | 7, 6, 0 => [([6,0,1,1,0,0,0], 38), ([6,0,0,0,1,1,1], 39)]
  | 7, 6, 1 => [([6,1,0,0,1,0,6], 37), ([6,1,1,0,0,0,6], 37), ([6,1,0,0,1,0,0], 38)]
  | 7, 6, 5 => [([6,5,4,4,0,0,0], 28)]
  | 8, 0, 0 => [([0,0,1,0,5,5,6,1], 32)]
  | 8, 0, 1 => [([0,1,0,4,4,5,6,1], 28), ([0,1,0,5,5,6,1,0], 32), ([0,1,0,0,1,0,5,5], 33), ([0,1,1,0,0,0,5,5], 33), ([0,1,1,1,0,0,1,6], 38), ([0,1,0,1,1,1,0,6], 38)]
  | 8, 0, 5 => [([0,5,5,6,1,0,0,1], 32), ([0,5,5,6,1,1,0,0], 32)]
  | 8, 1, 0 => [([1,0,4,4,5,6,1,6], 27), ([1,0,4,4,5,6,1,0], 28), ([1,0,4,4,5,6,1,1], 29), ([1,0,0,0,5,5,6,1], 32), ([1,0,1,0,6,6,1,1], 37), ([1,0,1,1,0,6,6,1], 37), ([1,0,1,1,0,0,1,6], 38)]
  | 8, 1, 1 => [([1,1,0,0,0,5,5,6], 32), ([1,1,0,1,0,6,6,1], 37), ([1,1,1,0,6,6,1,0], 37), ([1,1,0,1,1,0,6,6], 37), ([1,1,0,1,0,0,1,6], 38), ([1,1,1,0,0,0,1,6], 38), ([1,1,1,0,0,1,0,6], 38)]
  | 8, 1, 6 => [([1,6,5,5,0,0,0,1], 32)]
  | 8, 2, 2 => [([2,2,0,0,1,6,6,0], 37)]
  | 8, 4, 4 => [([4,4,5,6,1,0,0,1], 28), ([4,4,5,6,1,1,0,0], 28)]
  | 8, 5, 5 => [([5,5,0,0,0,1,1,1], 34)]
  | 8, 6, 1 => [([6,1,0,0,1,0,5,5], 32), ([6,1,1,0,0,0,5,5], 32), ([6,1,0,0,1,0,0,0], 37), ([6,1,1,0,0,1,0,1], 38), ([6,1,1,0,1,0,0,1], 38), ([6,1,1,0,1,1,0,0], 38), ([6,1,1,0,0,1,1,1], 39)]
  | 9, 0, 0 => [([0,0,1,0,4,4,5,6,1], 27), ([0,0,1,0,5,5,6,1,6], 31), ([0,0,1,0,0,1,0,0,0], 37), ([0,0,1,1,1,0,0,1,6], 37), ([0,0,1,0,1,0,0,1,1], 38), ([0,0,1,1,0,0,1,0,1], 38), ([0,0,1,0,1,1,0,0,1], 38), ([0,0,1,1,0,1,0,0,1], 38), ([0,0,1,1,1,0,0,0,1], 38), ([0,0,1,1,1,0,0,1,0], 38), ([0,0,1,1,0,1,1,0,0], 38), ([0,0,1,1,0,0,1,1,1], 39)]
  | 9, 0, 1 => [([0,1,0,3,3,4,5,6,1], 23), ([0,1,0,4,4,5,6,1,0], 27), ([0,1,0,0,1,0,4,4,5], 28), ([0,1,1,0,0,0,4,4,5], 28), ([0,1,0,1,1,0,0,1,6], 37), ([0,1,1,0,1,0,0,1,6], 37), ([0,1,1,1,0,0,0,1,6], 37), ([0,1,1,1,0,0,1,0,6], 37), ([0,1,0,0,1,0,0,1,1], 38), ([0,1,0,1,0,0,1,1,0], 38), ([0,1,1,0,0,1,0,1,0], 38), ([0,1,0,1,1,0,0,1,0], 38), ([0,1,1,0,1,0,0,1,0], 38), ([0,1,1,1,0,0,0,1,0], 38), ([0,1,0,0,1,1,1,0,0], 38), ([0,1,1,1,0,0,1,0,0], 38), ([0,1,1,0,1,1,0,0,0], 38)]
  | 9, 0, 4 => [([0,4,4,5,6,1,0,0,1], 27), ([0,4,4,5,6,1,1,0,0], 27)]
  | 9, 1, 0 => [([1,0,3,3,4,5,6,1,6], 22), ([1,0,3,3,4,5,6,1,0], 23), ([1,0,3,3,4,5,6,1,1], 24), ([1,0,0,0,4,4,5,6,1], 27), ([1,0,1,0,5,5,6,1,1], 32), ([1,0,0,1,1,0,0,1,6], 37), ([1,0,1,0,0,1,1,0,6], 37), ([1,0,1,1,0,0,1,0,6], 37), ([1,0,0,0,1,0,0,1,1], 38), ([1,0,0,1,0,0,1,0,1], 38), ([1,0,0,0,1,1,0,0,1], 38), ([1,0,1,0,0,1,0,0,1], 38), ([1,0,0,1,1,0,0,0,1], 38), ([1,0,0,1,0,0,1,1,0], 38), ([1,0,0,1,1,0,0,1,0], 38), ([1,0,1,0,0,1,1,0,0], 38), ([1,0,1,1,0,0,1,0,0], 38), ([1,0,0,1,0,0,1,1,1], 39), ([1,0,0,1,1,0,0,1,1], 39)]
  | 9, 1, 1 => [([1,1,0,0,0,4,4,5,6], 27), ([1,1,0,1,0,5,5,6,1], 32), ([1,1,1,0,0,1,0,5,5], 33), ([1,1,0,0,1,0,1,0,6], 37), ([1,1,1,0,0,0,1,0,6], 37), ([1,1,0,0,0,1,0,0,1], 38), ([1,1,0,0,1,0,0,0,1], 38), ([1,1,0,0,0,1,1,0,0], 38), ([1,1,0,0,1,0,1,0,0], 38), ([1,1,1,0,0,0,1,0,0], 38), ([1,1,1,0,1,1,1,0,6], 38), ([1,1,0,0,1,0,0,1,1], 39), ([1,1,0,0,1,1,0,0,1], 39), ([1,1,1,0,0,1,0,0,1], 39), ([1,1,1,0,0,1,1,0,0], 39)]
  | 9, 3, 3 => [([3,3,4,5,6,1,0,0,1], 23), ([3,3,4,5,6,1,1,0,0], 23)]
  | 9, 5, 4 => [([5,4,4,0,0,0,1,1,1], 29)]
  | 9, 5, 6 => [([5,6,1,0,0,1,0,6,6], 32), ([5,6,1,1,0,0,0,6,6], 32)]
  | 9, 6, 1 => [([6,1,0,0,1,0,4,4,5], 27), ([6,1,1,0,0,0,4,4,5], 27), ([6,1,0,0,1,0,5,5,6], 31), ([6,1,1,0,0,0,5,5,6], 31), ([6,1,0,0,1,0,0,1,1], 37), ([6,1,0,0,1,1,1,0,0], 37), ([6,1,1,0,1,0,1,1,1], 38), ([6,1,1,0,1,1,1,0,1], 38)]
  | 9, 6, 6 => [([6,6,1,0,0,1,0,5,5], 31), ([6,6,1,1,0,0,0,5,5], 31)]
  | _, _, _ => []

private def redBucket (l a b : Nat) : List (List Nat × Nat) :=
  if l < 10 ∧ a < 7 ∧ b < 7 then redBucketInner l a b else []


private def lookupOwner (u : List Nat) : List (List Nat × Nat) → Nat
  | [] => 0
  | (w, k) :: ws => if w = u then k else lookupOwner u ws

private theorem lookupOwner_mem {u : List Nat} {L : List (List Nat × Nat)} {k : Nat}
    (hk : k ≠ 0) (h : lookupOwner u L = k) : (u, k) ∈ L := by
  induction L with
  | nil => simp [lookupOwner] at h; exact absurd h.symm hk
  | cons p ps ih =>
    rcases p with ⟨w, m⟩
    simp only [lookupOwner] at h
    split_ifs at h with hw
    · subst hw; subst h; simp
    · exact List.mem_cons_of_mem _ (ih h)

private def redOwner : List Nat → Nat
  | u@(a :: b :: _) => lookupOwner u (redBucket u.length a b)
  | _ => 0

private theorem buckets_sound :
    ∀ l ∈ List.range 10, ∀ a ∈ List.range 7, ∀ b ∈ List.range 7,
      ∀ p ∈ redBucket l a b, p.1 ∈ reduced ((p.2 - 1) / 6) ((p.2 - 1) % 6) := by
  decide +kernel

private theorem redOwner_sound (u : List Nat) (s j : Nat) (hs : s < 7) (hj : j < 6)
    (h : redOwner u = s * 6 + j + 1) : u ∈ reduced s j := by
  cases u with
  | nil => simp [redOwner] at h
  | cons a t =>
    cases t with
    | nil => simp [redOwner] at h
    | cons b r =>
      have hmem : (a :: b :: r, s * 6 + j + 1) ∈ redBucket (a :: b :: r).length a b :=
        lookupOwner_mem (by omega) h
      have hbound : (a :: b :: r).length < 10 ∧ a < 7 ∧ b < 7 := by
        by_contra hc
        have hemp : redBucket (a :: b :: r).length a b = [] := ite_eq_right hc
        rw [hemp] at hmem
        simp at hmem
      have hsnd := buckets_sound (a :: b :: r).length (List.mem_range.mpr hbound.1)
        a (List.mem_range.mpr hbound.2.1) b (List.mem_range.mpr hbound.2.2) _ hmem
      have h1 : (s * 6 + j + 1 - 1) / 6 = s := by omega
      have h2 : (s * 6 + j + 1 - 1) % 6 = j := by omega
      change a :: b :: r ∈ reduced ((s * 6 + j + 1 - 1) / 6) ((s * 6 + j + 1 - 1) % 6) at hsnd
      rwa [h1, h2] at hsnd

private theorem redOwner_complete :
    ∀ s ∈ List.range 7, ∀ j ∈ List.range 6, ∀ u ∈ reduced s j, redOwner u = s * 6 + j + 1 := by
  decide +kernel

private theorem reduced_nodup :
    ∀ s ∈ List.range 7, ∀ j ∈ List.range 6, (reduced s j).Nodup := by
  decide +kernel

private theorem reduced_count_eq (s j : Nat) (hs : s < 7) (hj : j < 6) (u : List Nat) :
    (reduced s j).count u = if redOwner u == s * 6 + j + 1 then 1 else 0 := by
  by_cases hm : u ∈ reduced s j
  · have ho : redOwner u = s * 6 + j + 1 :=
      redOwner_complete s (List.mem_range.mpr hs) j (List.mem_range.mpr hj) u hm
    have hc : (reduced s j).count u = 1 :=
      List.count_eq_one_of_mem (reduced_nodup s (List.mem_range.mpr hs) j (List.mem_range.mpr hj)) hm
    simp [hc, ho]
  · have hne : redOwner u ≠ s * 6 + j + 1 := fun heq => hm (redOwner_sound u s j hs hj heq)
    have hc : (reduced s j).count u = 0 := List.count_eq_zero.mpr hm
    simp [hc, hne]

private def partOwner (a b w : List Nat) : Nat :=
  if a.length + b.length ≤ w.length ∧ w.take a.length = a ∧ w.drop (w.length - b.length) = b
  then redOwner ((w.drop a.length).take (w.length - (a.length + b.length)))
  else 0

private theorem part_reduced_eq (s j : Nat) (hs : s < 7) (hj : j < 6) (a b w : List Nat) :
    part (reduced s j) a b w = if partOwner a b w = s * 6 + j + 1 then 1 else 0 := by
  unfold part partOwner
  split_ifs with h1 h2
  · rw [reduced_count_eq s j hs hj]; simp [h2]
  · rw [reduced_count_eq s j hs hj]; simp [h2]
  · omega
  · rfl

private theorem count_if_eq (os : List Nat) (k : Nat) (hk : k ≠ 0) :
    (os.map (fun x => if x = k then 1 else 0)).sum = (os.filter (· != 0)).count k := by
  induction os with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = k
    · subst hx
      have hne : (x != 0) = true := by simp [hk]
      simp [hne, ih, Nat.add_comm]
    · by_cases hz : x = 0
      · subst hz; simp [hx, ih]
      · have hne : (x != 0) = true := by simp [hz]
        simp [hx, hne, ih]

private def ownersParity (W : List (List Nat)) (a b : List Nat) : Bool :=
  let os := W.map (partOwner a b) |>.filter (· != 0)
  os.all fun k => (os.count k) % 2 == 0

private theorem cancel_of_ownersParity (W : List (List Nat)) (d s j : Nat) (hs : s < 7) (hj : j < 6)
    (h : W.all (fun w =>
      (List.range (d + 1 - 4)).all fun a =>
        (List.range (d - a + 1 - 4)).all fun b =>
          ownersParity W (w.take a) (w.drop (d - b))) = true) :
    cancel W (reduced s j) d := by
  intro w hw a ha b hb
  simp only [List.all_eq_true] at h
  have hp := h w hw a ha b hb
  unfold ownersParity at hp
  simp only [List.all_eq_true, beq_iff_eq] at hp
  have hmap : W.map (part (reduced s j) (w.take a) (w.drop (d - b))) =
      (W.map (partOwner (w.take a) (w.drop (d - b)))).map (fun x => if x = s * 6 + j + 1 then 1 else 0) := by
    simp [List.map_map, Function.comp_def, part_reduced_eq s j hs hj]
  rw [hmap, count_if_eq _ (s * 6 + j + 1) (by omega)]
  by_cases hmem : s * 6 + j + 1 ∈ (W.map (partOwner (w.take a) (w.drop (d - b)))).filter (· != 0)
  · exact hp _ hmem
  · simp [List.count_eq_zero.mpr hmem]

private def probeCheckAll (W : List (List Nat)) (d : Nat) : Bool :=
  W.all fun w =>
    (List.range (d + 1 - 4)).all fun a =>
      (List.range (d - a + 1 - 4)).all fun b =>
        ownersParity W (w.take a) (w.drop (d - b))

private theorem double_check_all_ok :
    ∀ i ∈ List.range 57, probeCheckAll (doubleProbes i) (doubleDeg i) = true := by
  decide +kernel

private theorem side_check_all_ok :
    ∀ i ∈ List.range 37, probeCheckAll (sideProbes i) (sideDeg i) = true := by
  decide +kernel

private theorem filter_eq_0 : ∀ j ∈ List.range 6, (Raw.folded 0 j).filter viable = reduced 0 j := by decide +kernel
private theorem filter_eq_1 : ∀ j ∈ List.range 6, (Raw.folded 1 j).filter viable = reduced 1 j := by decide +kernel
private theorem filter_eq_2 : ∀ j ∈ List.range 6, (Raw.folded 2 j).filter viable = reduced 2 j := by decide +kernel
private theorem filter_eq_3 : ∀ j ∈ List.range 6, (Raw.folded 3 j).filter viable = reduced 3 j := by decide +kernel
private theorem filter_eq_4 : ∀ j ∈ List.range 6, (Raw.folded 4 j).filter viable = reduced 4 j := by decide +kernel
private theorem filter_eq_5 : ∀ j ∈ List.range 6, (Raw.folded 5 j).filter viable = reduced 5 j := by decide +kernel
private theorem filter_eq_6 : ∀ j ∈ List.range 6, (Raw.folded 6 j).filter viable = reduced 6 j := by decide +kernel

private theorem filter_eq : ∀ s ∈ List.range 7, ∀ j ∈ List.range 6,
    (Raw.folded s j).filter viable = reduced s j := by
  intro s hs j hj
  rw [List.mem_range] at hs
  interval_cases s
  · exact filter_eq_0 j hj
  · exact filter_eq_1 j hj
  · exact filter_eq_2 j hj
  · exact filter_eq_3 j hj
  · exact filter_eq_4 j hj
  · exact filter_eq_5 j hj
  · exact filter_eq_6 j hj

private theorem survives_double : ∀ i ∈ List.range 57, ∀ w ∈ doubleProbes i,
    ∀ j ∈ List.range (w.length + 1), ∀ k ∈ List.range (w.length + 1),
    viable ((w.drop j).take k) = true := by decide +kernel

private theorem survives_side : ∀ i ∈ List.range 37, ∀ w ∈ sideProbes i,
    ∀ j ∈ List.range (w.length + 1), ∀ k ∈ List.range (w.length + 1),
    viable ((w.drop j).take k) = true := by decide +kernel

private theorem keep_count (F : List (List Nat)) {u : List Nat} (hu : viable u = true) :
    (F.filter viable).count u = F.count u := by
  induction F with
  | nil => rfl
  | cons w F ih =>
    by_cases h : viable w = true
    · simp [List.count_cons, h, ih]
    · have ne : w ≠ u := fun e => h (by rw [e]; exact hu)
      simp [h, ih, ne]

private theorem keep_of_survives {W : List (List Nat)} {d : Nat}
    (hs : ∀ w ∈ W, ∀ j ∈ List.range (w.length + 1), ∀ k ∈ List.range (w.length + 1),
      viable ((w.drop j).take k) = true)
    (hlen : ∀ w ∈ W, w.length = d) (F : List (List Nat))
    (h : cancel W (F.filter viable) d) : cancel W F d := by
  intro w hw a ha b hb
  have he (v : List Nat) (hv : v ∈ W) :
      part F (w.take a) (w.drop (d - b)) v =
        part (F.filter viable) (w.take a) (w.drop (d - b)) v := by
    unfold part
    split
    · rename_i hl
      symm
      apply keep_count
      apply hs v hv
      · exact List.mem_range.mpr (by simp only [List.length_take, hlen w hw, hlen v hv] at hl ⊢; simp at ha; omega)
      · exact List.mem_range.mpr (by omega)
    · rfl
  have hm : W.map (part F (w.take a) (w.drop (d - b))) =
      W.map (part (F.filter viable) (w.take a) (w.drop (d - b))) :=
    List.map_congr_left he
  rw [hm]
  exact h w hw a ha b hb

theorem double_probes_degree : ∀ i ∈ List.range 57, ∀ w ∈ doubleProbes i, w.length = doubleDeg i := by
  decide +kernel

theorem double_probes_nodup : ∀ i ∈ List.range 57, (doubleProbes i).Nodup := by
  decide +kernel

theorem double_probes_res : ∀ i ∈ List.range 57, ∀ w ∈ doubleProbes i, ∀ a ∈ w, a < 7 := by
  decide +kernel

theorem double_probes_deg_le : ∀ i ∈ List.range 57, doubleDeg i ≤ 9 := by
  decide +kernel

theorem side_probes_degree : ∀ i ∈ List.range 37, ∀ w ∈ sideProbes i, w.length = sideDeg i := by
  decide +kernel

theorem side_probes_nodup : ∀ i ∈ List.range 37, (sideProbes i).Nodup := by
  decide +kernel

theorem side_probes_res : ∀ i ∈ List.range 37, ∀ w ∈ sideProbes i, ∀ a ∈ w, a < 7 := by
  decide +kernel

theorem side_probes_deg_le : ∀ i ∈ List.range 37, sideDeg i ≤ 9 := by
  decide +kernel



private theorem double_cancel_reduced :
    ∀ i ∈ List.range 57, ∀ s ∈ List.range 7, ∀ j ∈ List.range 6,
    cancel (doubleProbes i) (reduced s j) (doubleDeg i) := fun i hi s hs j hj =>
  cancel_of_ownersParity (doubleProbes i) (doubleDeg i) s j (List.mem_range.mp hs) (List.mem_range.mp hj)
    (double_check_all_ok i hi)

private theorem side_cancel_reduced :
    ∀ i ∈ List.range 37, ∀ s ∈ List.range 7, ∀ j ∈ List.range 6,
    cancel (sideProbes i) (reduced s j) (sideDeg i) := fun i hi s hs j hj =>
  cancel_of_ownersParity (sideProbes i) (sideDeg i) s j (List.mem_range.mp hs) (List.mem_range.mp hj)
    (side_check_all_ok i hi)

theorem double_probes_valid {i : Nat} (hi : i < 57) {s j : Nat} (hs : s < 7) (hj : j < 6) :
    cancel (doubleProbes i) (Raw.folded s j) (doubleDeg i) := by
  apply keep_of_survives (survives_double i (List.mem_range.mpr hi))
    (double_probes_degree i (List.mem_range.mpr hi))
  rw [filter_eq s (List.mem_range.mpr hs) j (List.mem_range.mpr hj)]
  exact double_cancel_reduced i (List.mem_range.mpr hi) s (List.mem_range.mpr hs) j (List.mem_range.mpr hj)

theorem side_probes_valid {i : Nat} (hi : i < 37) {s j : Nat} (hs : s < 7) (hj : j < 6) :
    cancel (sideProbes i) (Raw.folded s j) (sideDeg i) := by
  apply keep_of_survives (survives_side i (List.mem_range.mpr hi))
    (side_probes_degree i (List.mem_range.mpr hi))
  rw [filter_eq s (List.mem_range.mpr hs) j (List.mem_range.mpr hj)]
  exact side_cancel_reduced i (List.mem_range.mpr hi) s (List.mem_range.mpr hs) j (List.mem_range.mpr hj)

end UnitDistance.Ihara.Nine
