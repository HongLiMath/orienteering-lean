import Orienteering.BinaryClockReplay

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}

open Growth.Param (Cursor Term)
variable {c₀ : Cursor V}

variable {z : Clock V}

def execute (T : Tables V) (k b j H : Nat) (flags : List V)
    (q : Fraction) (n : Nat) (p : Fraction) :=
  let w := capacity k b j H
  let z := seedState T k j flags p
  let a := replay T k w ⟨z.out,q⟩ n
  (⟨a.out,z.work+a.work+16*(k+H+1)⟩ : Eval _)

def executeCost (k b j H : Nat) :=
  fillCost k (depositCost k j)+replayCost k (capacity k b j H) H+16*(k+H+1)

theorem execute_spec (h : Data k T I B) (a : Flags k flags A) (tc : Holds b q t)
    (hp : Holds j p x) (l : n ≤ H) :
    let z := execute T k b j H flags q n p
    FitsClock I (capacity k b j H) z.out (Param.execute I A t n x) ∧
    z.work ≤ executeCost k b j H := by
  obtain ⟨D,f,u⟩ := start_track h A tc.size hp.size l
  obtain ⟨v,c⟩ := initialize_spec h a hp
  have y : AtClock I ⟨(seedState T k j flags p).out,q⟩ ⟨Growth.start I A x,t⟩ :=
    ⟨v,tc.rep⟩
  obtain ⟨g,d⟩ := y.replay_spec h f u
  have m : replayCost k (capacity k b j H) n ≤ replayCost k (capacity k b j H) H :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _
  exact ⟨g,Nat.add_le_add_right (Nat.add_le_add c (Nat.le_trans d m)) _⟩

end Forest

end Orienteering.Binary
