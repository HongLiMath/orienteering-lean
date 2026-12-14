import Orienteering.BinaryInitialize

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}


def gapBits (k w : Nat) := k+w+1+w+1
def bidBits (k w : Nat) := gapBits k w+1

def slack (T : Tables V) (k w : Nat) (r : Snapshot V) (x y : V) :=
  let z := gapBits k w
  let d := lookup k (x,y) T.dist
  let a := rsub (z+1) d.out (r.atV x).age
  let b := rsub (z+1) a.out (r.atV y).age
  (⟨b.out,d.work+a.work+b.work+2*scan k r+8⟩ : Eval _)

def slackCost (k w : Nat) :=
  let c := addCost (gapBits k w+1)+2
  readCost k + c + c + 2*scanCost k w+8

theorem View.slack_holds (a : View I r s) (h : Data k T I B) (f : Bound w s) (x y : V) :
    Holds (gapBits k w) (slack T k w r x y).out (s.gap I x y) := by
  have c := (h.dist_holds x y).sub (a.age f x)
    (by unfold gapBits; omega : k+w+1 ≤ gapBits k w)
  simp only [slack,State.gap]
  exact c.sub (a.age f y) (Nat.le_refl (gapBits k w))

theorem View.slack_work (a : View I r s) (h : Data k T I B) (f : Bound w s) (x y : V) :
    (slack T k w r x y).work ≤ slackCost k w := by
  have g := a.scan_work h f
  simp only [slack,slackCost]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (h.dist_work x y) (rsub_work ..)) (rsub_work ..)) (Nat.mul_le_mul_left _ g)) 8

def half (w : Nat) (p : Fraction) := rdiv (w+1+1) p (input 1 2)

theorem half_holds (a : Holds w p x) : Holds (w+1) (half w p).out (x/2) :=
  a.div (Holds.of_input Size.two) (Nat.le_refl _)

theorem half_work (w : Nat) (p : Fraction) : (half w p).work ≤ cost (w+1+1) :=
  Op.work .div _ p (input 1 2)

abbrev Bid (V : Type) := Fraction × Event V

structure MatchesBid (w : Nat) (x : Bid V) (y : Growth.Offer V) : Prop where
  amount : Holds w x.1 y.1
  event : x.2 = y.2

inductive Maybe {U W : Type} (P : U → W → Prop) : Option U → Option W → Prop where
  | none : Maybe P none none
  | some {x : U} {y : W} : P x y → Maybe P (some x) (some y)

end Forest

end Orienteering.Binary
