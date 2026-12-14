import Orienteering.BinaryGrowthPairs

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}

structure Charge (V : Type) where
  members : List V
  weight : Fraction

structure Matches (k w : Nat) (a : Charge V) (s : Block V) : Prop where
  mask : Flags k a.members s.mask
  weight : Holds w a.weight s.weight

def clipZero (w : Nat) (p : Fraction) :=
  let z := atMost (w+1) zero p
  (⟨if z.out then p else zero,z.work+4⟩ : Eval _)

theorem clip_spec (a : Holds w p x) :
    Holds w (clipZero w p).out (Discount.nonnegative x) ∧
    (clipZero w p).work ≤ lessCost (w+1)+6 := by
  simp only [clipZero,Discount.nonnegative,(Holds.zero w).le a]
  constructor
  · split
    · exact a
    · exact Holds.zero _
  · simp only [atMost,less_work]; omega

def mask (T : Tables V) (f : Period V) (v : V) :=
  T.vertices.filter fun u => decide ((f.before.atV u).rep = (f.before.atV v).rep)

theorem mask_eq (h : Data k T I B) (d : AtPeriod I w f g) (v : V) :
    mask T f v = I.vertices.filter (Discount.piece g.before g.move.1 v).mask := by
  simp only [mask,h.vertices,Discount.piece,(d.state.cell _).rep]

def piece (T : Tables V) (k w : Nat) (f : Period V) (v : V) :=
  let d := if f.before.active v then f.move.1 else zero
  let z := clipZero w d
  (⟨Charge.mk (mask T f v) z.out,z.work+4*(k+1)*Forest.scan k f.before+10⟩ : Eval _)

def pieceCost (k w : Nat) := (lessCost (w+1)+6)+4*(k+1)*Forest.scanCost k w+10

theorem piece_spec (h : Data k T I B) (d : AtPeriod I w f g) (v : V) :
    Matches k w (piece T k w f v).out (Discount.piece g.before g.move.1 v) ∧
    (piece T k w f v).work ≤ pieceCost k w := by
  have t : Holds w (if f.before.active v then f.move.1 else zero)
      (g.before.increase g.move.1 v) := by
    simp only [Growth.State.increase,d.state.active]
    split
    · exact d.move.amount
    · exact Holds.zero _
  obtain ⟨u,c⟩ := clip_spec t
  have z := d.state.scan_work h d.size
  simp only [piece,mask_eq h d]
  exact ⟨⟨Forest.flags_list h.size _,u⟩,
    Nat.add_le_add_right (Nat.add_le_add c (Nat.mul_le_mul_left _ z)) _⟩

end Flow

end Orienteering.Binary
