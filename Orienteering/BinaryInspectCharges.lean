import Orienteering.BinaryZoneTable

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
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}
variable {R : ZoneTable V}

theorem filter_pair {X Y : Type} {us : List X} {vs : List Y}
    {d : X → Bool} {a : Y → Bool} {P : X → Y → Prop} (h : Paired P us vs)
    (e : ∀ x y, P x y → d x = a y) :
    Paired P (us.filter d) (vs.filter a) := by
  induction h with
  | nil => exact .nil
  | cons z _ ih =>
    simp only [List.filter_cons,e _ _ z]
    split
    · exact .cons z ih
    · exact ih

def inspectCost (k n : Nat) :=
  (n+(k+1)*(k+1)+1)*(32*(k+1)*(k*k+k+1)+24)

def inspect (T : Tables V) (k : Nat) (R : ZoneTable V)
    (qs : List (V × V)) (zs : List (Charge V)) :=
  let ls := (zs.filter (free qs)).filter (accepts T R)
  (⟨ls,zs.length*inspectCost k qs.length+8*(qs.length+zs.length+1)⟩ : Eval _)

def testCost (k n m : Nat) := m*inspectCost k n+8*(n+m+1)

theorem RegionData.inspect_spec (a : RegionData k R Z) (h : Data k T I B)
    (d : Paired (Matches k w) zs bs) (l : qs.length ≤ n) (e : bs.length ≤ m) :
    Paired (Matches k w) (inspect T k R qs zs).out
      ((bs.filter (Discount.free qs)).filter (Zone.acceptsBlock I Z)) ∧
    (inspect T k R qs zs).work ≤ testCost k n m := by
  have c : inspectCost k qs.length ≤ inspectCost k n :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right l _) 1)
  have len := Nat.le_trans (Nat.le_of_eq d.length) e
  have r := filter_pair (d := free qs) (a := Discount.free qs) d (fun _ _ z => z.free_eq qs)
  exact ⟨filter_pair r (fun _ _ z => a.accepts_eq h z),Nat.add_le_add
    (Nat.mul_le_mul len c) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add l len)))⟩

end Flow

end Orienteering.Binary
