import Orienteering.BinaryElapse

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


def combineAt (k w : Nat) (r : Snapshot V) (x y v : V) :=
  let a := (r.atV x).rep
  let b := (r.atV y).rep
  let old := r.atV v
  let i := r.atV a
  let j := r.atV b
  let sum := radd (w+1) i.cash j.cash
  let name := if old.rep = b then a else old.rep
  let fixed := if v = a then i.fixed || j.fixed else old.fixed
  let cash := if v = a then sum.out else old.cash
  (⟨Cell.mk name fixed cash old.age,sum.work+8*scan k r+16⟩ : Eval _)

def combineAtCost (k w : Nat) := addCost (w+1)+8*scanCost k w+16

theorem View.combine_at (a : View I r s) (f : Bound w s) (x y v : V) (k : Nat) :
    Describes (combineAt k w r x y v).out (s.merge I x y) v := by
  have eq := fun z => (a.cell z).rep
  have fix := fun z => (a.cell z).fixed
  simp only [combineAt,State.merge,column_eq,eq,fix]
  refine ⟨rfl,rfl,?_,(a.cell v).age⟩
  try dsimp only
  split
  · exact plus_rep (a.cash f (s.rep x)) (a.cash f (s.rep y))
  · exact (a.cell v).cash

theorem View.combine_work (a : View I r s) (h : Data k T I B) (f : Bound w s)
    (x y v : V) : (combineAt k w r x y v).work ≤ combineAtCost k w :=
  Nat.add_le_add_right (Nat.add_le_add (radd_work ..) (Nat.mul_le_mul_left 8 (a.scan_work h f))) _

def coalesce (T : Tables V) (k w : Nat) (r : Snapshot V) (x y : V) :=
  let a := (r.atV x).rep
  let b := (r.atV y).rep
  let roots := r.roots.filter (· != b)
  let live := a :: r.live.filter (fun v => v != a && v != b)
  let z := fill T.vertices roots live (combineAt k w r x y)
  (⟨z.out,z.work+6*scan k r+12⟩ : Eval _)

def coalesceCost (k w : Nat) := fillCost k (combineAtCost k w)+6*scanCost k w+12

theorem View.coalesce_spec (a : View I r s) (h : Data k T I B) (f : Bound w s) (x y : V) :
    View I (coalesce T k w r x y).out (s.merge I x y) ∧
    (coalesce T k w r x y).work ≤ coalesceCost k w := by
  have l := fill_view I (s.merge I x y) (fun v => a.combine_at f x y v k)
  have c := fill_work (s.merge I x y).roots (s.merge I x y).live h.size (a.combine_work h f x y)
  simp only [coalesce,h.vertices,a.live,a.roots,(a.cell x).rep,(a.cell y).rep]
  exact ⟨l,Nat.add_le_add_right (Nat.add_le_add c (Nat.mul_le_mul_left 6 (a.scan_work h f))) _⟩

end Forest

end Orienteering.Binary
