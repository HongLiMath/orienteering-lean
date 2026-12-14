import Orienteering.BinaryNext

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


def elapseAt (k w : Nat) (r : Snapshot V) (p : Fraction) (v : V) :=
  let z := r.atV v
  let c := rsub (w+1) z.cash p
  let a := radd (w+1) z.age p
  let cash := if v ∈ r.live ∧ z.fixed = false then c.out else z.cash
  let age := if r.active v then a.out else z.age
  (⟨Cell.mk z.rep z.fixed cash age,c.work+a.work+5*scan k r+12⟩ : Eval _)

def elapseCost (k w : Nat) :=
  (addCost (w+1)+2)+addCost (w+1)+5*scanCost k w+12

theorem View.elapse_at (a : View I r s) (f : Bound w s) (u : Holds w p t) (v : V) (k : Nat) :
    Describes (elapseAt k w r p v).out (s.advance I t) v := by
  have c := a.cell v
  refine ⟨c.rep,c.fixed,?_,?_⟩
  · simp only [elapseAt,State.advance,column_eq,a.live,c.fixed]
    split
    · exact minus_rep (a.cash f v) u
    · exact c.cash
  · simp only [elapseAt,State.advance,column_eq,State.increase,a.active]
    split
    · exact plus_rep (a.age f v) u
    · rw [Rat.add_zero]; exact c.age

theorem View.elapse_work (a : View I r s) (h : Data k T I B) (f : Bound w s)
    (p : Fraction) (v : V) : (elapseAt k w r p v).work ≤ elapseCost k w :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (rsub_work ..) (radd_work ..))
    (Nat.mul_le_mul_left 5 (a.scan_work h f))) _

def elapse (T : Tables V) (k w : Nat) (r : Snapshot V) (p : Fraction) :=
  fill T.vertices r.roots r.live (elapseAt k w r p)

theorem View.elapse_spec (a : View I r s) (h : Data k T I B) (f : Bound w s) (u : Holds w p t) :
    View I (elapse T k w r p).out (s.advance I t) ∧
    (elapse T k w r p).work ≤ fillCost k (elapseCost k w) := by
  simp only [elapse,h.vertices,a.roots,a.live]
  exact ⟨fill_view I (s.advance I t) (fun v => a.elapse_at f u v k),
    fill_work _ _ h.size (a.elapse_work h f p)⟩

end Forest

end Orienteering.Binary
