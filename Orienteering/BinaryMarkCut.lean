import Orienteering.BinaryMarkAssess

namespace Orienteering.Binary

namespace Marks
open Bits Growth Geometry Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g lam : Rat} {p q a : Fraction}
    {xs ys zs pins flags : List V} {A : V → Bool} {orig u v z : V}
    {H K es qs : List (V × V)} {e : V × V} {Z : Zone V} {d : Landmark.Settings V}
open Flow (Charge Matches)
variable {z₀ : Input V} {bs : List (Discount.Block V)} {ss : List (Charge V)}
    {r : Charge V} {s : Discount.Block V} {ps : List (V × V)}
variable {ts us vs : List (Trip V)} {log : List (Landmark.Entry V)}
    {fs : List (Frame V)} {f : Landmark.Proposal V} {ans : Landmark.Result V}

open Evaluation (bulk)

/-- The two modes share the same partition procedure. The first
returns every piece in order, the second searches for a gain. -/
def cut (T : Tables V) (k b n m j : Nat) (ss : List (Charge V)) (p : Fraction)
    (all : Bool) : Nat → List (Trip V) → Eval (List (Trip V))
  | 0, ts => ⟨if all then ts else [],1⟩
  | i+1, ts =>
    let x := assess T k b n m j ss p ts
    let r := x.out.pieces
    let c := x.work+16*(m+1)
    if x.out.long then
      if !all && x.out.gain then ⟨r.1,c⟩ else
        let y := cut T k b n m j ss p all i r.2
        ⟨if all then r.1++y.out else y.out,c+y.work⟩
    else ⟨if all || x.out.valid then ts else [],c⟩

def cutCost (k b n m j : Nat) := assessCost k b n m j+16*(m+1)

theorem cut_spec (h : Data k T I B) (s : Holds j p L) (d : Paired (Flow.Matches k b) ss bs)
    (n₀ : bs.length ≤ n) (all : Bool) (l : bulk ts+3*i ≤ m) :
    let z := cut T k b n m j ss p all i ts
    z.out = (Evaluation.cutTrips I bs L m all i ts).out ∧
      z.work ≤ i*cutCost k b n m j+1 := by
  induction i generalizing ts with
  | zero => simp [cut,Evaluation.cutTrips]
  | succ i ih =>
    have q := Landmark.chop_count I L ts
    have u : bulk (Landmark.chop I L ts).2+3*i ≤ m := by unfold bulk at l ⊢;omega
    obtain ⟨r,f⟩ := ih u
    obtain ⟨e,t⟩ := assess_spec h s d n₀ (show bulk ts+3 ≤ m by omega)
    have g : (assess T k b n m j ss p ts).work+16*(m+1) ≤ cutCost k b n m j :=
      Nat.add_le_add_right t _
    simp only [cut,Evaluation.cutTrips,e,cutAt,decide_eq_true_eq,r,Nat.succ_mul i]
    split
    · split <;> exact ⟨rfl,by dsimp only;omega⟩
    exact ⟨rfl,by dsimp only;omega⟩

end Marks

end Orienteering.Binary
