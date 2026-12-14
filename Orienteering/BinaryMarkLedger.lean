import Orienteering.BinaryMarkCharges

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

/-- After accepting a path, the next flow sees exactly its arcs in
addition to the previously accepted ones. -/
def ledger (z : Input V) (k b : Nat) (ss : List (Charge V)) (cheap : Bool)
    (H : List (V × V)) : List (V × V) → Eval (List (Landmark.Entry V))
  | [] => ⟨[],1⟩
  | e::qs =>
    let x := trial z k b H e
    let y := keep z.table k (weightWidth k b) (Evaluation.frameRoom k) ss cheap H e x.out
    let a := if y.out then some (Trip.mk e.1 e.2 x.out) else none
    let r := ledger z k b ss cheap (if y.out then H++x.out else H) qs
    ⟨(e,a)::r.out,x.work+y.work+8*(H.length+1)+r.work⟩

def entryCost (k b n m : Nat) :=
  trialCost k b n m+keepCost k (weightWidth k b) (Evaluation.frameRoom k) m+8*(m+1)

theorem ledger_spec (h : Ready k b z₀ I d)
    (f : Paired (Flow.Matches k (weightWidth k b)) ss (d.blocks I))
    (num : (d.blocks I).length ≤ Evaluation.frameRoom k) (cheap : Bool)
    (len : H.length+qs.length*k ≤ m) :
    let r := ledger z₀ k b ss cheap H qs
    r.out = Landmark.ledger I d cheap H qs ∧
      r.work ≤ qs.length*entryCost k b I.vertices.length m+1 := by
  induction qs generalizing H with
  | nil => simp [ledger,Landmark.ledger]
  | cons e qs ih =>
    rw [List.length_cons,Nat.succ_mul] at len
    have u : H.length ≤ m := by omega
    obtain ⟨a,c,l⟩ := trial_spec h u e
    have z := Nat.le_trans l h.data.size
    obtain ⟨w,t⟩ := keep_spec h.data f num u z cheap e
    have cost := Nat.add_le_add (Nat.add_le_add c t) (Nat.mul_le_mul_left 8 (Nat.succ_le_succ u))
    have g : (if Landmark.keep I d cheap H e (Landmark.trial I d H e)
        then H++Landmark.trial I d H e else H).length + qs.length*k ≤ m := by
      split
      · rw [List.length_append];omega
      omega
    obtain ⟨out,y⟩ := ih g
    simp only [ledger,Landmark.ledger,a,w,out,List.length_cons,Nat.succ_mul qs.length]
    constructor
    · split <;> rfl
    exact Nat.le_trans (Nat.add_le_add cost y) (by unfold entryCost; omega)

end Marks

end Orienteering.Binary
