import Orienteering.BinaryMarkUnpaid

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

def arrange (T : Tables V) (k b n m : Nat) (ss : List (Charge V)) :
    List (V × V) → List (Trip V) → Eval (List (Trip V))
  | _, [] => ⟨[],1⟩
  | H, z::ts =>
    let K := H++z.arcs
    let a := profit T k b n m ss H
    let c := profit T k b n m ss K
    let g := Geometry.le (profitWidth k b n m) a c
    let r := arrange T k b n m ss (if g.out then K else H) ts
    (⟨if g.out then z::r.out else r.out++[z],g.work+r.work+24*(m+1)⟩ : Eval _)

def orderCost (k b n m : Nat) :=
  let c := profitCost k b n m
  cmpCost (profitWidth k b n m) c c+24*(m+1)

theorem arrange_spec (a : Data k T I B) (d : Paired (Flow.Matches k b) ss bs)
    (c : bs.length ≤ n) (l : H.length + Evaluation.bulk ts ≤ m) :
    let r := arrange T k b n m ss H ts
    r.out = Landmark.arrange I bs H ts ∧ r.work ≤ ts.length*orderCost k b n m+1 := by
  induction ts generalizing H with
  | nil => simp [arrange,Landmark.arrange]
  | cons z ts ih =>
    simp only [Evaluation.bulk,arcs,List.flatMap_cons,List.length_cons,List.length_append] at l
    have e : H.length ≤ m := by omega
    have t : (H++z.arcs).length ≤ m := by rw [List.length_append];omega
    have f := (profit_spec a d c e).le (profit_spec a d c t) (Nat.le_refl _) (Nat.le_refl _)
    have s : (if Landmark.profit I bs H ≤ Landmark.profit I bs (H++z.arcs)
        then H++z.arcs else H).length + Evaluation.bulk ts ≤ m := by
      unfold Evaluation.bulk arcs
      split
      · rw [List.length_append];omega
      omega
    obtain ⟨x,u⟩ := ih s
    have g := f.work
    simp only [arrange,Landmark.arrange,f.eq,decide_eq_true_eq,x,List.length_cons,Nat.succ_mul]
    constructor
    · split <;> rfl
    simp only [orderCost] at u ⊢
    omega

end Marks

end Orienteering.Binary
