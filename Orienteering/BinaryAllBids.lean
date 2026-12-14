import Orienteering.BinaryOptions

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


def enumerate (T : Tables V) (k w : Nat) (r : Snapshot V) :=
  let a := many (fun x => gatherSome (joinBid T k w r x) T.vertices) T.vertices
  let b := gatherSome (Forest.expire k r) T.vertices
  (⟨a.out++b.out,a.work+b.work+4*(a.out.length+1)⟩ : Eval _)

def enumerationCost (k w : Nat) :=
  manyCost k (visitCost k (joinBidCost k w)) k +
    visitCost k (5*scanCost k w+12) + 4*(k*k+1)

theorem View.enumerate_spec (a : View I r s) (h : Data k T I B) (f : Bound w s) :
    let z := enumerate T k w r
    Paired (MatchesBid (bidBits k w)) z.out (Growth.offers I s) ∧
    z.work ≤ enumerationCost k w ∧ z.out.length ≤ k*k+k := by
  let F := fun x => gatherSome (joinBid T k w r x) I.vertices
  let G := fun x => I.vertices.filterMap (Growth.link I s x)
  have e (x : V) (_ : x ∈ I.vertices) :
      Paired (MatchesBid (bidBits k w)) (F x).out (G x) ∧
      (F x).work ≤ visitCost k (joinBidCost k w) ∧ (G x).length ≤ k :=
    ⟨gather_some (a.join_bid h f x) _,gather_work h.size (a.join_bid_work h f x),
      Nat.le_trans (List.length_filterMap_le ..) h.size⟩
  obtain ⟨p,c,l⟩ := many_spec e
  have b := gather_some (a.expire f k) I.vertices
  have d (x : V) : (Forest.expire k r x).work ≤ 5*scanCost k w+12 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 5 (a.scan_work h f)) 12
  have w₁ := Nat.le_trans c (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.size) 1)
  have w₂ := gather_work h.size d
  have u := Nat.le_trans (Nat.le_of_eq p.length)
    (Nat.le_trans l (Nat.mul_le_mul_right _ h.size))
  have v := Nat.le_trans (Nat.le_of_eq b.length)
    (Nat.le_trans (List.length_filterMap_le ..) h.size)
  simp only [enumerate,h.vertices,List.length_append]
  exact ⟨p.append b,Nat.add_le_add (Nat.add_le_add w₁ w₂)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ u)),Nat.add_le_add u v⟩

end Forest

end Orienteering.Binary
