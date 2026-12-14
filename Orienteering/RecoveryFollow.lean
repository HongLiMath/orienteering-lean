import Orienteering.RecoveryPaint

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth Growth.Meter Poly Growth.Param Wood Wood.Measure
variable {V : Type} [DecidableEq V] {I : Instance V} {x y : V} {es ds qs : List (V × V)}
  {f : Wood V} {n m k h j : Nat} {top : List (Discount.Block V)}

def followTree (I : Instance V) (f : Wood V) (x y : V) : Nat → Result (List (V × V))
  | 0 => ⟨[],1⟩
  | m+1 =>
    if x = y then ⟨[],3⟩ else
    let e := takeEdge I f x y
    match e.out with
    | none => ⟨[],e.work+5⟩
    | some a =>
      let t := followTree I f a.2 y m
      ⟨a::t.out,e.work+6+t.work⟩

theorem follow_eq (I : Instance V) (f : Wood V) (x y : V) (m : Nat) :
    (followTree I f x y m).out = Discount.follow I f x y m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [followTree,Discount.follow,edge_eq]
    split
    · rfl
    cases toward I f x y <;> simp [ih]

theorem follow_le (a : I.vertices.length ≤ n) (b : f.links.length ≤ n) (x y : V) (m : Nat) :
    let p := followTree I f x y m
    p.out.length ≤ m ∧ p.work ≤ m*(edgeCost n+6)+1 := by
  induction m generalizing x with
  | zero => simp [followTree]
  | succ m ih =>
    have pay := edge_le a b x y
    rw [followTree,Nat.succ_mul m (edgeCost n+6)]
    simp only
    split
    · simp only [List.length_nil]; omega
    split
    · simp only [List.length_nil]; omega
    rename_i e _
    have h := ih e.2
    simp only [List.length_cons] at *
    omega

def bridgeCost (n : Nat) := n*(edgeCost n+6)+1

theorem bridge_poly {f : Nat → Nat} (p : Poly f) : Poly (fun n => bridgeCost (f n)) :=
  (p.times ((edge_poly p).plus (constant 6))).plus (constant 1)

end Orienteering.Discount.Recovery.Rounding
