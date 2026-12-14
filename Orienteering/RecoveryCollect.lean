import Orienteering.RecoveryShorten

namespace Orienteering.Discount.Recovery.Pairing
open DP Growth Growth.Meter Poly
variable {V : Type} [DecidableEq V] {x y : V} {es ds qs : List (V × V)}
  {src dst : List V} {n m k h : Nat}

/-- Shorten immediately after extraction. This does not affect the
unused edge list or the occurrence of the sink removed from dst. -/
def collect (es : List (V × V)) (dst : List V) : List V → Result (List (Trip V))
  | [] => ⟨[],1⟩
  | x::src =>
    let a := takePath dst x es (es.length+1)
    let t := shortenPath a.out.trail
    let u := collect a.out.rest (dst.erase a.out.sink) src
    ⟨⟨x,a.out.sink,t.out⟩::u.out,u.work+a.work+t.work+es.length+5*dst.length+10⟩

theorem collect_eq (es : List (V × V)) (dst src : List V) :
    (collect es dst src).out = (decompose es dst src).map shorten := by
  induction src generalizing es dst with
  | nil => rfl
  | cons x src ih =>
    simp only [collect,decompose,takePath_eq,shorten_eq,List.map_cons,ih,shorten]

def oneCost (n k : Nat) :=
  ((n+1)*scan k n+3) + ((n+1)*(11*(n+1)+16)+1) + n+5*k+10

theorem collect_le (a : dst.length ≤ k) (b : es.length ≤ n) (src : List V) :
    (collect es dst src).work ≤ src.length*oneCost n k+1 := by
  induction src generalizing es dst with
  | nil => simp [collect]
  | cons x src ih =>
    let r := takePath dst x es (es.length+1)
    obtain ⟨sz,rest,cost⟩ := takePath_bound a b x (es.length+1)
    have it := ih (dst:=dst.erase r.out.sink)
      (Nat.le_trans List.erase_sublist.length_le a) rest
    have len : r.out.trail.length ≤ n+1 := Nat.le_trans sz (Nat.succ_le_succ b)
    have t := Nat.le_trans (shorten_le len).2
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)
    have w := Nat.le_trans cost
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right b 1)) 3)
    rw [collect,List.length_cons,Nat.succ_mul src.length (oneCost n k)]
    dsimp only [r,oneCost] at it t ⊢
    omega

end Orienteering.Discount.Recovery.Pairing
