import Orienteering.RecoveryResponse

namespace Orienteering.Discount.Recovery
open DP Growth Poly Growth.Meter Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {n m k j : Nat} {xs : List V} {H es : Pairs V} {c : V × V → Rat}
namespace Fraction
variable {K : Rat} {ps : Prices V} {bs : List (Discount.Block V)}

/-- j bounds each mask or metric query. Computing the toll includes both
endpoints at every block, even when the contribution vanishes. -/
def quote (c : V × V → Rat) (j : Nat) (K : Rat) (e : V × V) :
    Prices V → Result Rat
  | [] => ⟨K*c e,j+4⟩
  | p::ps =>
    let r := quote c j K e ps
    ⟨r.out+p.1.weight*(p.2-K)*crosses p.1 e, r.work+(2*j+12)⟩

def arcCost (j m : Nat) := j+4+m*(2*j+12)

omit [DecidableEq V] in
theorem quote_spec (c : V × V → Rat) (j : Nat) (K : Rat) (e : V × V)
    (ps : Prices V) :
    (quote c j K e ps).out = toll c K ps e ∧
      (quote c j K e ps).work = arcCost j ps.length := by
  induction ps with
  | nil => simp [quote,toll,total,arcCost,Rat.add_zero]
  | cons p ps ih =>
    rw [quote]
    simp only [ih.1,ih.2,toll,total,arcCost,List.length_cons,Nat.succ_mul]
    exact ⟨by grind,by omega⟩

def seen (b : Discount.Block V) (j : Nat) : Pairs V → Result Rat
  | [] => ⟨0,1⟩
  | e::es =>
    let r := seen b j es
    ⟨crosses b e + r.out, r.work+(2*j+7)⟩

omit [DecidableEq V] in
theorem seen_spec (b : Discount.Block V) (j : Nat) (es : Pairs V) :
    (seen b j es).out = Discount.load b es ∧ (seen b j es).work = es.length*(2*j+7)+1 := by
  induction es with
  | nil => simp [seen,Discount.load,total]
  | cons e es ih =>
    simp only [seen,ih.1,ih.2,Discount.load,total,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

def renew (K : Rat) (j : Nat) (es : Pairs V) : Prices V → Result (Prices V)
  | [] => ⟨[],1⟩
  | p::ps =>
    let r := seen p.1 j es
    let t := renew K j es ps
    ⟨(p.1,clip K (p.2+(r.out-2)))::t.out,t.work+(r.work+11)⟩

def renewCost (j h m : Nat) := m*(h*(2*j+7)+1+11)+1

omit [DecidableEq V] in
theorem renew_spec (K : Rat) (j : Nat) (es : Pairs V) (ps : Prices V) :
    (renew K j es ps).out = update K es ps ∧
      (renew K j es ps).work = renewCost j es.length ps.length := by
  induction ps with
  | nil => simp [renew,update,renewCost]
  | cons p ps ih =>
    have r := seen_spec p.1 j es
    simp only [renew,r.1,r.2,ih.1,ih.2,update,shift,renewCost,List.map_cons,
      List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

end Fraction
end Orienteering.Discount.Recovery
