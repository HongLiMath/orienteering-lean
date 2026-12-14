import Orienteering.RecoveryPrices

namespace Orienteering.Discount.Recovery
open DP Growth Poly Growth.Meter Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {n m k j : Nat} {xs : List V} {H es : Pairs V} {c : V × V → Rat}
namespace Fraction
variable {K : Rat} {ps : Prices V} {bs : List (Discount.Block V)}

def batch (I : Instance V) (c : V × V → Rat) (qs : Pairs V) (n j m : Nat)
    (K : Rat) (ps : Prices V) :=
  send I (fun e => (quote c j K e ps).out) (arcCost j m) n qs

theorem batch_eq (I : Instance V) (c : V × V → Rat) (qs : Pairs V) (n j m : Nat)
    (K : Rat) (ps : Prices V) :
    (batch I c qs n j m K ps).out = response I c qs n K ps := by
  rw [batch,send_eq]
  have eq : (fun e => (quote c j K e ps).out) = toll c K ps :=
    funext fun e => (quote_spec c j K e ps).1
  rw [eq]; rfl

/-- The next prices are materialized before the recursive call.
The bound m is the capacity for one list of prices. -/
def run (I : Instance V) (c : V × V → Rat) (qs : Pairs V)
    (n j m : Nat) (K : Rat) : Prices V → Nat → Result (Pairs V)
  | _,0 => ⟨[],1⟩
  | ps,t+1 =>
    let b := batch I c qs n j m K ps
    let u := renew K j b.out ps
    let r := run I c qs n j m K u.out t
    ⟨b.out ++ r.out,b.work+u.work+r.work+2*b.out.length+8⟩

theorem run_eq (I : Instance V) (c : V × V → Rat) (qs : Pairs V) (n j m : Nat)
    (K : Rat) (ps : Prices V) (t : Nat) :
    (run I c qs n j m K ps t).out = rounds I c qs n K ps t := by
  induction t generalizing ps with
  | zero => rfl
  | succ t ih => simp only [run,batch_eq,(renew_spec ..).1,ih,rounds]

def roundCost (n j m k : Nat) :=
  sendCost n k (arcCost j m) + renewCost j (k*(n+1)) m + 2*(k*(n+1))+8

theorem run_le (c : V × V → Rat) (K : Rat) (j : Nat) (hi : I.vertices.length ≤ n)
    (len : H.length ≤ k) (sz : ps.length ≤ m) (t : Nat) :
    (run I c H n j m K ps t).work ≤ t*roundCost n j m k + 1 := by
  induction t generalizing ps with
  | zero => simp [run]
  | succ t ih =>
    let b := batch I c H n j m K ps
    let u := renew K j b.out ps
    have h : b.work ≤ sendCost n k (arcCost j m) := send_le _ _ hi len
    have le : b.out.length ≤ k*(n+1) := by
      unfold b
      rw [batch_eq]
      exact Nat.le_trans (route_spec ..).size (Nat.mul_le_mul_right _ len)
    have r := renew_spec K j b.out ps
    have ul : u.out.length ≤ m := by
      unfold u
      rw [r.1,update,List.length_map]; exact sz
    have ub : u.work ≤ renewCost j (k*(n+1)) m := by
      unfold u
      rw [r.2]
      exact Nat.add_le_add_right (Nat.mul_le_mul sz
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _) _)) _
    specialize ih ul
    rw [Nat.succ_mul t,run]
    change b.work+u.work+(run I c H n j m K u.out t).work+2*b.out.length+8 ≤ _
    unfold roundCost at ih ⊢
    omega

end Fraction
end Orienteering.Discount.Recovery
