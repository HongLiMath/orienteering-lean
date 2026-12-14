import Orienteering.BinaryEdgeLimit

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits
variable {k b c j l n m t w h i r : Nat} {V E W : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {I : Instance V} {T : Tables V} {B x y : Rat} {p q : Fraction}
    {es us : List E} {a e : E} {ends : E → W × W} {d f g : E → Rat}
    {v : W} {bs : List (Discount.Block V)} {zs : List (Charge V)}
    {z : Charge V} {s : Discount.Block V}
variable {xs ys : Values E} {read : E → Eval Fraction}
variable {edges : E → V × V} {Y : TablesForFlow V} {fare : V × V → Rat}
    {weight : E → Rat}

variable {u : Bound} {r₀ : Discount.Limit} {us₀ : List Bound} {rs : List Discount.Limit}
    {p₀ : Option Fraction} {t₀ : Option Rat}

def capAt (h : Nat) (u : Bound) (p : Option Fraction) :=
  let q := rdiv (h+h+1) u.room u.slope
  match p with
  | none =>
    let z := less (h+1) zero u.slope
    (⟨if z.out then some q.out else none,q.work+z.work+8⟩ : Eval _)
  | some y =>
    let z := rmul (h+h+h+1) y u.slope
    let a := atMost (h+h+h+1) z.out u.room
    ⟨if a.out then some y else some q.out,q.work+z.work+a.work+12⟩

def capAtCost (h : Nat) :=
  cost (h+h+1)+lessCost (h+1)+mulCost (h+h+h+1)+lessCost (h+h+h+1)+14

def extend (r : Discount.Limit) (p : Option Rat) :=
  match p with
  | none => if 0 < r.rate then some (r.room/r.rate) else none
  | some y => if y*r.rate ≤ r.room then some y else some (r.room/r.rate)

theorem cap_at (e : Accurate h u r₀) (a : Forest.Maybe (Holds (h+h)) p₀ t₀) :
    Forest.Maybe (Holds (h+h)) (capAt h u p₀).out (extend r₀ t₀) ∧
      (capAt h u p₀).work ≤ capAtCost h := by
  have q := e.room.div e.slope (Nat.le_refl _)
  have c : (rdiv (h+h+1) u.room u.slope).work ≤ cost (h+h+1) := Op.work .div (h+h+1) u.room u.slope
  cases a with
  | none =>
    simp only [capAt,extend,(Holds.zero h).lt e.slope,less_work,capAtCost]
    refine ⟨?_,by omega⟩
    split
    · exact .some q
    · exact .none
  | @some y x d =>
    have m := d.mul e.slope (Nat.le_refl _)
    have l := e.room.mono (by omega : h ≤ h+h+h)
    simp only [capAt,extend,m.le l]
    constructor
    · split
      · exact .some d
      · exact .some q
    · have := rmul_work (h+h+h+1) y u.slope
      simp only [atMost,less_work,capAtCost]
      omega
end Rounding

end Flow

end Orienteering.Binary
