import Orienteering.BandArrivalVertex

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

variable {T : List V} {gs : List (Frame V)}

def lastFee (J : Instance V) (fs : List (Frame V)) (H F W : Pairs V)
    (z v : V) (l c : Rat) :=
  2*c + (total (metric J) F-total (metric J) H) +
    4*J.d z v - 4*l*gain J fs H W

def branchFee (J : Instance V) (A : V → Bool) (H F G : Pairs V)
    (x v : V) (m : Nat) (l r c : Rat) :=
  let fs := (Growth.run J A l).periods
  let gs := (Growth.run J A r).periods
  let K := Growth.Completion.keep J F fs
  let Y := Growth.Completion.keep J G gs
  overhead J fs H F c v + 4*(l*(localGain J gs K [v] Y - gain J fs H F) + rounding J x m)

private theorem add_bound {c t a b p q i y z e d l h : Rat}
    (saved : t ≤ a-4*p)
    (dist : b+q ≤ d) (fresh : l*h ≤ p+q)
    (prior : l*z ≤ p) (part : b ≤ i+l*y+e) :
    2*c+t+4*b ≤ 2*c+a+4*d-4*l*h ∧
    2*c+t+4*b ≤ 2*c+a+4*i+4*(l*(y-z)+e) := by grind

theorem single (fixed : A x) (pair : Consecutive (rates J A x m) l r)
    (links : Pivot.Links J A H vs φ c)
    (mem : (F,W) ∈ loop H u (order J x y A H G r)) {i : V} (ins : Insert J A F W i v)
    (seen : v ∈ order J x y A H G r) (anchor : A z)
    {b : List V × V} (md : b ∈ views J x y A l F W) :
    let fs := (Growth.run J A l).periods
    waitFee J fs H F vs c v ≤ lastFee J fs H F W z v l c ∧
    waitFee J fs H F vs c v ≤ branchFee J A H F G x v m l r c := by
  intro fs
  have pos := nonneg_rates J A x (ends pair).1
  have h := (record J A pos).1
  have miss := fresh_step pos fixed ins md
  exact add_bound (c:=c) (saved h (Rebate.before mem) links)
    (distance h anchor F v) (entire_gain h pos ins H miss)
    (retained h H F) (local_delay fixed pair H F G y seen)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
