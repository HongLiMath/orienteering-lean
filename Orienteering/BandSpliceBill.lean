import Orienteering.BandExpanded
import Orienteering.BandSourceForest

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

/-- The extra cost is the change of the discounted charge at the
actual prefix. Neither the final detour nor the difference of the two
forests is paid here. -/
private theorem accounting {w c d b a h u f k r q z p e s t : Rat}
    (len : w ≤ c) (bill : c ≤ 2*b+4*z*(q-a)+s+t)
    (eq : 2*b+s = 4*u) (pay : d-r ≤ h+e)
    (discount : h+2*u+r ≤ b+2*f+2*k) (old : p = d-4*k) :
    w+d ≤ 2*b+4*z*(q-a)+4*f+2*e+(t-p) := by
  grind

theorem price (sel : Selection I a R (route x y xs) qs)
    (all : ∀ z ∈ route x y xs, M z)
    (pair : Paired (requests x y qs) ts)
    (rep : Covers (focused I x M) (mark x y x y (requests x y qs)) (arcs ts) anchors)
    (base : mark x y x y (requests x y qs) u)
    (pos : 0 ≤ l) (err : Rat) (q : Rat) :
    let J := focused I x M
    let ds := requests x y qs
    let A := mark x y x y ds
    let Z := zoneOf M A
    let fs := (Growth.run J A l).periods
    let H := arcs ts
    let vs := order J x y A H H' r
    Z.Legal H → total (metric J) H - rebate (Zone.pool J Z fs ds) ts ≤
      reference J Z fs ds x y xs + err →
    value J (Growth.Completion.keep J H fs) < q →
    q ≤ reward J x y (rightWalk J x y A H' r) →
    ∃ p ∈ loop H u vs, ∃ w ∈ step J x y A l p.1 p.2,
      let w' := w.map (retract x M)
      q ≤ reward I x y w' ∧
      length I x y w' + total (metric I) H ≤ 2*length I x y xs +
        4*l*(q-reward I x y xs)+4*prices fs (met (members anchors))+2*err+
        (charge J fs anchors p.1 - charge J fs anchors H) := by
  intro J ds A Z fs H vs legal pay low high
  have fixed : A x := mark_start ..
  have last : A y := by simp [A,mark]
  have hist := (record J A pos).1
  obtain ⟨rows,lg⟩ := hist.ledger
  have par := Euler.transfer (Euler.base x y qs) pair.net
  obtain ⟨p,m,w,mw,re,le⟩ := closed_cross par (rep.paths pair) fixed base (rep u base)
    (includes sel) pos lg low high (right_cover fixed last J H H' r)
  have stop := all _ (Strip.endpoints (Strip.route_ends x y xs)).2
  obtain ⟨ld,rd⟩ := back_to I x stop w
  refine ⟨p,m,w,mw,Rat.le_trans re rd,?_⟩
  have fee : total (metric J) H = total (metric I) H := paid_edges legal I x
  rw [← focused_length I x x y xs all,← focused_reward I x y xs all,← fee]
  exact accounting ld le (exact_surcharge hist lg x y xs) pay (source_price hist rep xs) rfl

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
