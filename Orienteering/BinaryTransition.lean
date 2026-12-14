import Orienteering.BinaryCoalesce

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


def transition (T : Tables V) (k w : Nat) (r : Snapshot V) : Event V → Eval (Snapshot V)
  | .join x y => coalesce T k w r x y
  | .deactivate x =>
    let z := (r.atV x).rep
    ⟨{r with live := r.live.filter (· != z)},2*scan k r+8⟩

theorem View.transition_spec (a : View I r s) (h : Data k T I B)
    (f : Bound w s) (e : Event V) :
    View I (transition T k w r e).out (Growth.change I s e) ∧
    (transition T k w r e).work ≤ coalesceCost k w := by
  cases e with
  | join x y => exact a.coalesce_spec h f x y
  | deactivate x =>
    have l := a.scan_work h f
    refine ⟨⟨a.roots,?_,a.size,fun v => ?_⟩,?_⟩
    · simp only [transition,Growth.change,State.retire,a.live,(a.cell x).rep]
    · have c := a.cell v
      exact ⟨c.rep,c.fixed,c.cash,c.age⟩
    · simp only [transition,coalesceCost]
      omega

def update (T : Tables V) (k w : Nat) (r : Snapshot V) (b : Bid V) :=
  let u := elapse T k w r b.1
  let v := transition T k w u.out b.2
  (⟨v.out,u.work+v.work+6⟩ : Eval _)

def updateCost (k w : Nat) := fillCost k (elapseCost k w)+coalesceCost k w+6

theorem View.update_spec (a : View I r s) (h : Data k T I B) (f : Bound w s)
    (d : MatchesBid b u₀ o) (price : Size w o.1) (g : Bound w (s.advance I o.1)) :
    View I (update T k w r u₀).out (Growth.step I s o) ∧
    (update T k w r u₀).work ≤ updateCost k w := by
  have t : Holds w u₀.1 o.1 := ⟨d.amount.rep,price⟩
  obtain ⟨v,c⟩ := a.elapse_spec h f t
  obtain ⟨z,u⟩ := v.transition_spec h g o.2
  simp only [update,d.event]
  exact ⟨z,Nat.add_le_add_right (Nat.add_le_add c u) 6⟩

end Forest

end Orienteering.Binary
