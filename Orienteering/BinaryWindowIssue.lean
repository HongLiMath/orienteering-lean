import Orienteering.BinaryWindowArrange

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}
variable {ps : List (Part V)} {dev : V → Rat} {gap : V × V → Gap.Slot V} {offset : Rat}
    {jobs₀ : List (Group V)} {d₀ : Layout V} {sched : Movement.Schedule V}
    {plan : Carve.Plan V}
open Growth.Completion.Restricted.Series.Loops
open Evaluation (Request prepareItem)
variable {s₀ : Settings V} {L : DP.Labels V} {α ω : Nat} {req : Request V}

/-- Both the window schedule and the table used by the forest come
from a single execution of the local preparation. -/
def issue (par : Parameters) (T : Tables V) (k w : Nat)
    (o x y : V) (p q : Fraction) (xs ys : List V) (i j : Nat) (a : Guess V) :=
  let u := Geometry.prepare par T k w o x y p q xs ys a
  let t := arrange par u.out.table w p a
  (⟨u.out.packet x y p i j t.out.1 t.out.2,u.work+t.work+12⟩ : Eval _)

def issueCost (par : Parameters) (k w : Nat) :=
  Geometry.prepCost par k w+arrangeCost par w+12

theorem arrange_item (z : Bounded par.M par.U guess) (o y : V) (nn : 0 ≤ β) (m : Nat)
    (d : Data w T (prepareItem par I L α ω o y g nn m guess).out.data B) (v : Holds w p g) :
    let t := arrange par T w p guess
    let r := (prepareItem par I L α ω o y g nn m guess).out
    Movement.Follows w t.out.1 r.layout ∧ Forest.Flags w t.out.2 r.asQuery.scheme.base ∧
      t.work ≤ arrangeCost par w := by
  dsimp only
  rw [Geometry.prepared] at d ⊢
  exact arrange_spec (s₀:=settings par I L α o y g β guess) d v z rfl rfl

theorem issue_spec (d : Data k T I B) (u : Enough par k w) (e : Holds k p g)
    (v : Holds k q β) (z : Bounded par.M par.U guess) (l : (L.past α).length ≤ k)
    (t : (L.past ω).length ≤ k) (o y : V) (nn : 0 ≤ β) (m : Nat) :
    let r := issue par T k w o (L.vertex α) y p q (L.past α) (L.past ω) α ω guess
    Queries.Valid w r.out (prepareItem par I L α ω o y g nn m guess).out ∧
      r.work ≤ issueCost par k w := by
  obtain ⟨a₁,t₁,join⟩ := prepare_for_schedule d u e v z l t o y nn m
  obtain ⟨w₁,w₂,t₂⟩ := arrange_item z o y nn m a₁ (e.mono u.le)
  exact ⟨join _ _ w₁ w₂,Nat.add_le_add_right (Nat.add_le_add t₁ t₂) _⟩

end Windows

end Orienteering.Binary
