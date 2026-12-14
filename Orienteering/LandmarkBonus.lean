import Orienteering.LandmarkCredit

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}


/-- A single tour can use just its starting vertex u as an anchor.
It earns every discount meeting a landmark but missing u. -/
def extra (pins : List V) (u : V) (b : Block V) :=
  if pin pins b && !b.mask u then 2*b.weight else 0

def bonus (pins : List V) (u : V) (bs : List (Block V)) := total (extra pins u) bs

omit [DecidableEq V] in
theorem extra_nn (pins : List V) (u : V) (b : Block V) : 0 ≤ extra pins u b := by
  have := b.pos
  unfold extra
  split <;> grind

omit [DecidableEq V] in
theorem extra_earned (inP : u ∈ pins) (vis : ∀ w ∈ pins, onPath H w) (bs : List (Block V)) :
    earned (clear [u] bs) H = earned (clear pins bs) H + bonus pins u bs := by
  simp only [earned,clear,Batch.sum_filter,bonus,← Prune.Path.add_sum]
  apply congr_total
  intro b _
  have seen (p : pin pins b) : touches b H := by
    obtain ⟨a,m,h⟩ := List.any_eq_true.mp p
    exact touch_iff.mpr ⟨a,vis a m,h⟩
  have has (a : b.mask u) : pin pins b := List.any_eq_true.mpr ⟨u,inP,a⟩
  have single : pin [u] b = b.mask u := by simp [pin]
  rw [single,extra]
  grind

theorem clear_gain (I : Instance V) (fs : List (Frame V)) (H : Pairs V)
    (off : ∀ w ∈ pins, ¬ Z.vet w) :
    earned (table I Z fs) H ≤ earned (clear pins (increments fs)) H := by
  rw [earned,earned,table,clear,Batch.sum_filter,Batch.sum_filter]
  apply Prune.Path.compare_sum
  intro b _
  have no (a : Zone.acceptsBlock I Z b) : ¬ pin pins b := by
    intro p
    obtain ⟨w,m,k⟩ := List.any_eq_true.mp p
    exact off w m (Zone.accepts_iff.mp a w k).2.1
  have := b.pos
  by_cases yes : Zone.acceptsBlock I Z b
  · simp only [yes,no yes,Bool.not_false,if_true]; exact Rat.le_refl
  rw [if_neg yes]
  split
  · split <;> grind
  exact Rat.le_refl

theorem clear_profit (I : Instance V) (fs : List (Frame V)) (ts : List (Trip V))
    (off : ∀ w ∈ pins, ¬ Z.vet w) :
    profit I (table I Z fs) (arcs ts) ≤ score I fs pins ts := by
  have := clear_gain I fs (arcs ts) off
  unfold score profit
  grind

theorem bonus_profit (I : Instance V) (fs : List (Frame V)) (ts : List (Trip V))
    (off : ∀ w ∈ pins, ¬ Z.vet w) (inP : u ∈ pins) (vis : ∀ w ∈ pins, onPath (arcs ts) w) :
    profit I (table I Z fs) (arcs ts) + 2*bonus pins u (increments fs) ≤
      score I fs [u] ts := by
  have := clear_gain I fs (arcs ts) off
  rw [score,profit,profit,extra_earned inP vis]
  grind

end Orienteering.Discount.Landmark
