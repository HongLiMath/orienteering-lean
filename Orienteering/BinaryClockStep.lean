import Orienteering.BinaryClock

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}

open Growth.Param (Cursor Term)
variable {c₀ : Cursor V}

variable {z : Clock V}

theorem AtClock.tick_spec (a : AtClock I z c₀) (h : Data k T I B)
    (f : Track D b j w (n+1) I c₀.state) (tc : Dyad D b j c₀.time) :
    AtClock I (tick T k w z).out (Param.tick I c₀) ∧
    (tick T k w z).work ≤ tickCost k w := by
  have clock : Holds w z.time c₀.time := ⟨a.time,f.clock_size (c₀:=c₀) tc⟩
  obtain ⟨u,pay⟩ := a.state.next_spec h f.bound
  cases sel : Growth.next I c₀.state with
  | none =>
    rw [sel] at u
    simp only [tick,Param.tick,sel,u.empty]
    refine ⟨a,?_⟩
    unfold tickCost
    omega
  | some o =>
    rw [sel] at u
    obtain ⟨x,eq,v⟩ := u.value
    have d : Holds w x.1 o.1 := ⟨v.amount.rep,f.waiting sel⟩
    have fee : (atMost (w+1) x.1 z.time).work = lessCost (w+1)+2 := by
      simp only [atMost,less_work]
    simp only [tick,Param.tick,sel,eq,d.le clock,fee]
    split
    · obtain ⟨g,c⟩ := a.state.update_spec h f.bound v d.size (f.elapsed sel)
      constructor
      · constructor <;> simp only
        · exact g
        · exact minus_rep clock d
      · simp only [tickCost]
        exact Nat.add_le_add_right (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add_right pay _) c) (rsub_work ..)) _
    · refine ⟨a,?_⟩
      simp only [tickCost]
      omega

end Forest

end Orienteering.Binary
