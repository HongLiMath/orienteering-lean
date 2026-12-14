import Orienteering.BandAxisFinish

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}


omit [DecidableEq V] in
theorem PlacedAt.shrink (ad : PlacedAt I a b book β ρ D' i j lo hi x y vs)
    (sub : us ⊆ D') : PlacedAt I a b book β ρ us i j lo hi x y vs :=
  ⟨ad.assigned,ad.low.shrink sub,ad.high.shrink sub,ad.bounds⟩

omit [DecidableEq V] in
theorem PlacedAt.whole (I : Instance V) (a b : V) (book : Book V) (β ρ : Rat)
    (D vs : List V) :
    PlacedAt I a b book β ρ D 0 (book.ports.length+1) .start .finish a b vs := by
  refine ⟨⟨rfl,Nat.zero_le _,Nat.le_refl _,List.nil_subset _,?_⟩,?_,?_,?_⟩
  · intro v _
    simp [Book.states,labels,atPort,I.complete]
  · intro v h
    exact False.elim (h Iff.rfl)
  · intro v h
    apply False.elim
    apply h
    simp [Book.states,labels,atPort,Strip.past]
  simp [Bounds,Book.states,labels,atPort,I.complete]

omit [DecidableEq V] in
theorem last_fee (I : Instance V) (a b : V) (book : Book V) (pos : 0 ≤ R) :
    Orienteering.Grid.fee I a R b (book.node I a b (book.ports.length+1)) = 0 := by
  have e : book.node I a b (book.ports.length+1) = b := by
    simp [Book.node,Book.states,labels,atPort]
  rw [e,Orienteering.Grid.fee,if_neg (by grind)]

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
