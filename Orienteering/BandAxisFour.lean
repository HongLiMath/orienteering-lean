import Orienteering.BandAxisWinner

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Calibration
open Carve RouteTable Subdivision
variable {b : V} {R R' γ ε fee : Rat} {c : Parameters} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}
  {area : Area I a R} {lo hi : Strip.State V} {o : List V}

open Series.Landmarks
open Carve.Band.Boundary
variable {s : Choice} {j : Mode} {pos : 0 < R}

open Program.Parallel
variable {net : Mode → Program.Network V} {N : Program.Network V} {q₀ ref cost₀ : Rat}


def four (N : Program.Network V) (net : Mode → Program.Network V) :=
  Program.Parallel.combine N (Program.Parallel.combine (net .regular)
    (Program.Parallel.combine (net .saturated) (net .dense)))

theorem merge_four (lab : ∃ L, Program.Parallel.Ends I a b N L)
    (each : ∀ j, ∃ L, Program.Parallel.Ends I a b (net j) L)
    (cover : RecordAt I N n q₀ ref cost₀ R ∨ ∃ j, RecordAt I (net j) n q₀ ref cost₀ R) :
    (∃ L, Program.Valid I a b (four N net) L) ∧
      RecordAt I (four N net) n q₀ ref cost₀ R := by
  obtain ⟨_,e⟩ := lab
  obtain ⟨_,u⟩ := each .regular
  obtain ⟨_,v⟩ := each .saturated
  obtain ⟨_,w⟩ := each .dense
  apply merge_at e (Program.Parallel.together u (Program.Parallel.together v w))
  rcases cover with done | ⟨j,good⟩
  · exact .inl done
  right
  refine (merge_at u (Program.Parallel.together v w) ?_).2
  cases j with
  | regular => exact .inl good
  | saturated => exact .inr (merge_at v w (.inl good)).2
  | dense => exact .inr (merge_at v w (.inr good)).2

def lane (s : Choice) (I : Instance V) [DecidableEq V] (a b : V) (pos : 0 < R)
    (j : Mode) : Program.Network V :=
  let d := RouteTable.outer I a b (draft s I a b j pos) (RouteTable.steps I (stepsize s)) R
  (d.makeBook I a b).network I a b

def builder (s : Choice) (I : Instance V) [DecidableEq V] : Program.Builder V :=
  fun a b R => if pos : 0 < R then
    four (networks I (settingFor breadth (level s)) a b R) (lane s I a b pos)
  else ⟨0,[]⟩



end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
