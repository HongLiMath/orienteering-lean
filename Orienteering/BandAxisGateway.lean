import Orienteering.BandAxisTabulate

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

variable {ports : List (Port V)} {offers : List (Proposal V)} {ex : List (Proposal V)}
    {qs₀ : List (Query V)} {d₀ : Draft V} {p₀ : Port V}

open Carve.Band.Boundary
variable {pot : V → Rat} {flag : V → Bool} {P : V → Bool}
    {X Y : Type} {grid₀ : V → Result X}


/-- Minimize the two-edge detour over the allowed intermediate
vertices, using the preceding distance matrix. -/
def minimumVia (I : Instance V) (z x y : V) : List V → Result V
  | [] => ⟨z,1⟩
  | v::vs =>
    let r := minimumVia I z x y vs
    ⟨if fee I x y v ≤ fee I x y r.out then v else r.out,r.work+12⟩

omit [DecidableEq V] in
theorem via_eq (I : Instance V) (z x y : V) (us : List V) :
    (minimumVia I z x y us).out = Carve.Band.Boundary.best I z x y us ∧
    (minimumVia I z x y us).work ≤ 1+12*us.length := by
  induction us with
  | nil => simp [minimumVia,Carve.Band.Boundary.best]
  | cons v vs ih =>
    simp only [minimumVia,Carve.Band.Boundary.best,ih.1,List.length_cons]
    exact ⟨trivial,by omega⟩

def via (I : Instance V) (p : V → Rat) (z : V) (β : Rat) (x y : V) : Result Rat :=
  if allowed p z β (x,y) then ⟨I.d x y,20⟩ else
    let visits := I.vertices.filter (close p z β)
    let v := minimumVia I z x y visits
    ⟨fee I x y v.out,v.work+12*I.vertices.length+26⟩

omit [DecidableEq V] in
theorem via_spec (I : Instance V) (p : V → Rat) (z : V) (β : Rat) (x y : V) :
    (via I p z β x y).out = distance I p z β x y ∧
      (via I p z β x y).work ≤ 24*I.vertices.length+27 := by
  have f := via_eq I z x y (I.vertices.filter (close p z β))
  have small := List.length_filter_le (close p z β) I.vertices
  rw [via,distance]
  split
  · exact ⟨rfl,by dsimp; omega⟩
  dsimp only
  rw [f.1]
  exact ⟨rfl,by omega⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
