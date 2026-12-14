import Orienteering.BandAxisForwardArc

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


def direct (I : Instance V) (a b : V) (h : Rat) : Result (DP.Graph V) :=
  let es := increase I a b h
  let arcs := replicatePass es.out (Grid.size I)
  ⟨⟨Grid.size I,if h = 0 then 0 else Grid.cap I,Grid.unit I h,value I [a],arcs.out⟩,
    es.work+arcs.work+24*(I.vertices.length+2)⟩

theorem direct_eq (I : Instance V) (a b : V) (h : Rat) :
    (direct I a b h).out = Grid.build I a b h := by
  simp only [direct,copies_eq,increase_eq,Grid.build]

def directCost (N : Nat) :=
  let t := repeated (N+2) (repeated (N+2) (testWork N))
  t + (1+(N+1)*(2*((N+1)*t)+4)) + 24*(N+2)

theorem direct_le (I : Instance V) (a b : V) (h : Rat) :
    (direct I a b h).work ≤ directCost I.vertices.length := by
  have n : (List.range (Grid.size I+1)).length ≤ I.vertices.length+2 := by
    rw [List.length_range]; exact Nat.le_refl _
  have f := fits_collect n (fun i _ => fits_collect n (fun j _ => (forward_arc I a b h i j).2))
  exact Nat.add_le_add_right
    (Nat.add_le_add f.work (copies_le _ f.size (Nat.le_refl (Grid.size I)))) _

theorem direct_poly : Poly directCost := by
  have n := input.plus (constant 2)
  have t := ((constant 32).times n).plus ((constant 1).plus ((constant 6).times
    (((constant 256).times Poly.succ).times Poly.succ)))
  have u := repeated_poly n (repeated_poly n t)
  exact (u.plus ((constant 1).plus (Poly.succ.times
    (((constant 2).times (Poly.succ.times u)).plus (constant 4))))).plus ((constant 24).times n)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
