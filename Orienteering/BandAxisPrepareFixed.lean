import Orienteering.BandAxisInstallOffers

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


/-- Form the border ports and the fixed proposals once. The list of
extra walks is shared as a suffix. A pass computes two indices by
searching the ordered state list. A singleton looks up its source. -/
def frame (I : Instance V) (a b : V) (ps : List (Port V))
    (os : List (Proposal V)) : Result (List (Port V) × List (Proposal V)) :=
  let N := I.vertices.length
  let pairs := Strip.orderedPairs I
  let states := Strip.states I
  let initial := walk (fun i =>
    ⟨Port.mk (Strip.loc a b i) (Strip.past I a i), 16*(N+1)⟩) states
  let all := initial.out ++ ps
  let jumps := walk (fun z : V × V =>
    ⟨Proposal.mk (index I ps (.before z.1 z.2)) (index I ps (.after z.1 z.2)) .link,
      16*(states.length+ps.length+1)⟩) pairs
  let ids := List.range (all.length+2)
  let nodes := collect (fun i =>
    let u := readPort I a b all i
    let ys := ids.map (fun j => Proposal.mk i j (.walk u.out.vertex []))
    ⟨ys,u.work+8*ids.length+4⟩) ids
  let setup := 32*(N+1+N*N+states.length+all.length+2)
  ⟨(all,jumps.out++nodes.out++os),
    setup+initial.work+jumps.work+nodes.work+4*(jumps.out.length+nodes.out.length+1)⟩

theorem frame_eq (I : Instance V) (a b : V) (ps : List (Port V))
    (os : List (Proposal V)) :
    (frame I a b ps os).out =
      (borders I a b ++ ps,passesFor I ps ++ singles I a b (borders I a b ++ ps) ++ os) := by
  simp only [frame,walk_out,collect_out,readPort,borders,passesFor,singles,labels]

def frameCost (N k : Nat) :=
  32*(N+1+N*N+Strip.space N+k+2) + (Strip.space N*(16*(N+1)+2)+1) +
    (N*N*(16*(Strip.space N+k+1)+2)+1) + repeated k (4*(k+1)+8*k+4) +
    4*(N*N+repeated k (4*(k+1)+8*k+4)+1)

theorem frame_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => frameCost (f N) (g N) := by
  have sp := composed Poly.space a
  have sq := a.times a
  have init := sp.times (((constant 16).times (a.plus (constant 1))).plus (constant 2))
  have jumps := sq.times (((constant 16).times ((sp.plus b).plus (constant 1))).plus (constant 2))
  have nodes := repeated_poly b ((((constant 4).times (b.plus (constant 1))).plus
    ((constant 8).times b)).plus (constant 4))
  have setup := (constant 32).times
    (((((a.plus (constant 1)).plus sq).plus sp).plus b).plus (constant 2))
  exact (((setup.plus (init.plus (constant 1))).plus (jumps.plus (constant 1))).plus nodes).plus
    ((constant 4).times ((sq.plus nodes).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
