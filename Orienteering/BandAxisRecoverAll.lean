import Orienteering.BandAxisRecoverOne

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

variable {draft : Draft (Node V m)} {lo hi : Strip.State V} {s : Calibration.Choice}

variable {inner : Program.Network (Node V m)} {labels : DP.Labels (Node V m)}


def recover (I : Instance V) (a b : V) (ports : List (Port (Node V m)))
    (L : DP.Labels (Node V m)) (net : Program.Network (Node V m)) (n : Nat) (R : Rat) :=
  let states := Strip.states I
  let rows := collect (fun lo =>
      collect (interval I a b ports L net n R lo) states) states
  (⟨rows.out,rows.work+32*(Strip.space I.vertices.length+1)⟩ : Result _)

theorem recover_eq (I : Instance V) (a b : V) (d : Draft (Node V m)) (n : Nat) (R : Rat) :
    let J := subdivide I m
    let w := RouteTable.tab I a b d
    (recover I a b d.extraPorts (w.states J (.inl a) (.inl b))
      (w.network J (.inl a) (.inl b)) n R).out = (RouteTable.outer I a b d n R).extraWalks := by
  simp only [recover,collect_out,interval,replay_eq,RouteTable.outer,
    RouteTable.recovered,RouteTable.tab,portId]

def recoverCost (m N k n : Nat) :=
  let P := Strip.space N
  repeated P (repeated P (perPair N (orderSub m N) k n)) + 32*(P+1)

theorem recover_le (h : FitsSize inner k) (I : Instance V) (a b : V)
    (ports : List (Port (Node V m))) (L : DP.Labels (Node V m)) (n : Nat) (R : Rat) :
    Fits (recover I a b ports L inner n R) (recoverCost m I.vertices.length k n) := by
  have rows := fits_collect (Strip.states_le I) (fun lo _ =>
    fits_collect (Strip.states_le I) (fun hi _ => per_pair h I a b ports L n R lo hi))
  exact ⟨Nat.add_le_add_right rows.work _,Nat.le_trans rows.size (Nat.le_add_right ..)⟩

theorem recover_poly (m : Nat) {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => recoverCost m N (f N) (g N) :=
  (repeated_poly Poly.space (repeated_poly Poly.space (pair_poly (sub_poly m) a b))).plus
    ((constant 32).times (Poly.space.plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
