import Orienteering.BandAxisTraverse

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


/-- Reuse one network for every ordered pair of strip states. Only
the four port addresses and the restored proposals depend on the pair. -/
def interval (I : Instance V) (a b : V) (ports : List (Port (Node V m)))
    (L : DP.Labels (Node V m)) (net : Program.Network (Node V m))
    (n : Nat) (R : Rat) (lo hi : Strip.State V) :=
  let J := subdivide I m
  let u := index J ports (RouteTable.up m lo)
  let v := index J ports (RouteTable.up m hi)
  let t := replay I a L net u v n R
  let l := index I [] lo
  let r := index I [] hi
  let out := t.out.map fun p => Proposal.mk l r (.walk (Strip.loc a b hi) p)
  let setup := 40*(Strip.space I.vertices.length + Strip.space J.vertices.length +
    net.sink + 1)
  (⟨out,t.work+8*t.out.length+setup⟩ : Result _)

def perPair (N Z k n : Nat) :=
  replayCost k n + 8*(Program.columns n+1) + 40*(Strip.space N+Strip.space Z+k+1)

theorem per_pair (h : FitsSize inner k) (I : Instance V) (a b : V)
    (ports : List (Port (Node V m))) (L : DP.Labels (Node V m)) (n : Nat)
    (R : Rat) (lo hi : Strip.State V) :
    Fits (interval I a b ports L inner n R lo hi)
      (perPair I.vertices.length (orderSub m I.vertices.length) k n) := by
  let J := subdivide I m
  let u := index J ports (RouteTable.up m lo)
  let v := index J ports (RouteTable.up m hi)
  have qty : (replay I a L inner u v n R).out.length ≤ Program.columns n+1 := by
    rw [replay_eq]; exact RouteTable.walk_count ..
  have eq : (subdivide I m).vertices.length = orderSub m I.vertices.length := all_length ..
  refine ⟨?_,?_⟩
  · simp only [interval,eq]
    exact Nat.add_le_add (Nat.add_le_add (replay_le h I a L u v n R)
      (Nat.mul_le_mul_left _ qty)) (Nat.mul_le_mul_left _
        (Nat.succ_le_succ (Nat.add_le_add_left h.sink _)))
  simp only [interval,List.length_map]
  exact Nat.le_trans qty (by unfold perPair; omega)

theorem space_poly {f : Nat → Nat} (a : Poly f) : Poly fun n => Strip.space (f n) :=
  (constant 2).plus ((a.times a).times (constant 2))

theorem pair_poly {z f g : Nat → Nat} (l : Poly z) (a : Poly f) (b : Poly g) :
    Poly fun n => perPair n (z n) (f n) (g n) := by
  have emit := (constant 8).times ((columns_poly b).plus (constant 1))
  have setup := (constant 40).times (((Poly.space.plus (space_poly l)).plus a).plus (constant 1))
  exact ((replay_poly a b).plus emit).plus setup

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
