import Orienteering.BandAxisReplay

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


omit [DecidableEq V] in
theorem replay_le (h : FitsSize inner k) (I : Instance V) (a : V)
    (L : DP.Labels (Node V m)) (i j n : Nat) (R : Rat) :
    (replay I a L inner i j n R).work ≤ replayCost k n := by
  let J := subdivide I m
  let z := RouteTable.between J (.inl a) L inner i j
  have bound : FitsSize z (k+2) := h.move J (.inl a) L i j
  simp only [replay,reprice_eq,compiled_eq]
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (reprice_le h _ _ _ _ _)
    (compiled_le bound n R)) ?_) _
  refine Nat.le_trans (Meter.walk_work project _ (m:=6*pathSize (k+2) n+2) ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (sink_size (Program.compile z n R))) 1)
  intro p mem
  have le := Nat.le_trans (sink_path mem) (bound.schedule n R)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _

theorem replay_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => replayCost (f N) (g N) := by
  have cost := ((a.times (((constant 40).plus ((constant 8).times a)).plus
    (constant 2))).plus (constant 1)).plus (constant 4)
  have both := (a.plus (constant 2))
  have rows := (columns_poly b).plus (constant 1)
  have paths := (((constant 6).times (path_poly both b)).plus (constant 2)).plus (constant 2)
  exact ((cost.plus (compiled_poly both b)).plus ((rows.times paths).plus (constant 1))).plus
    (constant 6)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
