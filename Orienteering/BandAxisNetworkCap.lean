import Orienteering.BandAxisBranches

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

open Calibration Series.Landmarks
variable {pos : 0 < R} {j₀ : Mode} {other : Program.Network V}


def joint (n m : Nat) := 3*(n+m+1)

omit [DecidableEq V] in
theorem FitsSize.together (l : FitsSize net n) (r : FitsSize other m) :
    FitsSize (Program.Parallel.combine net other) (joint n m) := by
  have left := l.sink
  have right := r.sink
  refine ⟨Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add left right)),?_,?_⟩
  · rw [Program.Parallel.combine,List.length_append,List.length_map,List.length_map]
    exact Nat.le_trans (Nat.add_le_add l.arcs r.arcs) (by unfold joint; omega)
  intro e mem
  rcases List.mem_append.mp mem with a|a
  · obtain ⟨p,h,rfl⟩ := List.mem_map.mp a
    exact Nat.le_trans (l.paths p h) (by unfold joint; omega)
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp a
  exact Nat.le_trans (r.paths p h) (by unfold joint; omega)

theorem joint_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun N => joint (f N) (g N)) :=
  (constant 3).times ((a.plus b).plus (constant 1))

def networkCap (s : Calibration.Choice) (N : Nat) :=
  let k := laneSize s N
  joint (largeCap breadth (level s) N) (joint k (joint k k))

theorem network_poly (s : Calibration.Choice) : Poly (networkCap s) :=
  let p := lane_poly s
  joint_poly (large_poly _ _) (joint_poly p (joint_poly p p))

theorem builder_size (s : Calibration.Choice) (I : Instance V) :
    Program.NetworkSize I (Calibration.builder s I) (networkCap s I.vertices.length) := by
  intro a b ne R mem
  rw [Calibration.builder]
  split
  · next pos =>
    have h := lane_size s I a b pos
    have all := (large_size I breadth (level s) ne mem).together
      ((h .regular).together ((h .saturated).together (h .dense)))
    exact ⟨all.sink,all.arcs,all.paths⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _,fun _ m => False.elim (List.not_mem_nil m)⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
