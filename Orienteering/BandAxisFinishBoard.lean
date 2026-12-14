import Orienteering.BandAxisOuterBoard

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


def noRows (_ : List (Port V)) : Result (List (Proposal V)) := ⟨[],1⟩

def finishBoard (I : Instance V) (a b : V) (ps : List (Port (Node V m)))
    (L : DP.Labels (Node V m)) (net : Program.Network (Node V m)) (n : Nat) (R : Rat) :=
  let extra := recover I a b ps L net n R
  let dest := draw I a b [] extra.out noRows
  (⟨dest.out.2,extra.work+dest.work+4⟩ : Result _)

def outsideCost (m N k n : Nat) :=
  recoverCost m N k n +
    drawCost N (Strip.space N+2) (outsideRows N n) (pathSize (k+2) n) 1 + 4

theorem finish_poly (m : Nat) {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => outsideCost m N (f N) (g N) :=
  ((recover_poly m a b).plus (draw_poly input (Poly.space.plus (constant 2))
    (outside_rows_poly b) (path_poly (a.plus (constant 2)) b) (constant 1))).plus (constant 4)

theorem finish_spec (a b : V) (R : Rat) (n : Nat)
    (u : FitsSize ((RouteTable.tab I a b draft).network (subdivide I m) (.inl a) (.inl b)) k) :
    let J := subdivide I m
    let d := RouteTable.tab I a b draft
    let z := finishBoard I a b draft.extraPorts (d.states J (.inl a) (.inl b))
      (d.network J (.inl a) (.inl b)) n R
    z.out = ((RouteTable.outer I a b draft n R).makeBook I a b).network I a b ∧
    z.work ≤ outsideCost m I.vertices.length k n := by
  intro J d z
  let w := RouteTable.outer I a b draft n R
  have eq : (noRows (w.makeBook I a b).ports).out = emitted (w.makeBook I a b) := rfl
  have num := draw_le I a b w (outer_card a b R n u) eq (q := 1) (Nat.le_refl _)
  have left := recover_le u I a b draft.extraPorts (d.states J (.inl a) (.inl b)) n R
  dsimp only [z,finishBoard,d,J]
  rw [recover_eq]
  exact ⟨congrArg Prod.snd (draw_eq I a b w eq),
    Nat.add_le_add_right (Nat.add_le_add left.work num) 4⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
