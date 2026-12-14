import Orienteering.BandAxisFinishBoard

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


def testForward (I : Instance V) (a b : V) (h : Rat) (i j : Nat) : Result (List (DP.Arc V)) :=
  let setup := 32*(I.vertices.length+2)
  if Grid.legal I a b h i j then
    let y := Grid.vertex I a b j
    let x := Grid.vertex I a b i
    let v := Grid.step I a x y
    let d := roundUp (Grid.unit I h) v (Grid.cap I)
    ⟨[⟨i,j,[x],value I [y],v,d.out⟩],setup+d.work⟩
  else ⟨[],setup⟩

def testWork (N : Nat) := 32*(N+2)+(1+6*(256*(N+1)*(N+1)))

theorem forward_arc (I : Instance V) (a b : V) (h : Rat) (i j : Nat) :
    (testForward I a b h i j).out = (if Grid.legal I a b h i j then [Grid.arc I a b h i j] else []) ∧
    Fits (testForward I a b h i j) (testWork I.vertices.length) := by
  have r := round_eq (Grid.unit I h)
    (Grid.step I a (Grid.vertex I a b i) (Grid.vertex I a b j)) (Grid.cap I)
  unfold testForward
  dsimp only
  split
  · refine ⟨?_,Nat.add_le_add_left r.2 _,?_⟩
    · simp only [r.1,Grid.arc]
    simp only [testWork,List.length_cons,List.length_nil]; omega
  exact ⟨rfl,Nat.le_add_right ..,Nat.zero_le _⟩

def increase (I : Instance V) (a b : V) (h : Rat) :=
  let nodes := List.range (Grid.size I+1)
  collect (fun i => collect (testForward I a b h i) nodes) nodes

theorem increase_eq (I : Instance V) (a b : V) (h : Rat) :
    (increase I a b h).out = Grid.arcs I a b h := by
  have row (i : Nat) (ns : List Nat) :
      (collect (testForward I a b h i) ns).out =
        (ns.filter (Grid.legal I a b h i)).map (Grid.arc I a b h i) := by
    induction ns with
    | nil => rfl
    | cons j ns ih =>
      rw [collect,List.filter_cons]
      dsimp only
      rw [ih,(forward_arc ..).1]
      split <;> rfl
  unfold increase Grid.arcs
  dsimp only
  rw [collect_out]
  simp only [row]

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
