import Orienteering.BandAxisReductionCost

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


/-- Tables have one entry per vertex. The list representation gives
a reference implementation for lookup by key. The cost of a table
access can be multiplied by the number of keys if direct addressing
is unavailable. -/
def fetch (d : X) (v : V) : List (V × X) → X
  | [] => d
  | (u,x)::xs => if v = u then x else fetch d v xs

theorem fetch_key (d : X) (f : V → X) (m : v ∈ xs) :
    fetch d v (xs.map (fun x => (x,f x))) = f v := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    rw [List.map_cons,fetch]
    split
    · subst v; rfl
    next ne => exact ih ((List.mem_cons.mp m).resolve_left ne)

def tabulate (I : Instance V) (d : X) (f : V → Result X) :=
  let z := Meter.walk (fun x => let t := f x; ⟨(x,t.out),t.work+1⟩) I.vertices
  (⟨fun v => fetch d v z.out,z.work+2⟩ : Result _)

theorem tabulated (I : Instance V) (d : X) (f : V → Result X) :
    (tabulate I d f).out = fun v => (f v).out := by
  funext v
  simp only [tabulate,Meter.walk_out]
  exact fetch_key d (fun x => (f x).out) (I.complete v)

def tabWork (N k : Nat) := counted N (k+1)+2

theorem tab_le (I : Instance V) (d : X) (f : V → Result X)
    (h : ∀ v, (f v).work ≤ k) :
    (tabulate I d f).work ≤ tabWork I.vertices.length k := by
  refine Nat.add_le_add_right (Meter.walk_work _ _ ?_) 2
  exact fun x _ => Nat.add_le_add_right (h x) 1

theorem tab_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => tabWork (f N) (g N) :=
  (counted_poly a (b.plus (constant 1))).plus (constant 2)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
