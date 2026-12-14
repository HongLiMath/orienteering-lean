import Orienteering.LandmarkWalkCount

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)


namespace Guess

def menuCost (g : Guess V) [DecidableEq V] (c : Config) (I : Instance V) (x y : V) (l : Rat) :=
  let J := g.data c I x
  menuWork J (base J (terminals x y) l g.u c.width) g.u g.v c.width c.n c.k

/-- Two endpoint menus, one left and one right menu in listAt,
and a new right menu for each left proposal in movesAt. -/
def pairCost (g : Guess V) [DecidableEq V] (c : Config) (I : Instance V) (x y : V) (z : Rat × Rat) :=
  let d := g.taskOf c x y
  let rows := d.entries (g.data c I x) z.1
  2*g.menuCost c I x y z.1 + (2 + rows.length)*g.menuCost c I x y z.2

theorem menu_cost (mem : g ∈ guesses I c.k) (wp : 0 ≤ c.width) (x y : V) (pos : 0 ≤ l) :
    g.menuCost c I x y l ≤ allBound c.n c.k I.vertices.length := by
  apply Nat.le_trans _ (all_work (x := x) (A := terminals x y) (by simp [terminals]) pos wp I g.u g.v c.n c.k)
  unfold allWork
  exact one_visit (fun ps => let J := screen I x g.u c.width ps; menuWork J (base J (terminals x y) l g.u c.width)
                               g.u g.v c.width c.n c.k) (guessed.mp mem).1

def pairBound (h : Nat) := 2*h + (2+h)*h

theorem pair_cost (mem : g ∈ guesses I c.k) (wp : 0 ≤ c.width) (x y : V)
    (lo : 0 ≤ l) (hi : 0 ≤ r) :
    g.pairCost c I x y (l,r) ≤ pairBound (allBound c.n c.k I.vertices.length) := by
  have a := (units_bound _ (count_rows mem wp x y l lo)).1
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (menu_cost mem wp x y lo))
    (Nat.mul_le_mul (Nat.add_le_add_left a _) (menu_cost mem wp x y hi))

end Guess

namespace Config

def menuSum (c : Config) (I : Instance V) [DecidableEq V] (x y : V) :=
  let prices := grid (c.jobs I x y) (extent I c.width) (c.step I.vertices.length)
    (c.ticks I.vertices.length)
  Param.visits (fun g : Guess V => Param.visits (g.pairCost c I x y) (neighbors prices))
    (guesses I c.k)

def scanSum (c : Config) (I : Instance V) [DecidableEq V] (x y : V) :=
  gridScans (c.jobs I x y) (extent I c.width) (c.step I.vertices.length) (c.ticks I.vertices.length)

def menuBound (c : Config) (N : Nat) :=
  guessCount N c.k * (gridCount (c.order N) * Guess.pairBound (allBound c.n c.k N))

theorem menu_sum (wp : 0 < c.width) (I : Instance V) (x y : V) :
    c.menuSum I x y ≤ c.menuBound I.vertices.length := by
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ (guesses_bound I c.k))
  intro g mem
  refine Nat.le_trans (visits_bound ?_)
    (Nat.mul_le_mul_right _ (Nat.le_trans (neighbor_length _) (grid_count (c.job_size I x y) _ _)))
  rintro ⟨l,r⟩ z
  have p := local_gap (mesh_for wp mem x y).here (neighbor_pair.mp z)
  exact Guess.pair_cost mem (Rat.le_of_lt wp) x y p.low (Rat.le_trans p.low p.order)

open Poly

theorem menu_poly (c : Config) : Poly c.menuBound := by
  have h := all_poly c.n c.k
  exact (guess_poly c.k).times ((composed grid_poly c.order_poly).times
    (((constant 2).times h).plus (((constant 2).plus h).times h)))

theorem uniform_counts (n k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (x y : V) (width : Rat)
      (idx : Nat), 0 < width →
      let c : Config := ⟨width,idx,n,k⟩
      (c.walks I x y).length + c.scanSum I x y + c.menuSum I x y ≤ C * (I.vertices.length+1)^d := by
  let c : Config := ⟨0,0,n,k⟩
  obtain ⟨C,d,h⟩ := (c.walk_poly.plus (composed scans_poly c.order_poly)).plus c.menu_poly
  refine ⟨C,d,?_⟩
  intro V _ I x y width idx wp q
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (walk_count (c := q) wp I x y)
    (grid_scans (q.job_size I x y) _ _)) (menu_sum (c := q) wp I x y)) (h _)

end Config

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
