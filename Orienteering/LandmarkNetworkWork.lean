import Orienteering.LandmarkNetworkSize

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

variable {R γ : Rat} {lo hi : List V} {f : V → Bool} {loS hiS : Strip.State V}
    {args : Draft V} {vs : List V} {board : DP.Labels V} {i₂ : Nat}

open Accuracy (times stepSize rounds)


namespace Config

def fixedWork (c : Config) (I : Instance V) [DecidableEq V] (a b : V) (R : Rat) :=
  let book := c.wholeBook I a b R
  let ids := List.range (book.ports.length+2)
  let B := book.states I a b
  Param.visits (fun i => Param.visits (fun j => Param.visits (fun y =>
    let J := localRewards I a (B.vertex i) y R (B.past i) (B.past j)
    c.scanSum J (B.vertex i) y + c.menuSum J (B.vertex i) y) I.vertices) ids) ids

def cutSearch (c : Config) (I : Instance V) [DecidableEq V] (a : V) (R : Rat) :=
  Param.visits (fun x => Param.visits (fun y => Param.visits (fun g : Guess V =>
    gridScans (g.coreJobs c I a x y R) (extent I c.width) (c.step I.vertices.length)
      (c.ticks I.vertices.length)) (guesses I c.k)) I.vertices) I.vertices

def measured (c : Config) (I : Instance V) [DecidableEq V] (a b : V) (R : Rat) :=
  let B := c.wholeBook I a b R
  c.fixedWork I a b R + c.cutSearch I a R + catalogWork I a R R +
    gridScans B.tasks B.limit B.mesh B.times

def fixedBound (c : Config) (N : Nat) :=
  c.localCount N * (gridScanBound (c.order N) + c.menuBound N)
def cutBound (c : Config) (N : Nat) :=
  N*(N*(guessCount N c.k * gridScanBound (tableSize N (c.ticks N))))
def measureBound (c : Config) (N : Nat) :=
  c.fixedBound N + c.cutBound N + N*(N*gridScanBound (tableSize N (times N))) +
    gridScanBound (c.tableOrder N)

theorem fixed_work (wp : 0 < c.width) (I : Instance V) (a b : V) (R : Rat) :
    c.fixedWork I a b R ≤ c.fixedBound I.vertices.length := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (c.local_count I a b R))
  unfold fixedWork
  dsimp only
  rw [Nat.mul_assoc,Nat.mul_assoc]
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq List.length_range))
  intro i _
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq List.length_range))
  intro j _
  apply visits_bound
  intro y _
  let B := (c.wholeBook I a b R).states I a b
  let J := localRewards I a (B.vertex i) y R (B.past i) (B.past j)
  exact Nat.add_le_add (grid_scans (c.job_size J (B.vertex i) y) _ _) (menu_sum wp J _ _)

theorem cut_search (c : Config) (I : Instance V) (a : V) (R : Rat) :
    c.cutSearch I a R ≤ c.cutBound I.vertices.length := by
  apply visits_bound
  intro x _
  apply visits_bound
  intro y _
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ (guesses_bound I c.k))
  intro g _
  exact grid_scans (g.job_count c I a x y R _) _ _

theorem measure_le (wp : 0 < c.width) (I : Instance V) (a b : V) (R : Rat) :
    c.measured I a b R ≤ c.measureBound I.vertices.length := by
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (fixed_work wp I a b R)
    (c.cut_search I a R)) ?_) (grid_scans (c.book_size I a b R) _ _)
  apply visits_bound
  intro x _
  apply visits_bound
  intro y _
  exact grid_scans (core_size I a x y R _ _) _ _

open Poly

theorem measure_poly (c : Config) : Poly c.measureBound := by
  have f := c.local_poly.times ((composed scans_poly c.order_poly).plus c.menu_poly)
  have t := (input.plus c.ticks_poly).plus (constant 2)
  have cuts := input.times (input.times ((guess_poly c.k).times (composed scans_poly t)))
  have normal := input.times (input.times (composed scans_poly Loops.table_poly))
  exact ((f.plus cuts).plus normal).plus (composed scans_poly c.table_poly)

/-- The constants are independent of the metric, the radius and the endpoint pair.
The counted work consists of grid inspections and the measured flow menus. -/
theorem uniform_network (q d : Nat) :
    ∃ C k : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (R : Rat),
      let c := settingFor q d R
      (networks I (settingFor q d) a b R).arcs.length + (if 0 < R then c.measured I a b R else 0) ≤
        C*(I.vertices.length+1)^k := by
  let c := settingFor q d 0
  obtain ⟨C,k,h⟩ := c.arc_poly.plus c.measure_poly
  refine ⟨C,k,?_⟩
  intro V _ I a b R p
  by_cases pos : 0 < R
  · rw [networks,if_pos pos,if_pos pos]
    have wp := (settings q d pos).wp
    exact Nat.le_trans (Nat.add_le_add (arc_count wp I a b pos) (measure_le wp I a b R)) (h _)
  rw [networks,if_neg pos,if_neg pos]
  exact Nat.zero_le _

end Config

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
