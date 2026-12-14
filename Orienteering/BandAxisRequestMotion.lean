import Orienteering.BandAxisZoneLabels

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
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}


def areaTest (c : Parameters) := 16*(c.M+1)

def requestMotion (c : Parameters) (u : Query V) (l r limit : Rat) :=
  @changeLayout u.task.U u.task.eq u.task.data u.task.keep u.plan.x l r limit
    u.n (tasks c) u.precision (areaTest c) u.layout

def requestMotionCost (c : Parameters) (N : Nat) :=
  motionWork N (N+1) (tasks c) (Carve.Precision.rounds N (countAt c N)) (areaTest c)
    (windowsAt c) (windowsAt c) c.M

omit [DecidableEq V] in
theorem motion_le (h : Shape c N u) (depth : depthOf u.layout ≤ c.M)
    (lo : 0 ≤ l) (hi : 0 ≤ r) (limit : Rat) :
    (requestMotion c u l r limit).work ≤ requestMotionCost c N := by
  letI := u.task.eq
  have size : u.task.data.vertices.length ≤ u.n := by rw [h.size,h.rows]; omega
  have k := layout_cost u.task.keep u.plan.x lo hi limit size u.precision
    (areaTest c) h.units h.jobs h.links
  refine Nat.le_trans k ?_
  rw [h.size,h.rows,h.rounds]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ depth) _

theorem motion_cost_poly (c : Parameters) : Poly (requestMotionCost c) := by
  have p : Poly (fun N => Carve.Precision.rounds N (countAt c N)) :=
    (((constant 2).times input).times (countAt_poly c)).plus (constant 1)
  exact motion_work_poly Poly.succ (constant _) p (constant _) (constant _) (constant _) (constant _)

/-- Every adjacent pair in the shared table is processed, including
pairs where neither the left nor the right forest is used by the proof. -/
theorem motion_at_pair (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β)
    (mem : u ∈ (build c I a b g β ρ nn).queries)
    (pair : (l,r) ∈ neighbors (build c I a b g β ρ nn).grid) :
    (requestMotion c u l r (build c I a b g β ρ nn).limit).work ≤
      requestMotionCost c I.vertices.length ∧
    @ZoneLists u.task.U u.task.eq u.task.data c.M u.layout := by
  let z := build c I a b g β ρ nn
  have cut := ordered_gap (top_nonnegative z.limit z.tasks) (neighbor_pair.mp pair)
  exact ⟨motion_le (shape c I a b g ρ nn mem) (query_depth c I a b g ρ nn mem) cut.low
    (Rat.le_trans cut.low cut.order) _,query_lists c I a b g ρ nn mem⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
