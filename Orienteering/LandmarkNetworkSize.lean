import Orienteering.LandmarkPortCount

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

def tableOrder (c : Config) (N : Nat) := c.localCount N + times N + N
def baseCount (c : Config) (N : Nat) :=
  N*N + (c.portCount N+2)*(c.portCount N+2) + c.localCount N * c.walkCount N
def rawCount (c : Config) (N : Nat) :=
  gridCount (c.tableOrder N) * combinedBound N 0 0 0 (times N) 1 4
def arcCount (c : Config) (N : Nat) := c.baseCount N + c.localCount N * c.rawCount N

theorem query_count (c : Config) (I : Instance V) (a b : V) (R : Rat) :
    (c.wholeBook I a b R).queries.length ≤ c.localCount I.vertices.length :=
  Nat.le_trans (field_count I a b (c.wholeBook I a b R).ports R (extent I R) (stepSize I R))
    (c.local_count I a b R)

theorem fixed_count (wp : 0 < c.width) (I : Instance V) (a b : V) (R : Rat) :
    (c.wholeBook I a b R).fixed.length ≤ c.baseCount I.vertices.length := by
  let d := c.draft I a b R
  let B := c.wholeBook I a b R
  have sz := (prepare_size I a b d.extraPorts d.extraWalks d.queries d.limit d.mesh d.times).2
  have p := Nat.add_le_add_right (c.port_count I a b R) 2
  refine Nat.le_trans sz (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul p p) _) ?_)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (c.local_count I a b R))
  change (c.fixedAt I a b R B.ports).length ≤ _
  unfold fixedAt
  dsimp only
  rw [Nat.mul_assoc,Nat.mul_assoc]
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq List.length_range))
  intro i _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq List.length_range))
  intro j _
  apply flat_size
  intro y _
  rw [List.length_map]
  exact walk_count wp _ _ _

theorem queries_are_fields (c : Config) (I : Instance V) (a b : V) (R : Rat)
    (q : Query V) (h : q ∈ (c.wholeBook I a b R).queries) :
    ∃ x y lo hi i j, q = fieldQuery I a x y R (extent I R) lo hi (stepSize I R)
      (rounds I.vertices.length) i j := by
  change q ∈ fieldQueries I a b (c.wholeBook I a b R).ports R (extent I R) (stepSize I R) at h
  obtain ⟨i,_,u⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,v⟩ := List.mem_flatMap.mp u
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp v
  exact ⟨_,y,_,_,i,j,rfl⟩

theorem book_size (c : Config) (I : Instance V) (a b : V) (R : Rat) :
    let book := c.wholeBook I a b R
    Size book.tasks book.times (c.tableOrder I.vertices.length) := by
  intro B
  let N := I.vertices.length
  have h : B.queries.length ≤ c.localCount N := c.query_count I a b R
  refine ⟨?_,?_,?_⟩
  · rw [Book.tasks,List.length_map]; change _ ≤ c.localCount N + times N + N; omega
  · change times N ≤ c.localCount N + times N + N; omega
  intro j m
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,y,lo,hi,i,j,rfl⟩ := c.queries_are_fields I a b R q hq
  change N ≤ c.localCount N + times N + N
  omega

theorem arc_count (wp : 0 < c.width) (I : Instance V) (a b : V) (pos : 0 < R) :
    ((c.wholeBook I a b R).network I a b).arcs.length ≤ c.arcCount I.vertices.length := by
  let B := c.wholeBook I a b R
  refine Nat.le_trans (builder_count I B a b (c.rawCount I.vertices.length) ?_)
    (Nat.add_le_add (fixed_count wp I a b R) (Nat.mul_le_mul_right _ (c.query_count I a b R)))
  intro q h
  obtain ⟨x,y,lo,hi,i,j,rfl⟩ := c.queries_are_fields I a b R q h
  refine Nat.le_trans (emission_size (field I a x y R B.limit lo hi) x y (back x (Loops.ball I x B.limit))
    i j (rounds I.vertices.length) B.mesh B.mesh B.limit B.tasks B.times
      (c.equipped I a b pos).scale.spec.positive (Accuracy.rounds_pos _) ?_) ?_
  · intro l r pair
    have sg := (c.equipped I a b pos).scale.spec
    refine ⟨?_,pair,by simp [terminals],sg.mesh,sg.cover,ball_bound I x sg.nn⟩
    exact List.mem_map.mpr ⟨_,h,rfl⟩
  exact Nat.mul_le_mul_right _ (grid_count (c.book_size I a b R) B.limit B.mesh)

open Poly

theorem table_poly (c : Config) : Poly c.tableOrder :=
  (c.local_poly.plus Accuracy.times_poly).plus input

theorem arc_poly (c : Config) : Poly c.arcCount := by
  have p := c.port_poly.plus (constant 2)
  have f := (Poly.square.plus (p.times p)).plus (c.local_poly.times c.walk_poly)
  have r := combined_poly (constant 0) (constant 0) (constant 0) Accuracy.times_poly 1 4
  exact f.plus (c.local_poly.times ((composed grid_poly c.table_poly).times r))

end Config

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
