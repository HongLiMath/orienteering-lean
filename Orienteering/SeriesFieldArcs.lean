import Orienteering.SeriesFieldSize
import Orienteering.SeriesPolynomial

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

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

variable {v₀ v₁ : Choice V}

variable {grid₀ : List Rat} {endPrice : Rat} {col : Column V} {cols : List (Column V)}
  {lines : List (DP.Arc V)} {pick : Rat → DP.Arc V} {quota : Rat}

open Program
variable {q₀ ref fee R' : Rat} {a₀ a₁ : DP.Arc V} {N₀ : Network V} {i₀ i₁ i₂ : Nat}
  {proofs : List (Line V)} {ds₀ : List (DP.Arc V)}

variable {book : Book V} {b₀ : V} {save save' ref' fee' quota' : Rat} {o : List V}

open Strip (starts ends along_join)

variable {loS hiS : Strip.State V} {ports : List (Port V)} {extras : List (Proposal V)} {queries : List (Query V)}

variable {args : Draft V}

variable {g : Rat}

open Accuracy (Scaled stepSize extent times rounds)

variable {γ : Rat} {lo hi : List V} {J₀ : Instance V} {mask : V → Bool}


def jointSize (N : Nat) := fieldsBound N + times N + N
def fieldMenu (N : Nat) := gridCount (jointSize N) * combinedBound N 0 0 0 (times N) 1 4
def arcsBound (N : Nat) := N*N + (portTotal N+2)*(portTotal N+2) + fieldsBound N * fieldMenu N

def onlyFields (I : Instance V) (a b : V) (R γ : Rat) :=
  (simpleFields I a b R γ).makeBook I a b

theorem just_fields (I : Instance V) (a b : V) (R γ : Rat)
    (q : Query V) (h : q ∈ (onlyFields I a b R γ).queries) :
    ∃ x y lo hi i j, q = fieldQuery I a x y γ (extent I R) lo hi (stepSize I R)
      (rounds I.vertices.length) i j := by
  change q ∈ fieldQueries I a b (onlyFields I a b R γ).ports γ (extent I R) (stepSize I R) at h
  obtain ⟨i,_,u⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,v⟩ := List.mem_flatMap.mp u
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp v
  exact ⟨_,y,_,_,i,j,rfl⟩

theorem joint_size (I : Instance V) (a b : V) (R γ : Rat) :
    let book := onlyFields I a b R γ
    Size book.tasks book.times (jointSize I.vertices.length) := by
  intro B
  let N := I.vertices.length
  have h : B.queries.length ≤ fieldsBound N := (simple_count I a b R γ).2.1
  refine ⟨?_,?_,?_⟩
  · rw [Book.tasks,List.length_map]; change _ ≤ fieldsBound N + times N + N; omega
  · change times N ≤ fieldsBound N + times N + N; omega
  intro j m
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,y,lo,hi,i,j,rfl⟩ := just_fields I a b R γ q hq
  change N ≤ fieldsBound N + times N + N
  omega

theorem emission_size (J : Instance V) (x y : V) (restore : V → Option V)
    (i j p₀ : Nat) (g η limit : Rat) (js : List Job) (m : Nat)
    (gp : 0 < g) (pp : 0 < p₀)
    (grid_ok : ∀ l r, Consecutive (grid js limit η m) l r →
      Mix.Grid J (terminals x y) x l r η limit m js) :
    let q := queryOf J (terminals x y) (plainPlan x y) (bareScheme g) (plainLayout x y)
      1 p₀ restore i j y
    (q.emit js limit η m).length ≤ (grid js limit η m).length *
      combinedBound J.vertices.length 0 0 0 m 1 4 := by
  intro q
  rw [Query.emit,List.length_map]
  change (whole J (terminals x y) (plainPlan x y) (bareScheme g) η limit m 1 p₀ js
    (plainLayout x y)).length ≤ _
  refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (neighbor_length _))
  rintro ⟨l,r⟩ mem
  have data := plain_data (grid_ok l r (neighbor_pair.mp mem)) (y := y) (by simp [terminals]) gp pp
  exact (combined_size data (bareScheme g)).1

theorem field_arcs (I : Instance V) (a b : V) (R γ : Rat) (pos : 0 < R) :
    ((onlyFields I a b R γ).network I a b).arcs.length ≤ arcsBound I.vertices.length := by
  let B := onlyFields I a b R γ
  have sz := simple_count I a b R γ
  refine Nat.le_trans (builder_count I B a b (fieldMenu I.vertices.length) ?_)
    (Nat.add_le_add sz.2.2 (Nat.mul_le_mul_right _ sz.2.1))
  intro q h
  obtain ⟨x,y,lo,hi,i,j,rfl⟩ := just_fields I a b R γ q h
  refine Nat.le_trans (emission_size (field I a x y γ B.limit lo hi) x y (back x (ball I x B.limit))
    i j (rounds I.vertices.length) B.mesh B.mesh B.limit B.tasks B.times
      (simple_scaled I a b γ pos).spec.positive (Accuracy.rounds_pos _) ?_) ?_
  · intro l r pair
    have sg := (simple_scaled I a b γ pos).spec
    refine ⟨?_,pair,by simp [terminals],sg.mesh,sg.cover,ball_bound I x sg.nn⟩
    exact List.mem_map.mpr ⟨_,h,rfl⟩
  exact Nat.mul_le_mul_right _ (grid_count (joint_size I a b R γ) B.limit B.mesh)


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
