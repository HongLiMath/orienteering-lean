import Orienteering.SeriesFields
import Orienteering.ParamTotal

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


def tableSize (N m : Nat) := N+m+2

def flagBound (N m : Nat) := 2 * gridCount (tableSize N m) * ((m+1)*N)
def portsBound (N m : Nat) := N*(N*(flagBound N m*(N*N)))
def portTotal (N : Nat) := Strip.space N + portsBound N (times N)
def fieldsBound (N : Nat) := (portTotal N+2)*((portTotal N+2)*N)

theorem core_size (I : Instance V) (a x y : V) (γ limit : Rat) (m : Nat) :
    Size (coreJobs I a x y γ limit) m (tableSize I.vertices.length m) := by
  constructor
  · simp [coreJobs,tableSize]
  · unfold tableSize; omega
  intro j h
  simp only [coreJobs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;>
    change I.vertices.length ≤ I.vertices.length+m+2 <;> omega

theorem flags_count (I : Instance V) (a x y : V) (γ limit η : Rat) (m : Nat) :
    (flagsFor I a x y γ limit η m).length ≤ flagBound I.vertices.length m := by
  refine Nat.le_trans (Cuts.catalog_size ..) ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
    (grid_count (core_size I a x y γ limit m) limit η))

theorem ports_count (I : Instance V) (a : V) (γ limit η : Rat) (m : Nat) :
    (cutPorts I a γ limit η m).length ≤ portsBound I.vertices.length m := by
  apply flat_size
  intro x _
  apply flat_size
  intro y _
  refine Nat.le_trans (flat_size (k := I.vertices.length*I.vertices.length) ?_)
    (Nat.mul_le_mul_right _ (flags_count I a x y γ limit η m))
  intro f _
  apply flat_size
  intro i _
  simp

theorem field_count (I : Instance V) (a b : V) (ps : List (Port V)) (γ limit η : Rat) :
    (fieldQueries I a b ps γ limit η).length ≤ (ps.length+2)*((ps.length+2)*I.vertices.length) := by
  unfold fieldQueries
  dsimp only
  refine Nat.le_trans (flat_size (k := (ps.length+2)*I.vertices.length) ?_) (by simp)
  intro i _
  refine Nat.le_trans (flat_size (k := I.vertices.length) ?_) (by simp)
  intro j _
  simp

theorem simple_count (I : Instance V) (a b : V) (R γ : Rat) :
    let book := (simpleFields I a b R γ).makeBook I a b
    book.ports.length ≤ portTotal I.vertices.length ∧ book.queries.length ≤ fieldsBound I.vertices.length ∧
    book.fixed.length ≤ I.vertices.length*I.vertices.length +
      (portTotal I.vertices.length+2)*(portTotal I.vertices.length+2) := by
  intro B
  have sz := prepare_size I a b (cutPorts I a γ (extent I R) (stepSize I R) (times I.vertices.length))
    [] B.queries (extent I R) (stepSize I R) (times I.vertices.length)
  have p : B.ports.length ≤ portTotal I.vertices.length :=
    Nat.le_trans sz.1 (Nat.add_le_add_left (ports_count ..) _)
  have ext := Nat.add_le_add_right p 2
  exact ⟨p,Nat.le_trans (field_count I a b B.ports γ _ _)
    (Nat.mul_le_mul ext (Nat.mul_le_mul_right _ ext)),
    Nat.le_trans sz.2 (Nat.add_le_add_left (Nat.mul_le_mul ext ext) _)⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
