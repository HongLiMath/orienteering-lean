import Orienteering.SeriesBook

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


def borders (I : Instance V) (a b : V) :=
  (Strip.states I).map fun i => Port.mk (Strip.loc a b i) (Strip.past I a i)

def index (I : Instance V) (ports : List (Port V)) (i : Strip.State V) :=
  if i = .finish then (Strip.states I).length + ports.length + 1 else Strip.encode I i

def passesFor (I : Instance V) (ports : List (Port V)) : List (Proposal V) :=
  (Strip.orderedPairs I).map fun z =>
    ⟨index I ports (.before z.1 z.2),index I ports (.after z.1 z.2),.link⟩

/-- In addition to the long connectors, generate every single-vertex
interval. The network filters the pairs of states for nesting. -/
def singles (I : Instance V) (a b : V) (ps : List (Port V)) :=
  let ids := List.range (ps.length+2)
  ids.flatMap fun i => ids.map fun j =>
    Proposal.mk i j (.walk ((labels I a b ps).vertex i) [])

def prepare (I : Instance V) (a b : V) (ports : List (Port V))
    (extras : List (Proposal V)) (queries : List (Query V)) (limit η : Rat) (m : Nat) : Book V :=
  let ps := borders I a b ++ ports
  ⟨ps,passesFor I ports ++ singles I a b ps ++ extras,queries,limit,η,m⟩

theorem index_le (I : Instance V) (a b : V) (ports : List (Port V)) (i : Strip.State V) :
    index I ports i ≤ (borders I a b ++ ports).length+1 := by
  have := Strip.node_bound I i
  unfold Strip.sink at this
  unfold index
  simp only [List.length_append,borders,List.length_map]
  split <;> omega

theorem at_border (I : Instance V) (a b : V) (ports : List (Port V)) (i : Strip.State V) :
    atPort I a b (borders I a b ++ ports) (index I ports i) =
      ⟨Strip.loc a b i,Strip.past I a i⟩ := by
  have inner (s : Strip.State V) (eq : index I ports s = (Strip.states I).idxOf s + 1) :
      atPort I a b (borders I a b ++ ports) (index I ports s) =
        ⟨Strip.loc a b s,Strip.past I a s⟩ := by
    have mem := Strip.all_states I s
    have lt : (Strip.states I).idxOf s < (borders I a b).length := by
      rw [borders,List.length_map]
      exact List.idxOf_lt_length_iff.mpr mem
    have ne : (Strip.states I).idxOf s + 1 ≠ (borders I a b ++ ports).length + 1 := by
      rw [List.length_append]; omega
    rw [atPort,eq,if_neg (Nat.succ_ne_zero _),if_neg ne,Nat.add_sub_cancel]
    rw [List.getElem?_append_left lt,borders,List.getElem?_map,Strip.at_index mem]
    rfl
  cases i with
  | start => rfl
  | finish => simp [atPort,index,borders,Strip.loc,Strip.past]
  | before x y => exact inner _ rfl
  | after x y => exact inner _ rfl

omit [DecidableEq V] in
theorem singles_count (I : Instance V) (a b : V) (ps : List (Port V)) :
    (singles I a b ps).length ≤ (ps.length+2)*(ps.length+2) := by
  unfold singles
  dsimp only
  have k : (List.range (ps.length+2)).length = ps.length+2 := List.length_range
  refine Nat.le_trans (flat_bound (k := ps.length+2) ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq k))
  intro j _
  rw [List.length_map,k]
  exact Nat.le_refl _

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
