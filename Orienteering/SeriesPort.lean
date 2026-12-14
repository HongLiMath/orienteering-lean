import Orienteering.SeriesRecords
import Orienteering.StripNetwork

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


/-- A state remembers its current vertex and the part of the instance
already assigned. The initial and final states are automatic. -/
structure Port (V : Type) where
  vertex : V
  past : List V

def atPort (I : Instance V) (a b : V) (ps : List (Port V)) (i : Nat) : Port V :=
  if i = 0 then ⟨a,[]⟩ else if i = ps.length + 1 then ⟨b,I.vertices⟩
  else ps[i-1]?.getD ⟨a,[]⟩

def labels (I : Instance V) (a b : V) (ps : List (Port V)) : DP.Labels V :=
  ⟨fun i => (atPort I a b ps i).vertex,fun i => (atPort I a b ps i).past⟩

/-- A pure link collects nothing. A walk is followed by the
connector to the next state, possibly a zero-length step. -/
inductive Offer (V : Type) where
  | link
  | walk (tip : V) (tail : List V)

structure Proposal (V : Type) where
  src : Nat
  dst : Nat
  action : Offer V

def admissible (L : DP.Labels V) (sink : Nat) (e : Proposal V) :=
  decide (e.dst ≤ sink) && (L.past e.src).all (fun v => decide (v ∈ L.past e.dst))

def fresh (L : DP.Labels V) (i j : Nat) (vs : List V) :=
  vs.filter (fun z => decide (z ∉ L.past i ∧ z ∈ L.past j))

def emitAt (I : Instance V) (a : V) (L : DP.Labels V) (e : Proposal V) : DP.Arc V :=
  let x := L.vertex e.src
  let z := L.vertex e.dst
  match e.action with
  | .link => ⟨e.src,e.dst,[x],0,Grid.step I a x z,0⟩
  | .walk y p =>
    let vs := route x y p
    ⟨e.src,e.dst,vs,value I (fresh L e.src e.dst vs),
      length I x y p + I.d a x - I.d a y + 2*Grid.step I a y z,0⟩

def networkAt (I : Instance V) (a b : V) (ps : List (Port V)) (offers : List (Proposal V)) :
    Program.Network V :=
  let L := labels I a b ps
  let sink := ps.length + 1
  ⟨sink,(offers.filter (admissible L sink)).map (emitAt I a L)⟩

variable {board : DP.Labels V} {offer : Proposal V} {ports : List (Port V)}
    {proposals : List (Proposal V)} {b₀ : V}

theorem acceptable :
    admissible board n offer ↔ offer.dst ≤ n ∧ board.past offer.src ⊆ board.past offer.dst := by
  simp only [admissible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1,fun {_} m => h.2 _ m⟩
  exact fun h => ⟨h.1,fun _ m => h.2 m⟩

theorem fresh_mem :
    x ∈ fresh board i₀ i₁ xs ↔ x ∈ xs ∧ x ∉ board.past i₀ ∧ x ∈ board.past i₁ := by
  simp [fresh]

theorem networkAt_size (I : Instance V) (a b : V) (ps : List (Port V)) (offers : List (Proposal V)) :
    (networkAt I a b ps offers).arcs.length ≤ offers.length := by
  rw [networkAt]
  simp only [List.length_map]
  exact List.length_filter_le ..

theorem in_networkAt (m : offer ∈ proposals) (valid : admissible (labels I a b₀ ports) (ports.length+1) offer) :
    emitAt I a (labels I a b₀ ports) offer ∈ (networkAt I a b₀ ports proposals).arcs :=
  List.mem_map.mpr ⟨offer,List.mem_filter.mpr ⟨m,valid⟩,rfl⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
