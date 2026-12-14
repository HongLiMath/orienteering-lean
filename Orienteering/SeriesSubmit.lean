import Orienteering.SeriesRestore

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

variable {board : DP.Labels V} {offer : Proposal V} {ports : List (Port V)}
    {proposals : List (Proposal V)} {b₀ : V}

variable {Y₀ : Type} {restore : Y₀ → Option V} {source : Column Y₀}
    {initial : DP.Slot Y₀} {raw : DP.Arc Y₀} {commonPrice offset : Rat}

variable [DecidableEq Y₀] {J₀ : Instance Y₀} {u₀ w₀ : Y₀} {tr : List Y₀} {z' : V}
    {plan : Plan Y₀} {layout : Layout Y₀} {flags : Y₀ → Bool} {scheme : Scheme Y₀}


def stepAfter (I : Instance V) (a y : V) (B : DP.Labels V) (j : Nat) :=
  Grid.step I a y (B.vertex j)

def referenceAt (I : Instance V) (a y : V) (B : DP.Labels V) (i j : Nat) (o : List V) :=
  length I (B.vertex i) y o - (I.d a y - I.d a (B.vertex i) - stepAfter I a y B j)

/-- Local distances may use a different reference vertex. Every path
between the same two endpoints has the same correction. -/
def shiftCost (J : Instance Y₀) (plan : Plan Y₀) (I : Instance V) (a x y : V) :=
  J.d plan.a plan.y - J.d plan.a plan.x - (I.d a y - I.d a x)

structure Located (J : Instance Y₀) (plan : Plan Y₀) (I : Instance V) (a b y : V)
    (restore : Y₀ → Option V) (ports : List (Port V)) (i j : Nat) : Prop where
  pr : Projection J I restore (labels I a b ports) i j
  start : restore plan.x = some ((labels I a b ports).vertex i)
  finish : restore plan.y = some y
  point : j ≤ ports.length+1
  nested : (labels I a b ports).past i ⊆ (labels I a b ports).past j

variable (loc : Located J₀ plan I a b₀ y restore ports i₀ i₁)

include loc in
theorem Located.insert (mem : submit i₀ i₁ y restore raw ∈ proposals)
    (form : Form J₀ plan raw) (safe : raw.credit ≤ value J₀ (raw.emit ++ [plan.y]))
    (o : List V) :
    let B := labels I a b₀ ports
    let fee := stepAfter I a y B i₁
    mapsInto I a (networkAt I a b₀ ports proposals) i₀ i₁ (reward I (B.vertex i₀) y o)
      (referenceAt I a y B i₀ i₁ o) 0 (translate restore (2*fee + shiftCost J₀ plan I a (B.vertex i₀) y) raw) := by
  let B := labels I a b₀ ports
  let x := B.vertex i₀
  let fee := stepAfter I a y B i₁
  obtain ⟨p,eq⟩ := form
  have emit := congrArg DP.Arc.emit eq
  have cost := congrArg DP.Arc.cost eq
  change raw.emit = plan.x :: p at emit
  change raw.cost = length J₀ plan.x plan.y p + J₀.d plan.a plan.x - J₀.d plan.a plan.y at cost
  let path := p.filterMap restore
  let vs := route x y path
  have head : raw.emit.filterMap restore = x :: path := by
    rw [emit,List.filterMap_cons,loc.start]
  have ready : admissible B (ports.length+1) (submit i₀ i₁ y restore raw) :=
    acceptable.mpr ⟨loc.point,loc.nested⟩
  have actual := in_networkAt (I := I) (a := a) (b₀ := b₀) (ports := ports) mem ready
  unfold submit at actual
  rw [head] at actual
  have enough := Rat.le_trans safe (loc.pr.value_le (raw.emit ++ [plan.y]))
  have full : (raw.emit ++ [plan.y]).filterMap restore = vs := by
    rw [List.filterMap_append,head,List.filterMap_cons,loc.finish]; rfl
  rw [full] at enough
  refine ⟨_,actual,rfl,rfl,enough,?_,?_⟩
  · have le : length I x y path ≤ length J₀ plan.x plan.y p := loc.pr.length_le loc.start loc.finish _
    change length I x y path + I.d a x - I.d a y + 2*fee ≤ raw.cost + (2*fee + shiftCost J₀ plan I a x y)
    unfold shiftCost
    grind
  exact .walk x y o path fee (Grid.step_nonneg ..) (fun v => v ∈ fresh B i₀ i₁ vs)
    (fun _ m => (fresh_mem.mp m).1) (Strip.same_value ..) rfl

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
