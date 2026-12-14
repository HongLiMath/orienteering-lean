import Orienteering.SeriesPlaceLines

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


theorem build_records (path : Aligned I a N₀ 0 N₀.sink cols ref fee)
    (h : ∀ c ∈ cols, Coherent (grid js limit η m) (top limit js) ε c)
    (eq : total Column.target cols = quota) (nn : 0 ≤ ε)
    (room : total Column.base cols + ε ≤ Program.reserve ref fee R')
    (count : cols.length ≤ 2*n) :
    ∃ s ss, s.price = 0 ∧ DP.Chain quota (lo s.slots) (s::ss) ∧
      ∀ v ∈ s::ss, StageProof I N₀ n quota ref fee R' v := by
  obtain ⟨l,r,_,es,sel,gain,cost⟩ := choose_stage h eq nn room
  obtain ⟨ls,p⟩ := path.place sel
  obtain ⟨chain,stage⟩ := p.stage eq gain cost count
  exact ⟨finalStage ls,[],rfl,chain,by simpa using stage⟩

/-- This statement separates the remaining geometry from the price
search and trace construction. All columns use one grid. -/
def Decomposition (I : Instance V) [DecidableEq V] (a b : V) (N : Network V) (n : Nat)
    (o : List V) (R : Rat) :=
  ∃ (labels : DP.Labels V), Program.Valid I a b N labels ∧
    ∃ (js : List Job) (limit η : Rat) (m : Nat) (ε : Rat) (cols : List (Column V)),
      Aligned I a N 0 N.sink cols (excess I a b o) (Grid.connectors I a R a b o) ∧
      (∀ c ∈ cols, Coherent (grid js limit η m) (top limit js) ε c) ∧
      total Column.target cols = reward I a b o ∧ 0 ≤ ε ∧
      total Column.base cols + ε ≤ Program.reserve (excess I a b o) (Grid.connectors I a R a b o) R ∧
      cols.length ≤ 2*n

theorem records_of_decomposition (I : Instance V) (D : Builder V) (n : Nat)
    (decompose : ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
      ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R →
        Decomposition I a b (D a b R) n o R) :
    Program.Records I D n := by
  intro a b ne o nd neg R max
  obtain ⟨labels,valid,js,limit,η,m,ε,cols,path,coh,eq,nn,room,count⟩ :=
    decompose a b ne o nd neg R max
  exact ⟨⟨labels,valid⟩,build_records path coh eq nn room count⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
