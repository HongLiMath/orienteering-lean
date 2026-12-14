import Orienteering.SeriesDraft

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


/-- Savings for a piece between two strip boundaries. The error is spread
over vertices. A piece containing a largest deviation pays the full margin. -/
def FundedStrip (I : Instance V) [DecidableEq V] (a b : V) (args : Draft V) (R ε : Rat)
    (i j : Strip.State V) (vs : List V) :=
  ∃ save k, Portion I a b (args.makeBook I a b) R ε (portId I args i) (portId I args j) vs save k ∧
    k+1 ≤ 2*vs.length ∧ 0 ≤ save + (vs.length:Rat)*Grid.unit I R ∧
    (Strip.Hit I a R vs → R/4 + ε + (Grid.size I:Rat)*Grid.unit I R ≤
      save + (vs.length:Rat)*Grid.unit I R)

theorem FundedStrip.single (nn : 0 ≤ R')
    (ed : Strip.Ends (Strip.loc a b₀ loS) (Strip.loc a b₀ hiS) [x])
    (sub : Strip.past I a loS ⊆ Strip.past I a hiS)
    (ok : Strip.Inside I a loS hiS [x]) :
    FundedStrip I a b₀ args R' ε loS hiS [x] := by
  refine ⟨_,_,one_vertex ed sub ok args ε,by simp,?_,?_⟩
  · simpa [Rat.zero_add] using Grid.unit_pos I nn
  · simp [Strip.Hit,Grid.pairs]

theorem FundedStrip.join (nn : 0 ≤ R')
    (lim : Strip.Limited I a R' ((xs++[x])++y::ys))
    (big : 6*R' < I.d a y - I.d a x)
    (nd : ((xs++[x])++y::ys).Nodup)
    (left : FundedStrip I a b₀ args R' ε loS (.before x y) (xs++[x]))
    (right : FundedStrip I a b₀ args R' ε (.after x y) hiS (y::ys)) :
    FundedStrip I a b₀ args R' ε loS hiS ((xs++[x])++y::ys) := by
  obtain ⟨s₁,k₁,p,size₁,lo₁,hi₁⟩ := left
  obtain ⟨s₂,k₂,q,size₂,lo₂,hi₂⟩ := right
  have ext := p.link (i₂ := portId I args (.after x y))
    (by rw [port_node]; exact ⟨xs,rfl⟩) (by rw [port_node,port_node]; exact big)
    (long_link I args a b₀ x y) (portId_valid ..)
    (by rw [port_past,port_past]; exact fun _ m => m)
  refine ⟨_,_,ext.concat q nd,?_,?_,?_⟩
  · rw [List.length_append]; omega
  · rw [List.length_append,Rat.natCast_add,Rat.add_mul]; grind
  intro hit
  rw [List.length_append,Rat.natCast_add,Rat.add_mul]
  rcases (Strip.midpoint nn lim big).2.2 hit with lhit | rhit
  · have := hi₁ lhit; grind
  · have := hi₂ rhit; grind


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
