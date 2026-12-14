import Orienteering.SeriesPoint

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


structure Draft (V : Type) where
  extraPorts : List (Port V)
  extraWalks : List (Proposal V)
  queries : List (Query V)
  limit : Rat
  mesh : Rat
  times : Nat

def Draft.makeBook (args : Draft V) (I : Instance V) (a b : V) :=
  prepare I a b args.extraPorts args.extraWalks args.queries args.limit args.mesh args.times

def portId (I : Instance V) (args : Draft V) := index I args.extraPorts

theorem portId_valid (I : Instance V) (args : Draft V) (a b : V) (i : Strip.State V) :
    portId I args i ≤ (args.makeBook I a b).ports.length+1 :=
  index_le I a b args.extraPorts i

theorem port_node (I : Instance V) (args : Draft V) (a b : V) (i : Strip.State V) :
    (args.makeBook I a b).node I a b (portId I args i) = Strip.loc a b i :=
  congrArg Port.vertex (at_border I a b args.extraPorts i)

theorem port_past (I : Instance V) (args : Draft V) (a b : V) (i : Strip.State V) :
    ((args.makeBook I a b).states I a b).past (portId I args i) = Strip.past I a i :=
  congrArg Port.past (at_border I a b args.extraPorts i)

theorem port_finish (I : Instance V) (args : Draft V) (a b : V) :
    portId I args .finish = (args.makeBook I a b).ports.length+1 := by
  simp [portId,index,Draft.makeBook,prepare,borders]

theorem long_link (I : Instance V) (args : Draft V) (a b x y : V) :
    (⟨portId I args (.before x y),portId I args (.after x y),.link⟩ : Proposal V) ∈
      (args.makeBook I a b).fixed :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
    (List.mem_map.mpr ⟨(x,y),Strip.pair_mem I x y,rfl⟩))))

variable {args : Draft V}

theorem one_vertex
    (ends : Strip.Ends (Strip.loc a b₀ loS) (Strip.loc a b₀ hiS) [x])
    (sub : Strip.past I a loS ⊆ Strip.past I a hiS)
    (ok : Strip.Inside I a loS hiS [x]) (args : Draft V) (ε : Rat) :
    Portion I a b₀ (args.makeBook I a b₀) R' ε (portId I args loS) (portId I args hiS) [x] 0 1 := by
  have src : (args.makeBook I a b₀).node I a b₀ (portId I args loS) = x := by
    obtain ⟨vs,e⟩ := ends.1
    rw [port_node]
    exact (List.cons.inj e).1.symm
  have dst : (args.makeBook I a b₀).node I a b₀ (portId I args hiS) = x := by
    obtain ⟨vs,e⟩ := ends.2
    rw [port_node]
    have m : Strip.loc a b₀ hiS ∈ [x] := e.symm ▸ List.mem_append.mpr (.inr (.head _))
    exact List.mem_singleton.mp m
  apply single_portion x ε src _ (portId_valid ..)
  · rw [port_past,port_past]; exact sub
  · rw [port_past,port_past]; exact ok x (.head _)
  · rw [dst,self_fee]
  · have v := included_single I a b₀ _ (portId_valid I args a b₀ loS) (portId_valid I args a b₀ hiS)
    unfold Book.node Book.states at src
    rw [src] at v
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr v)))

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
