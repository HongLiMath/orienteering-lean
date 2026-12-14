import Orienteering.SeriesRatesPoly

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


def betweenPorts (I : Instance V) (st : DP.Labels V) (i j : Nat) (D : Rat) (v : V) :=
  decide (v ∉ st.past i ∧ v ∈ st.past j ∧ I.d (st.vertex i) v ≤ D)

def gapsAt (I : Instance V) (a b : V) (ps : List (Port V)) (η limit : Rat) :=
  let ids := List.range (ps.length+2)
  let st := labels I a b ps
  ids.flatMap fun i => ids.flatMap fun j => I.vertices.map fun y =>
    plainQuery I (st.vertex i) y (betweenPorts I st i j limit) η (rounds I.vertices.length) i j

theorem flat_size {Y : Type u₁} {Z : Type u₂} {items : List Y} {f : Y → List Z} {k : Nat}
    (h : ∀ z ∈ items, (f z).length ≤ k) : (items.flatMap f).length ≤ items.length*k := by
  induction items with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h _ (.head _)) (ih (fun _ m => h _ (.tail _ m)))

theorem gap_count (I : Instance V) (a b : V) (ps : List (Port V)) (η limit : Rat) :
    (gapsAt I a b ps η limit).length ≤ (ps.length+2)*((ps.length+2)*I.vertices.length) := by
  unfold gapsAt
  dsimp only
  refine Nat.le_trans (flat_size (k := (ps.length+2)*I.vertices.length) ?_) (by simp)
  intro i _
  refine Nat.le_trans (flat_size (k := I.vertices.length) ?_) (by simp)
  intro j _
  simp

def WithGaps (I : Instance V) (a b : V) (book : Book V) :=
  gapsAt I a b book.ports book.mesh book.limit ⊆ book.queries

theorem WithGaps.has (h : WithGaps I a b₀ book) (y : V)
    (l : i₀ ≤ book.ports.length+1) (r : i₁ ≤ book.ports.length+1) :
    plainQuery I (book.node I a b₀ i₀) y
      (betweenPorts I (book.states I a b₀) i₀ i₁ book.limit) book.mesh
      (rounds I.vertices.length) i₀ i₁ ∈ book.queries :=
  h (List.mem_flatMap.mpr ⟨i₀,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨i₁,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩⟩)

def addGaps (I : Instance V) (a b : V) (args : Draft V) : Draft V :=
  {args with queries := gapsAt I a b (borders I a b ++ args.extraPorts) args.mesh args.limit ++
    args.queries}

theorem gaps_included (I : Instance V) (a b : V) (args : Draft V) :
    WithGaps I a b ((addGaps I a b args).makeBook I a b) :=
  fun _ h => List.mem_append.mpr (.inl h)

def withScale (I : Instance V) (R : Rat) (ps : List (Port V))
    (extras : List (Proposal V)) (queries : List (Query V)) : Draft V :=
  ⟨ps,extras,queries,extent I R,stepSize I R,times I.vertices.length⟩

theorem scale_at (I : Instance V) (a b : V) (pos : 0 < R') :
    Scaled I R' ((addGaps I a b (withScale I R' ports extras queries)).makeBook I a b) :=
  ⟨pos,rfl,rfl,rfl⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
