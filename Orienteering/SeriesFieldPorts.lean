import Orienteering.SeriesFlags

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

variable (pw : WithinStrip I a R' x y o) (ad : Assigned I a b₀ book i₀ i₁ x (route x y o))
    (sc : Scaled I R' book) (lim : Strip.Limited I a γ (route x y o))


def cutPorts (I : Instance V) (a : V) (γ limit η : Rat) (m : Nat) :=
  I.vertices.flatMap fun x => I.vertices.flatMap fun y =>
    (flagsFor I a x y γ limit η m).flatMap fun f =>
      I.vertices.flatMap fun i => I.vertices.map fun j =>
        Port.mk j (Cuts.front I a γ f i j)

def fieldQueries (I : Instance V) (a b : V) (ps : List (Port V)) (γ limit η : Rat) :=
  let ids := List.range (ps.length+2)
  let st := labels I a b ps
  ids.flatMap fun i => ids.flatMap fun j => I.vertices.map fun y =>
    fieldQuery I a (st.vertex i) y γ limit (st.past i) (st.past j) η (rounds I.vertices.length) i j

structure Ready (I : Instance V) (a b : V) (book : Book V) (γ : Rat) : Prop where
  cap : Bounded I book
  cuts : cutPorts I a γ book.limit book.mesh book.times ⊆ book.ports
  fields : fieldQueries I a b book.ports γ book.limit book.mesh ⊆ book.queries
  points : singles I a b book.ports ⊆ book.fixed

variable (ok : Ready I a b₀ book γ)

include ad ok in
theorem field_in : InField I a b₀ book i₀ i₁ x y γ := by
  rw [← ad.start]
  have := ad.left
  have := ad.right
  exact ok.fields (List.mem_flatMap.mpr ⟨i₀,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨i₁,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩⟩)

omit [DecidableEq V] in
theorem port_position (I : Instance V) (a b : V) {z : Port V} (m : z ∈ ports) :
    ∃ k, k ≤ ports.length+1 ∧ atPort I a b ports k = z := by
  obtain ⟨k,lt,eq⟩ := List.mem_iff_getElem.mp m
  refine ⟨k+1,by omega,?_⟩
  rw [atPort,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel,List.getElem?_eq_getElem lt]
  exact eq

include ok in
theorem cut_position {f : V → Bool}
    (m : f ∈ flagsFor I a x y γ book.limit book.mesh book.times) (i j : V) :
    ∃ k, k ≤ book.ports.length + 1 ∧ book.node I a b₀ k = j ∧
      (book.states I a b₀).past k = Cuts.front I a γ f i j := by
  have mem : Port.mk j (Cuts.front I a γ f i j) ∈ book.ports :=
    ok.cuts (List.mem_flatMap.mpr ⟨x,I.complete x,List.mem_flatMap.mpr ⟨y,I.complete y,
      List.mem_flatMap.mpr ⟨f,m,List.mem_flatMap.mpr ⟨i,I.complete i,
        List.mem_map.mpr ⟨j,I.complete j,rfl⟩⟩⟩⟩⟩)
  obtain ⟨k,le,eq⟩ := port_position I a b₀ mem
  exact ⟨k,le,congrArg Port.vertex eq,congrArg Port.past eq⟩

include ok pw ad sc lim in
theorem field_leaf (nn : 0 ≤ γ) (ord : OrderedAt I a b₀ book i₀ i₁ x y γ)
    (none : ¬ CanSplit I a b₀ book i₀ i₁ x y o γ)
    (room : fieldAllowance I R' γ ≤ ε)
    (edge : Grid.fee I a R' y (book.node I a b₀ i₁) = 0) :
    Portion I a b₀ book R' ε i₀ i₁ (route x y o) (Grid.step I a x y - Grid.unit I R') 1 := by
  have q := field_in ad ok
  have ctrl := field_bound pw sc q nn ok.cap none room
  have h := field_component pw ad sc lim q nn ord ctrl
  have z := pw.zero (by have := sc.pos; grind)
  rw [← ad.start] at h z ⊢
  exact short_portion h z edge


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
