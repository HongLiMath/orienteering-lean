import Orienteering.SeriesFieldCollect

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

variable (ok : Ready I a b₀ book γ)


omit [DecidableEq V] in
theorem border_order (nn : 0 ≤ γ) (u : x ∉ Strip.past I a loS)
    (v : y ∈ Strip.past I a hiS) :
    Cuts.InOrder I a γ (Strip.past I a loS) (Strip.past I a hiS) x y := by
  constructor
  · intro z hz
    cases loS with
    | start => contradiction
    | finish => exact False.elim (u (I.complete x))
    | before i j | after i j =>
      simp only [Strip.past,Strip.side_iff,Strip.leftOf] at u hz
      grind
  intro z hz
  cases hiS with
  | start => contradiction
  | finish => exact I.complete z
  | before i j | after i j =>
    simp only [Strip.past,Strip.side_iff,Strip.leftOf] at v ⊢
    grind

variable (scaled : Scaled I R' (args.makeBook I a b₀))
    (full : Ready I a b₀ (args.makeBook I a b₀) γ)

include scaled full in
theorem border_fields (nn : 0 ≤ γ) (room : fieldAllowance I R' γ ≤ ε)
    (ed : Strip.Ends (Strip.loc a b₀ loS) (Strip.loc a b₀ hiS) vs)
    (nd : vs.Nodup) (bound : Strip.Limited I a R' vs)
    (sm : Strip.Small I a R' vs) (small : Strip.Limited I a γ vs)
    (sub : Strip.past I a loS ⊆ Strip.past I a hiS) (inside : Strip.Inside I a loS hiS vs) :
    Collected I a b₀ (args.makeBook I a b₀) R' ε (portId I args loS) (portId I args hiS) vs := by
  have first : Strip.loc a b₀ loS ∈ vs := by obtain ⟨_,rfl⟩ := ed.1; exact .head _
  have last : Strip.loc a b₀ hiS ∈ vs := by
    obtain ⟨_,rfl⟩ := ed.2
    exact List.mem_append.mpr (.inr (.head _))
  apply collect_fields scaled full nn room ed nd bound sm small
  · refine ⟨port_node ..,portId_valid ..,portId_valid ..,?_,?_⟩
    · rw [port_past,port_past]; exact sub
    rw [port_past,port_past]; exact inside
  · rw [OrderedAt,port_past,port_past]
    exact border_order nn (inside _ first).1 (inside _ last).2
  rw [port_node,self_fee]

include scaled full in
theorem quiet_strip (nn : 0 ≤ γ) (lt : γ < R') (room : fieldAllowance I R' γ ≤ ε)
    (ed : Strip.Ends (Strip.loc a b₀ loS) (Strip.loc a b₀ hiS) vs)
    (nd : vs.Nodup) (bound : Strip.Limited I a R' vs)
    (sm : Strip.Small I a R' vs) (small : Strip.Limited I a γ vs)
    (sub : Strip.past I a loS ⊆ Strip.past I a hiS)
    (inside : Strip.Inside I a loS hiS vs) :
    FundedStrip I a b₀ args R' ε loS hiS vs := by
  obtain ⟨s,k,h,count,paid⟩ := border_fields scaled full nn room ed nd bound sm small sub inside
  refine ⟨s,k,h,?_,paid,?_⟩
  · obtain ⟨_,rfl⟩ := ed.1
    rw [List.length_cons] at count ⊢
    omega
  rintro ⟨e,m,bad,h⟩
  exact False.elim (Rat.not_le.mpr lt (h ▸ small e m bad))


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
