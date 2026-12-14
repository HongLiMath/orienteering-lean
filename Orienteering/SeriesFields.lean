import Orienteering.SeriesFieldCap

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


def withFields (I : Instance V) (a b : V) (γ : Rat) (args : Draft V) : Draft V :=
  let ps := args.extraPorts ++ cutPorts I a γ args.limit args.mesh args.times
  let qs := fieldQueries I a b (borders I a b ++ ps) γ args.limit args.mesh
  {args with extraPorts := ps, queries := args.queries ++ qs}

theorem fields_ready (I : Instance V) (a b : V) (γ : Rat) (args : Draft V)
    (small : ∀ q ∈ args.queries, Growth.upper q.task.data args.limit ≤ Growth.upper I args.limit) :
    Ready I a b ((withFields I a b γ args).makeBook I a b) γ := by
  constructor
  · apply cap_le
    intro q m
    rcases List.mem_append.mp m with pre | post
    · exact small q pre
    exact queries_cap I a b _ γ _ _ q post
  · exact fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))
  · exact fun _ h => List.mem_append.mpr (.inr h)
  exact fun _ h => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))

def simpleFields (I : Instance V) (a b : V) (R γ : Rat) :=
  withFields I a b γ (withScale I R [] [] [])

theorem simple_ready (I : Instance V) (a b : V) (R γ : Rat) :
    Ready I a b ((simpleFields I a b R γ).makeBook I a b) γ :=
  fields_ready I a b γ _ (fun _ m => False.elim (List.not_mem_nil m))

theorem simple_scaled (I : Instance V) (a b : V) (γ : Rat) (pos : 0 < R') :
    Scaled I R' ((simpleFields I a b R' γ).makeBook I a b) :=
  ⟨pos,rfl,rfl,rfl⟩

/-- No assumptions on a candidate generator, a multiplier or a cut.
The deficit bound includes the one possible reward adjustment. -/
theorem fields_cover (pos : 0 < R') (nn : 0 ≤ γ)
    (ed : Strip.Ends (Strip.loc a b₀ loS) (Strip.loc a b₀ hiS) vs)
    (nd : vs.Nodup) (bound : Strip.Limited I a R' vs)
    (sm : Strip.Small I a R' vs) (small : Strip.Limited I a γ vs)
    (sub : Strip.past I a loS ⊆ Strip.past I a hiS) (inside : Strip.Inside I a loS hiS vs) :
    let args := simpleFields I a b₀ R' γ
    Collected I a b₀ (args.makeBook I a b₀) R' (fieldAllowance I R' γ)
      (portId I args loS) (portId I args hiS) vs :=
  border_fields (simple_scaled I a b₀ γ pos) (simple_ready I a b₀ R' γ) nn Rat.le_refl
    ed nd bound sm small sub inside

theorem simple_funded (pos : 0 < R') (nn : 0 ≤ γ) (lt : γ < R')
    (ed : Strip.Ends (Strip.loc a b₀ loS) (Strip.loc a b₀ hiS) vs)
    (nd : vs.Nodup) (bound : Strip.Limited I a R' vs)
    (sm : Strip.Small I a R' vs) (small : Strip.Limited I a γ vs)
    (sub : Strip.past I a loS ⊆ Strip.past I a hiS) (inside : Strip.Inside I a loS hiS vs) :
    FundedStrip I a b₀ (simpleFields I a b₀ R' γ) R' (fieldAllowance I R' γ) loS hiS vs :=
  quiet_strip (simple_scaled I a b₀ γ pos) (simple_ready I a b₀ R' γ) nn lt Rat.le_refl
    ed nd bound sm small sub inside


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
