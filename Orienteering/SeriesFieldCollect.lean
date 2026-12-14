import Orienteering.SeriesFieldJoin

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


/- Recursion is used to certify coverage only. The input to the algorithm
is the list of ports and queries, without a comparison route. -/
include ok sc in
theorem collect_fields (nn : 0 ≤ γ) (room : fieldAllowance I R' γ ≤ ε)
    (ed : Strip.Ends x y vs) (nd : vs.Nodup)
    (bound : Strip.Limited I a R' vs) (sm : Strip.Small I a R' vs)
    (small : Strip.Limited I a γ vs)
    (assigned : Assigned I a b₀ book i₀ i₁ x vs)
    (ord : OrderedAt I a b₀ book i₀ i₁ x y γ)
    (edge : Grid.fee I a R' y (book.node I a b₀ i₁) = 0) :
    Collected I a b₀ book R' ε i₀ i₁ vs := by
  induction hk : vs.length using Nat.strongRecOn generalizing vs x y i₀ i₁ with
  | ind k ih =>
    rcases Cuts.split_ends ed with ⟨rfl,rfl⟩ | ⟨o,rfl⟩
    · exact collected_one sc ok assigned edge
    have within : WithinStrip I a R' x y o := ⟨nd,bound,sm⟩
    by_cases cut : CanSplit I a b₀ book i₀ i₁ x y o γ
    · obtain ⟨ls,i,j,rs,m,eq,lad,lord,rad,rord⟩ :=
        partition_at within assigned sc small ok nn ord cut
      rw [eq] at ed nd bound sm small hk ⊢
      obtain ⟨le,re⟩ := Strip.restrict_ends ed
      obtain ⟨lnd,rnd,_⟩ := List.nodup_append.mp nd
      obtain ⟨lshort,zero,rshort⟩ := short_children sm
      have lk : (ls++[i]).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
      have rk : (j::rs).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
      have left := ih _ lk le lnd (Strip.limit_left bound) lshort (Strip.limit_left small)
        lad lord (by rw [rad.start]; exact zero) rfl
      have right := ih _ rk re rnd (Strip.limit_right bound) rshort (Strip.limit_right small)
        rad rord edge rfl
      exact left.join right nd
    exact collected_leaf within assigned sc small ok nn ord cut room edge


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
