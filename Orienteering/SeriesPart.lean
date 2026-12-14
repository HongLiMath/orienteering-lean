import Orienteering.SeriesFieldPorts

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


include pw lim sc in
theorem positioned (nn : 0 ≤ γ) (mi : i ∈ route x y o) (mj : j ∈ route x y o)
    (far : Cuts.ClearEnds (localField I a b₀ book i₀ i₁ x y γ) x y (50*γ) D)
    (opp : ¬(D i ↔ D j)) :
    2*I.d a x + 20*γ < I.d a i + I.d a j ∧
      I.d a i + I.d a j < 2*I.d a y - 20*γ := by
  have orig (u v : V) (hu : u ∈ route x y o) (hv : v ∈ route x y o) :
      (localField I a b₀ book i₀ i₁ x y γ).d u v = I.d u v :=
    ball_same (pw.ball sc u hu) (pw.ball sc v hv)
  have first : x ∈ route x y o := .head _
  have last : y ∈ route x y o := .tail _ (List.mem_append.mpr (.inr (.head _)))
  constructor
  · apply Rat.not_le.mp
    intro bad
    have := Cuts.start_span nn lim (route_ends x y o).1 mi
    have := Cuts.start_span nn lim (route_ends x y o).1 mj
    exact opp ((far.1 i (by rw [orig x i first mi]; grind)).symm.trans
      (far.1 j (by rw [orig x j first mj]; grind)))
  apply Rat.not_le.mp
  intro bad
  have := Cuts.end_span nn lim (route_ends x y o).2 mi
  have := Cuts.end_span nn lim (route_ends x y o).2 mj
  exact opp ((far.2 i (by rw [orig y i last mi]; grind)).symm.trans
    (far.2 j (by rw [orig y j last mj]; grind)))

/-- Both children use the same intermediate state. The edge crossing
the cut ends the left portion, and its head is credited on the right. -/
def PartitionAt (I : Instance V) (a b : V) (book : Book V) (γ : Rat)
    (k l m : Nat) (x i j y : V) (ls rs : List V) :=
  Assigned I a b book k l x ls ∧ OrderedAt I a b book k l x i γ ∧
  Assigned I a b book l m j rs ∧ OrderedAt I a b book l m j y γ

include pw ad sc lim ok in
theorem partition_at (nn : 0 ≤ γ) (ord : OrderedAt I a b₀ book i₀ i₁ x y γ)
    (cut : CanSplit I a b₀ book i₀ i₁ x y o γ) :
    ∃ ls i j rs k, route x y o = (ls++[i])++j::rs ∧
      PartitionAt I a b₀ book γ i₀ k i₁ x i j y (ls++[i]) (j::rs) := by
  obtain ⟨f,m,_,one,far⟩ := cut
  obtain ⟨ls,i,j,rs,eq,pre,post⟩ := Cuts.split_once one
  have mi : i ∈ ls++[i] := List.mem_append.mpr (.inr (.head _))
  have u : i ∈ route x y o := eq.symm ▸ List.mem_append.mpr (.inl mi)
  have v : j ∈ route x y o := eq.symm ▸ List.mem_append.mpr (.inr (.head _))
  obtain ⟨lc,rc⟩ := positioned pw sc lim nn u v far
    (fun e => post j (.head _) (e.symm.trans (pre i mi)))
  have bound := lim
  rw [eq] at bound
  have back := Strip.backtrack nn bound (u := i) (v := j)
    ((Strip.pairs_join _ _ _).mpr (.inr (.inr ⟨mi,.head _⟩)))
  obtain ⟨lsub,rsub,lord,rord⟩ := Cuts.nested_front nn ord lc rc back f
  obtain ⟨left,right⟩ := Cuts.forced_sides nn bound f pre post
  obtain ⟨k,le,node,past⟩ := cut_position ok m i j
  refine ⟨ls,i,j,rs,k,eq,⟨ad.start,ad.left,le,?_,?_⟩,?_,⟨node,le,ad.right,?_,?_⟩,?_⟩
  · rw [past]; exact lsub
  · intro z mz
    rw [past]
    exact ⟨(ad.region z (eq.symm ▸ List.mem_append.mpr (.inl mz))).1,left z mz⟩
  · rw [OrderedAt,past]; exact lord
  · rw [past]; exact rsub
  · intro z mz
    rw [past]
    exact ⟨right z mz,(ad.region z (eq.symm ▸ List.mem_append.mpr (.inr mz))).2⟩
  rw [OrderedAt,past]; exact rord


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
