import Orienteering.SeriesQuiet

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
theorem peak_le (f : V → Rat) (nn : 0 ≤ limit) (le : ∀ v ∈ vs, f v ≤ limit) :
    Growth.peak f vs ≤ limit := by
  induction vs with
  | nil => exact nn
  | cons v vs ih =>
    rw [Growth.peak]
    split
    · exact ih (fun z m => le z (.tail _ m))
    exact le _ (.head _)

omit [DecidableEq V] in
theorem cap_le (I : Instance V) (limit : Rat)
    (le : ∀ q ∈ queries, Growth.upper q.task.data limit ≤ Growth.upper I limit) :
    top limit (queries.map Query.task) ≤ Growth.upper I limit := by
  induction queries with
  | nil => exact Growth.peak_nonneg _ _
  | cons q qs ih =>
    rw [List.map_cons,top]
    split
    · exact ih (fun z m => le z (.tail _ m))
    exact le _ (.head _)

theorem field_cap (I : Instance V) (a x y : V) (γ limit : Rat) (lo hi : List V) :
    Growth.upper (field I a x y γ limit lo hi) limit ≤ Growth.upper I limit := by
  refine peak_le _ (Growth.peak_nonneg _ _) ?_
  intro z _
  have nz : 0 ≤ Growth.upper I limit := Growth.peak_nonneg _ _
  have high : (if 0 < I.w z then (limit+1) / I.w z else 0) ≤ Growth.upper I limit :=
    Growth.peak_ge (fun v => if 0 < I.w v then (limit+1) / I.w v else 0) (I.complete z)
  by_cases hit : Cuts.available I a x y γ lo hi z = true ∧ ball I x limit z = true
  · have e : (field I a x y γ limit lo hi).w z = I.w z := by
      simp [field,Cuts.muted,inBall,focused,hit.1,hit.2]
    rw [e]; exact high
  have e : (field I a x y γ limit lo hi).w z = 0 := by
    change (if Cuts.available I a x y γ lo hi z then
      (if ball I x limit z then I.w z else 0) else 0) = _
    split <;> grind
  rw [e,if_neg (fun h => Rat.lt_irrefl h)]
  exact nz

theorem queries_cap (I : Instance V) (a b : V) (ps : List (Port V)) (γ limit η : Rat)
    (q : Query V) (m : q ∈ fieldQueries I a b ps γ limit η) :
    Growth.upper q.task.data limit ≤ Growth.upper I limit := by
  obtain ⟨i,_,z⟩ := List.mem_flatMap.mp m
  obtain ⟨j,_,t⟩ := List.mem_flatMap.mp z
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp t
  exact field_cap I a _ y γ limit _ _


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
