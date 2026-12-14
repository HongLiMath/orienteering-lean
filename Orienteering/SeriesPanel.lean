import Orienteering.SeriesPrice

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


/-- Itemize the charge against a common superset of the edges.
When the groups are put together, a block is eligible in at most
one term in this sum. -/
def allowance (I : Instance V) (fs : List (Frame V)) (amount : Group V → Rat)
    (K : Pairs V) (j : Group V) := amount j + earned (Batch.table I fs j) K

structure Panel (I : Instance V) (A : V → Bool) (anchors : List V) (fs : List (Frame V))
    (amount : Group V → Rat) (jobs : List (Group V)) (α : Rat) (H : Pairs V) : Prop where
  net : ∀ v, total (divergence v) H = total (divergence v) (jobs.flatMap Group.qs)
  paths : Rooted I A anchors H
  legal : ∀ e ∈ H, ∃ j ∈ jobs, j.zone.inside e
  price : ∀ K, H ⊆ K → total (metric I) H ≤ total (allowance I fs amount K) jobs + α

theorem Panel.nil (I : Instance V) (A : V → Bool) (anchors : List V) (fs : List (Frame V))
    (amount : Group V → Rat) : Panel I A anchors fs amount [] 0 [] := by
  exact ⟨fun _ => rfl,by simp [Rooted,onPath],by simp,by simp [total,Rat.add_zero,Rat.le_refl]⟩

theorem Panel.join (a : Panel I A anchors fs amount jobs D₀ H)
    (b : Panel I A anchors fs amount other D₁ H') (le : D₀+D₁ ≤ α) :
    Panel I A anchors fs amount (jobs ++ other) α (H ++ H') := by
  constructor
  · intro v
    rw [List.flatMap_append,total_append,total_append,a.net,b.net]
  · exact a.paths.join b.paths
  · intro e me
    rcases List.mem_append.mp me with m | m
    · obtain ⟨j,m,t⟩ := a.legal e m
      exact ⟨_,List.mem_append.mpr (.inl m),t⟩
    obtain ⟨j,m,t⟩ := b.legal e m
    exact ⟨_,List.mem_append.mpr (.inr m),t⟩
  intro K sub
  have := a.price K (fun _ m => sub (List.mem_append.mpr (.inl m)))
  have := b.price K (fun _ m => sub (List.mem_append.mpr (.inr m)))
  rw [total_append,total_append]
  grind

theorem Between.panel (d : Between I A anchors j₀.zone j₀.qs ts ps₀ α H)
    (h : History I A lam fs s) (u : Under I fs j₀ (amount j₀) ts)
    (v : Under I fs j₀ (amount j₀) ps₀) :
    Panel I A anchors fs amount [j₀] α H := by
  refine ⟨?_,d.paths,fun _ me => ⟨_,.head _,d.legal _ me⟩,?_⟩
  · simpa using d.net
  intro K sub
  simpa only [total,Rat.add_zero,allowance] using d.fee h u v sub

structure End (I : Instance V) (A : V → Bool) (anchors : List V) (fs : List (Frame V))
    (amount : Group V → Rat) (j₀ : Group V) (ts : List (Trip V)) : Prop where
  trips : Trips A anchors j₀.zone ts
  pairs : Paired j₀.qs ts
  low : Under I fs j₀ (amount j₀) ts

theorem End.panel (a : End I A anchors fs amount j₀ ts) (h : History I A lam fs s) :
    Panel I A anchors fs amount [j₀] 0 (arcs ts) := by
  have b := a.trips.original I
  have c : Between I A anchors j₀.zone j₀.qs ts ts 0 (arcs ts) :=
    ⟨a.pairs.net,b.paths,b.legal,.inl b.price⟩
  exact c.panel h a.low a.low

omit [DecidableEq V] in
theorem all_cons (sol : Group V → List (Trip V)) (j : Group V) (jobs : List (Group V)) :
    Batch.allArcs (j::jobs) sol = arcs (sol j) ++ Batch.allArcs jobs sol := by
  simp only [Batch.allArcs,Batch.unionPaths,arcs,List.flatMap_cons,List.flatMap_append]

theorem end_panel (a : ∀ j ∈ jobs, End I A anchors fs amount j (sol j)) (h : History I A lam fs s) :
    Panel I A anchors fs amount jobs 0 (Batch.allArcs jobs sol) := by
  induction jobs with
  | nil => exact .nil ..
  | cons j jobs ih =>
    rw [all_cons]
    exact ((a j (.head _)).panel h).join (ih (fun j m => a j (.tail _ m))) (by grind)


end Series

end Restricted

end Orienteering.Growth.Completion
