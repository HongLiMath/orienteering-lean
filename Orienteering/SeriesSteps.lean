import Orienteering.SeriesPlace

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


theorem Fits.steps (p : Fits I A anchors a d₀) (h : History I A lam fs s)
    (fixed : A x) (left : ∀ j ∈ d₀.groups, End I A anchors fs amount j (sol j))
    (right : ∀ j ∈ d₀.groups, End I A anchors fs amount j (alt j))
    (loc : ∀ j ∈ d₀.groups, Local I A anchors κ α j) :
    Through (Both I A κ (Placed I A anchors a fs amount α d₀))
      (d₀.changes (hubAt x) sol alt) (d₀.edges sol) (d₀.edges alt) := by
  induction p with
  | stop => exact .stay _
  | gap eq _ ih =>
    exact (ih left right loc).map id (fun _ _ m d =>
      ⟨m,d.1,d.2.1.gap eq,d.2.2.gap eq⟩)
  | @win u jobs links devs axis d p fits ih =>
    obtain ⟨hl,tl⟩ := List.forall_mem_append.mp left
    obtain ⟨hr,tr⟩ := List.forall_mem_append.mp right
    obtain ⟨a,b⟩ := List.forall_mem_append.mp loc
    have first := shift_spec (rng := hubAt x) h fixed hl hr
      (fun j m => ⟨(a j m).hub _,(a j m).small⟩)
    have tail := ih tl tr b
    have rest := fits.endpoints h tl
    have head := end_panel hr h
    rw [Layout.changes,Layout.edges,Layout.edges]
    apply Through.append (H' := (Batch.allArcs jobs alt ++ links) ++ d.edges sol)
    · apply Through.lifted first
      intro u v k
      exact ⟨(k.1.right _).right _,rest.win p k.2.1 (by grind),rest.win p k.2.2 (by grind)⟩
    apply Through.lifted tail
    intro u v k
    exact ⟨k.1.left _,k.2.1.win p head (by grind),k.2.2.win p head (by grind)⟩

omit [DecidableEq V] in
theorem Layout.changes_size (d : Layout V) (rng : Group V → V) (sol alt : Group V → List (Trip V)) :
    (d.changes rng sol alt).length =
      (Batch.allArcs d.groups sol).length + (Batch.allArcs d.groups alt).length +
      (Batch.unionPaths d.groups sol).length + (Batch.unionPaths d.groups alt).length +
      d.groups.length := by
  induction d with
  | stop => rfl
  | gap _ _ ih => exact ih
  | win _ jobs links devs _ d ih =>
    simp only [Layout.changes,Layout.groups,lifted,List.length_append,List.length_map,
      shift_size,Batch.allArcs,Batch.unionPaths,arcs,List.flatMap_append] at *
    omega


end Series

end Restricted

end Orienteering.Growth.Completion
