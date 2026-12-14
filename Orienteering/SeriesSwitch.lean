import Orienteering.SeriesPanel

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


def shift (rng : Group V → V) (sol alt : Group V → List (Trip V)) :
    List (Group V) → Moves V
  | [] => []
  | j::jobs =>
    lifted (· ++ Batch.allArcs jobs sol) (connect (rng j) (sol j) (alt j)) ++
    lifted (arcs (alt j) ++ ·) (shift rng sol alt jobs)

omit [DecidableEq V] in
theorem shift_size (rng : Group V → V) (sol alt : Group V → List (Trip V))
    (jobs : List (Group V)) :
    (shift rng sol alt jobs).length =
      (Batch.allArcs jobs sol).length + (Batch.allArcs jobs alt).length +
      (Batch.unionPaths jobs sol).length + (Batch.unionPaths jobs alt).length + jobs.length := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih =>
    simp only [shift,lifted,List.length_append,List.length_map,connect_size,
      all_cons,Batch.unionPaths,List.flatMap_cons,List.length_cons] at *
    omega

/-- The individual allowances add. Only one group needs its detour
allowance at any instant, including the permutation of spokes. -/
theorem shift_spec (h : History I A lam fs s) (fixed : A x)
    (left : ∀ j ∈ jobs, End I A anchors fs amount j (sol j))
    (right : ∀ j ∈ jobs, End I A anchors fs amount j (alt j))
    (small : ∀ j ∈ jobs, Hub I j.zone (rng j) κ ∧ (j.qs.length : Rat)*κ ≤ α) :
    Through (Both I A κ (Panel I A anchors fs amount jobs α)) (shift rng sol alt jobs)
      (Batch.allArcs jobs sol) (Batch.allArcs jobs alt) := by
  induction jobs with
  | nil => exact .stay _
  | cons j jobs ih =>
    have l₀ := left j (.head _)
    have r₀ := right j (.head _)
    have l₁ := List.forall_mem_cons.mp left |>.2
    have r₁ := List.forall_mem_cons.mp right |>.2
    have tail := ih l₁ r₁ (List.forall_mem_cons.mp small).2
    have extra := small j (.head _)
    have first := connect_spec extra.1 fixed l₀.trips l₀.pairs r₀.trips r₀.pairs
    have old := end_panel l₁ h
    have new := r₀.panel h
    rw [shift,all_cons,all_cons]
    apply Through.append (H' := arcs (alt j) ++ Batch.allArcs jobs sol)
    · apply Through.lifted first
      intro u v b
      have le : (j.qs.length : Rat)*κ + 0 ≤ α := by rw [Rat.add_zero]; exact extra.2
      exact ⟨b.1.right _,(b.2.1.panel h l₀.low r₀.low).join old le,
        (b.2.2.panel h l₀.low r₀.low).join old le⟩
    apply Through.lifted tail
    intro u v b
    exact ⟨b.1.left _,new.join b.2.1 (by grind),new.join b.2.2 (by grind)⟩


end Series

end Restricted

end Orienteering.Growth.Completion
