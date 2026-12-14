import Orienteering.MixZero

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}


theorem no_change (I : Instance V) (f : Wood V) (es : Pairs V)
    (inside : ∀ e ∈ es, f.name e.1 = f.name e.2) : Wood.scan I f es = f := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp inside
    rw [Wood.scan,Wood.add,if_pos a,ih b]

theorem redundant (I : Instance V) (f : Wood V) (es : Pairs V) :
    Wood.scan I (Wood.scan I f es) es = Wood.scan I f es :=
  no_change I _ _ (fun _ e => Wood.scan_covers I f e)

theorem right (I : Instance V) (A : V → Bool) (H : Pairs V) (lo : 0 ≤ l) (hi : 0 ≤ r) :
    spliceTree I A H l r 0 = finish I H (run I A r).periods := by
  unfold spliceTree
  rw [extend,finish,zero I A lo hi,← finish]
  obtain ⟨es,h⟩ := prefix_edges I A r 0
  change Wood.scan I (finish I H (frames I A r 0)) (links (run I A r).periods) = _
  change links (run I A r).periods = links (frames I A r 0) ++ es at h
  unfold finish
  rw [h,Wood.scan_append,redundant,Wood.scan_append]

theorem complete (a : Sound I A s) (n : Nat) : 0 ≤ time (simulate I s n).periods ∧
    ∀ t, time (simulate I s n).periods ≤ t → initialPart I s t n = (simulate I s n).periods := by
  induction n generalizing s with
  | zero => exact ⟨Rat.le_refl,fun _ _ => rfl⟩
  | succ n ih =>
    cases e : next I s with
    | none => simp only [simulate,initialPart,e]; exact ⟨Rat.le_refl,fun _ _ => trivial⟩
    | some o =>
      obtain ⟨nn,tail⟩ := ih (a.step e)
      have pos := delay a e
      simp only [simulate,initialPart,e]
      refine ⟨Rat.add_nonneg pos nn,?_⟩
      intro t cover
      change o.1 + time (simulate I (step I s o) n).periods ≤ t at cover
      rw [if_pos (show o.1 ≤ t by grind),tail _ (by grind)]

theorem left (fixed : A x = true) (H : Pairs V) (lo : 0 ≤ l)
    (cover : ∀ v, I.d x v ≤ t) (r : Rat) :
    spliceTree I A H l r t = finish I H (run I A l).periods := by
  have all : frames I A l t = (run I A l).periods :=
    (complete (Growth.initial I A lo) _).2 _ ((record I A lo).1.deadline fixed cover)
  rw [spliceTree,all,extend]
  apply no_change
  intro e _
  have span := connected I lo fixed
  exact joins (record I A lo).1 H ((span e.1).trans (span e.2).symm)


end Mix

end Orienteering.Growth.Completion
