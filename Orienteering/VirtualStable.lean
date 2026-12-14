import Orienteering.VirtualOrder

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Virtual
variable {b : Wood V} {H' ds qs : Pairs V} {e : V × V} {u : V}


theorem Same.real (eq : Same (seed I H) (seed I H')) (fs : List (Frame V)) (xs : List V) :
    Completion.real I H fs xs = Completion.real I H' fs xs := by
  rw [real_eq,real_eq,eq.scan I (links fs)]

theorem boundary (off : ¬ hits (onPath H) (accepts p)) (I : Instance V)
    (fs : List (Frame V)) (xs : List V) :
    boundaryList (finish I H fs).links xs p =
      boundaryList (accepted I (seed I H) (links fs)).reverse xs p := by
  let cond := fun e : V × V => decide (e.1 ∈ xs ∧ e.2 ∈ xs ∧ p e.1 = true ∧ ¬ p e.2 = true)
  have out (u v : V) (m : (seed I H).graph.edge u v) : cond (u,v) ≠ true := by
    intro yes
    exact off ⟨u,used m,(of_decide_eq_true yes).2.2.1⟩
  have old : (seed I H).links.filter cond = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨i,j⟩ m
    exact out i j (.inl m)
  have back : ((seed I H).links.map Prod.swap).filter cond = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e m
    obtain ⟨⟨i,j⟩,a,rfl⟩ := List.mem_map.mp m
    exact out j i (.inr a)
  unfold cond at old back
  unfold boundaryList
  rw [finish,scan_eq,List.map_append]
  simp only [List.filter_append,List.append_nil,old,back]

theorem same_rules (h : History I A lam fs s)
    (on : ∀ x, A x = true ∨ onPath H x ↔ A x = true ∨ onPath H' x) :
    rules H fs = rules H' fs := by
  apply List.filter_congr
  intro p m
  have rule := rules_iff.mpr ⟨p,m,rfl⟩
  have no (v : V) (mem : accepts p v) : A v ≠ true := fun a => h.safe a rule mem
  apply Bool.eq_iff_iff.mpr
  rw [avoids,avoids]
  constructor
  · rintro c ⟨x,m,k⟩
    exact c ⟨x,((on x).mpr (.inr m)).resolve_left (no x k),k⟩
  rintro c ⟨x,m,k⟩
  exact c ⟨x,((on x).mp (.inr m)).resolve_left (no x k),k⟩

theorem Same.keep (eq : Same (seed I H) (seed I H')) (h : History I A lam fs s)
    (on : ∀ x, A x = true ∨ onPath H x ↔ A x = true ∨ onPath H' x) :
    Completion.keep I H fs = Completion.keep I H' fs := by
  have rr := same_rules h on
  have ee (xs : List V) :
      (rules H fs).filter (eligible (finish I H fs).links xs) =
      (rules H fs).filter (eligible (finish I H' fs).links xs) := by
    apply List.filter_congr
    intro p m
    have off := (avoids H p).mp (List.mem_filter.mp m).2
    have off' := (avoids H' p).mp (List.mem_filter.mp (show p ∈ rules H' fs by rw [← rr]; exact m)).2
    rw [eligible,eligible,boundary off,boundary off',eq.scan I (links fs)]
  unfold Completion.keep
  rw [← rr]
  generalize I.vertices.length = n
  generalize I.vertices = xs
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [sweep,sweep,ee]
    split
    · rfl
    exact ih _


end Virtual

end Orienteering.Growth.Completion
