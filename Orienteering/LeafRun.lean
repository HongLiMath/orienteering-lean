import Orienteering.LeafOrder

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

def dropSet (xs : List V) (p : V → Bool) := xs.filter fun z => !p z

omit [DecidableEq V] in
theorem dropSet_eq (xs : List V) (p : V → Bool) :
    members (dropSet xs p) = rest (members xs) (accepts p) := by
  funext v
  simp [dropSet,members,rest,accepts]

/-- Recurse on the chosen part and the remainder. The fuel bounds
depth. Both subcalls have disjoint sets of vertices to remove. -/
def peelRun (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p : V → Bool) : Nat → List V
  | 0 => []
  | n+1 =>
    match pick I f bs ps xs p with
    | none => (xs.find? p).toList
    | some r => peelRun I f bs ps xs r n ++ peelRun I f bs ps (dropSet xs r) p n

omit [DecidableEq V] in
theorem one_step (h : Ready T E U S) (uv : U v) (sv : S v)
    (only : ∀ w, U w → S w → w = v) : Order (Good T E U S) U (rest U S) [v] := by
  have eq : rest U (one v) = rest U S := by
    funext w
    exact propext ⟨fun t => ⟨t.1,fun sw => t.2 (only w t.1 sw)⟩,
      fun t => ⟨t.1,fun e => t.2 ((show w = v from e).symm ▸ sv)⟩⟩
  refine .del uv ⟨uv,sv,?_,?_,?_⟩ (by rw [eq]; exact .stop _)
  · obtain ⟨x,y,he⟩ := h.exit
    obtain ⟨ux,uy,sx,sy,xy⟩ := he.1
    refine ⟨x,y,⟨ux,uy,only x ux sx,fun hy => sy ((show y = v from hy).symm ▸ sv),xy⟩,?_⟩
    rintro a b ⟨ua,ub,av,bv,ab⟩
    exact he.2 a b ⟨ua,ub,(show a = v from av).symm ▸ sv,fun sb => bv (only b ub sb),ab⟩
  · rintro D _ d ⟨x,y,he⟩
    exact (only x he.1.1 (d he.1.2.2.1)) ▸ he.1.2.2.1
  · exact fun _ hw hn => (hn hw).elim

theorem peelRun_ok (h : Lists T bs ps) (a : Ready T f.graph (members xs) (accepts p))
    (fuel : number I.vertices (both (members xs) (accepts p)) ≤ n) :
    Order (Good T f.graph (members xs) (accepts p)) (members xs)
      (rest (members xs) (accepts p)) (peelRun I f bs ps xs p n) := by
  induction n generalizing xs p with
  | zero =>
    obtain ⟨x,y,e⟩ := a.exit
    have lt : number I.vertices (fun _ => False) < number I.vertices (both (members xs) (accepts p)) :=
      number_strict _ (fun _ h => False.elim h) (I.complete x) ⟨e.1.1,e.1.2.2.1⟩ id
    omega
  | succ n ih =>
    rw [peelRun]
    cases eq : pick I f bs ps xs p with
    | none =>
      cases found : xs.find? p with
      | none =>
        obtain ⟨x,y,e⟩ := a.exit
        exact (List.find?_eq_none.mp found _ e.1.1 e.1.2.2.1).elim
      | some v =>
        have mv := List.mem_of_find?_eq_some found
        have pv := List.find?_some found
        exact one_step a mv pv (pick_none h a eq mv pv)
    | some r =>
      have k := pick_ok h eq
      obtain ⟨q,wq,dq,aq⟩ := k.proper
      have smaller : number I.vertices (both (members xs) (accepts r)) <
          number I.vertices (both (members xs) (accepts p)) :=
        number_strict _ (fun _ t => ⟨t.1,k.inside t.2⟩) (I.complete q) ⟨wq,dq⟩ (fun h => aq h.2)
      have fst := ih (k.subready a) (by omega)
      have first := fst.promote (P := Good T f.graph (members xs) (accepts p))
        (fun _ t => t) a.whole (fun up keep conn step => k.during up keep conn step)
      obtain ⟨i,j,ep⟩ := k.exit
      have shorter : number I.vertices (both (rest (members xs) (accepts r)) (accepts p)) <
          number I.vertices (both (members xs) (accepts p)) :=
        number_strict _ (fun _ t => ⟨t.1.1,t.2⟩) (I.complete i)
          ⟨ep.1.1,k.inside ep.1.2.2.1⟩ (fun t => t.1.2 ep.1.2.2.1)
      have more := ih (xs := dropSet xs r) (p := p) (by rw [dropSet_eq]; exact k.remaining a)
        (by rw [dropSet_eq]; omega)
      rw [dropSet_eq] at more
      have last := more.promote (P := Good T f.graph (members xs) (accepts p))
        (fun _ t => t) (k.remaining a).whole (fun up _ _ step => k.after up step)
      have endEq : rest (rest (members xs) (accepts r)) (accepts p) =
          rest (members xs) (accepts p) := by
        funext v
        exact propext ⟨fun t => ⟨t.1.1,t.2⟩,
          fun t => ⟨⟨t.1,fun av => t.2 (k.inside av)⟩,t.2⟩⟩
      rw [endEq] at last
      exact first.thenDo last

end Wood

end Orienteering.Growth.Param
