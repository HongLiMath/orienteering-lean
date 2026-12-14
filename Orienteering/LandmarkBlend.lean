import Orienteering.LandmarkDouble

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)


/-- Replay the decisions of the first scan, inserting the replacement
trip at each rejected request. -/
def blend (I : Instance V) (r : Settings V) (H : Pairs V) :
    Pairs V → List (Trip V) → List (Trip V)
  | [], _ => []
  | e::qs, us =>
    let path := trial I r H e
    if keep I r true H e path then
      ⟨e.1,e.2,path⟩ :: blend I r (H++path) qs us
    else match us with
      | [] => []
      | a::rest => a :: blend I r H qs rest

include ok in
theorem blend_spec (cmp : Compared r qs ds) {us : List (Trip V)}
    (same : served us = omitted I r H qs) (good : ValidTrips r.zone us) :
    let vs := blend I r H qs us
    served vs = qs ∧ ValidTrips r.zone vs ∧
      (arcs vs).Perm (arcs (scan I r true H qs) ++ arcs us) := by
  induction cmp generalizing H us with
  | nil =>
    simp [served,omitted] at same
    subst us
    exact ⟨rfl,by simp [blend,ValidTrips],.nil⟩
  | @add e es qs ds req tail ih =>
    dsimp only
    rw [omitted] at same
    rw [blend.eq_def,scan]
    dsimp only
    split
    · next yes =>
      rw [if_pos yes] at same
      obtain ⟨eq,v,perm⟩ := ih same good
      have l := attempt ok req H
      refine ⟨congrArg (List.cons e) eq,?_,?_⟩
      · intro q m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨l.path,l.legal⟩
        exact v q m
      simpa only [arcs,List.flatMap_cons,List.append_assoc] using
        (perm.append_left (trial I r H e))
    next no =>
      rw [if_neg no] at same
      cases us with
      | nil => simp [served] at same
      | cons a us =>
        have h := List.cons.inj same
        obtain ⟨eq,v,perm⟩ := ih h.2 (fun u m => good u (.tail _ m))
        refine ⟨(congrArg (fun pair => pair :: served (blend I r H qs us)) h.1).trans (congrArg (List.cons e) eq),?_,?_⟩
        · intro q m
          rcases List.mem_cons.mp m with rfl | m
          · exact good q (.head _)
          exact v q m
        change (a.arcs ++ arcs (blend I r H qs us)).Perm
          (arcs (scan I r true H qs) ++ (a.arcs ++ arcs us))
        apply (perm.append_left _).trans
        rw [← List.append_assoc,← List.append_assoc]
        exact List.perm_append_comm.append_right _

end Orienteering.Discount.Landmark
