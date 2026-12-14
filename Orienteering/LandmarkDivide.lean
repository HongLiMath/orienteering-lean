import Orienteering.LandmarkBounds

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)


/-- Keep the two possible parity corrections in the original order.
Neither correction needs a matching algorithm. -/
def omitted (I : Instance V) (r : Settings V) (H : Pairs V) : Pairs V → Pairs V
  | [] => []
  | e::qs =>
    let path := trial I r H e
    if keep I r true H e path then omitted I r (H++path) qs
    else e :: omitted I r H qs

inductive Divide : Pairs V → Pairs V → Pairs V → Prop where
  | nil : Divide [] [] []
  | take {e as bs cs} : Divide as bs cs → Divide (e::as) (e::bs) cs
  | skip {e as bs cs} : Divide as bs cs → Divide (e::as) bs (e::cs)

theorem division (I : Instance V) (r : Settings V) (H qs : Pairs V) :
    Divide qs (served (scan I r true H qs)) (omitted I r H qs) := by
  induction qs generalizing H with
  | nil => exact .nil
  | cons e qs ih =>
    rw [scan,omitted]
    split
    · exact .take (ih _)
    exact .skip (ih _)

omit [DecidableEq V] in
theorem Divide.perm (h : Divide qs es ds) : (es++ds).Perm qs := by
  induction h with
  | nil => exact .nil
  | take _ ih => exact ih.cons _
  | skip _ ih => exact List.perm_middle.trans (ih.cons _)

omit [DecidableEq V] in
theorem Divide.partition (h : Divide qs H K) (cmp : Compared r qs es) :
    ∃ ps ds, Compared r H ps ∧ Compared r K ds ∧ (ps++ds).Perm es := by
  induction cmp generalizing H K with
  | nil =>
    cases h
    exact ⟨[],[],.nil,.nil,.nil⟩
  | @add e es qs ds req tail ih =>
    cases h with
    | take a =>
      obtain ⟨ps,ts,l,u,perm⟩ := ih a
      exact ⟨_,_,.add req l,u,by rw [List.append_assoc]; exact perm.append_left _⟩
    | skip a =>
      obtain ⟨ps,ts,l,u,perm⟩ := ih a
      refine ⟨_,_,l,.add req u,?_⟩
      rw [← List.append_assoc]
      exact (List.Perm.append_right _ List.perm_append_comm).trans
        (by rw [List.append_assoc]; exact perm.append_left _)

end Orienteering.Discount.Landmark
