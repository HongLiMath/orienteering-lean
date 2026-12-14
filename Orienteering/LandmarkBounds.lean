import Orienteering.LandmarkReport

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)


include ok in
theorem scan_report (cmp : Compared r qs ds) (cheap : Bool) (H : Pairs V) :
    Report I (r.blocks I) (r.error I) cheap H qs ds (scan I r cheap H qs) := by
  induction cmp generalizing H with
  | nil =>
    change Report _ _ _ _ _ [] [] []
    constructor
    · change 0 ≤ bill _ _ _ []
      rw [bill,zero_earned,total]; grind
    · intro _
      change 6*bill _ _ _ [] ≤ total _ []
      rw [bill,zero_earned,total]; grind
    change 6*bill _ _ _ [] + total (metric I) [] - total (metric I) [] ≤
      6*(objective (metric I) _ 1 [] + earned _ [] + (List.length ([] : Pairs V):Rat)*_)
    rw [bill,zero_earned,empty_cost]
    simp only [total,List.length_nil]; grind
  | @add e es qs ds req tail ih =>
    have p := attempt ok req H
    rw [scan]
    split
    · next good =>
      apply carry p.lower p.upper _ (ih _) e
      intro h
      simp only [keep,h,Bool.not_true,Bool.false_or,decide_eq_true_eq] at good
      exact Rat.le_trans good (one_arc p.path I)
    next no =>
      apply leave _ (ih H)
      have hi := p.upper
      have over : ¬ 6*bill I (r.blocks I) H (trial I r H e) ≤ metric I e :=
        fun s => no (by simp [keep,s])
      grind

def slack (I : Instance V) (r : Settings V) (H qs ds : Pairs V) :=
  objective (metric I) (available (r.blocks I) H) 1 ds + (qs.length:Rat)*r.error I

include ok in
theorem scan_all (cmp : Compared r qs ds) (H : Pairs V) :
    let ts := scan I r false H qs
    served ts = qs ∧ total (metric I) (arcs ts) -
      2*earned (available (r.blocks I) H) (arcs ts) ≤ slack I r H qs ds := by
  have full := (scan_routes ok cmp false H).full rfl
  have eq := (scan_report ok cmp false H).account
  rw [full,bill] at eq
  exact ⟨full,by unfold slack; grind⟩

include ok in
theorem scan_cheap (cmp : Compared r qs ds) :
    let K := arcs (scan I r true [] qs)
    let h := total (metric I) K
    let earnedK := earned (r.blocks I) K
    5*h ≤ 6*earnedK ∧ earnedK ≤ h ∧
      total (metric I) qs ≤ 7*h + 6*slack I r [] qs ds := by
  have low := served_length I (scan_routes ok cmp true []).good
  have h := scan_report ok cmp true []
  have a := h.low
  have b := h.inexpensive rfl
  have c := h.account
  dsimp only
  unfold slack
  simp only [bill,no_use] at a b c ⊢
  grind

end Orienteering.Discount.Landmark
