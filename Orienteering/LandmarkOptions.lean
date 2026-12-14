import Orienteering.LandmarkFit

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}


include ok in
theorem corrections (cnt : 1 ≤ r.count) (row : Row r.zone pins u v qs)
    (cmp : Compared r qs ds) (divide : Divide qs es ps) (H : Pairs V) :
    let l := scan I r false H es
    let a := scan I r false H ps
    Pass I r qs H l ∧ served l = es ∧ Pass I r qs H a ∧ served a = ps := by
  obtain ⟨_,_,cl,cr,_⟩ := divide.partition cmp
  have size := divide.perm.length_eq
  rw [List.length_append] at size
  have eq := direct_split I r divide
  have l := direct_nonneg ok es
  have a := direct_nonneg ok ps
  refine ⟨subpass ok cnt row cl ?_ (by omega) (by grind) _ _,
    (scan_routes ok cl false H).full rfl,subpass ok cnt row cr ?_ (by omega) (by grind) _ _,
    (scan_routes ok cr false H).full rfl⟩
  · exact fun _ m => divide.perm.subset (List.mem_append.mpr (.inl m))
  exact fun _ m => divide.perm.subset (List.mem_append.mpr (.inr m))

def choose (I : Instance V) (bs : List (Block V)) (ts us : List (Trip V)) :=
  if profit I bs (arcs ts) ≤ profit I bs (arcs us) then us else ts

theorem choose_spec (l : Bounded I r pins u v qs ts) (a : Bounded I r pins u v qs us) :
    let bs := r.blocks I
    let res := choose I bs ts us
    Bounded I r pins u v qs res ∧ profit I bs (arcs ts) ≤ profit I bs (arcs res) ∧
      profit I bs (arcs us) ≤ profit I bs (arcs res) := by
  dsimp only [choose]
  split
  · exact ⟨a,by assumption,Rat.le_refl⟩
  exact ⟨l,Rat.le_refl,by grind⟩

def closeBest (I : Instance V) (r : Settings V) (u v : V) (qs : Pairs V) :=
  let kept := scan I r true [] qs
  let H := arcs kept
  let returns := scan I r false H (served kept)
  let rest := scan I r false H (omitted I r [] qs)
  choose I (r.blocks I) (paired kept returns) (tour u v (blend I r [] qs rest))

end Orienteering.Discount.Landmark
