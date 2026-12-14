import Orienteering.BandAxisTrim

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

def assigned (L : DP.Labels V) (i j : Nat) (v : V) :=
  decide (v ∉ L.past i ∧ v ∈ L.past j)


def baseMetric (I : Instance V) (L : DP.Labels V) (i j : Nat) (x : V) (f : V → Bool) :=
  Cuts.muted (focused I x f) (assigned L i j)

/-- State labels determine the reward, the fine samples determine the
candidate vertices, and the boundary vertices determine the metric. -/
def localMetric (I : Instance V) (L : DP.Labels V) (i j : Nat) (a x : V)
    (us : List V) (β : Rat) (nn : 0 ≤ β) (f : V → Bool) :=
  Carve.Band.Boundary.common (baseMetric I L i j x f) (axis I a x f) x us β nn

def restoreAt (I : Instance V) (a x : V) (us : List V) (β : Rat) (f : V → Bool) (v : V) :=
  some (rep I a x us β f v)

theorem lower_distance (I : Instance V) (L : DP.Labels V) (i j : Nat) (a x : V)
    (us : List V) (nn : 0 ≤ β) (f : V → Bool) (u v : V) :
    I.d (rep I a x us β f u) (rep I a x us β f v) ≤ (localMetric I L i j a x us β nn f).d u v :=
  common_below (baseMetric I L i j x f) (axis I a x f) x nn us u v

theorem ownership (I : Instance V) (L : DP.Labels V) (i j : Nat) (a x : V)
    (us : List V) (nn : 0 ≤ β) (f : V → Bool) :
    Projection (localMetric I L i j a x us β nn f) I (restoreAt I a x us β f) L i j := by
  let K := baseMetric I L i j x f
  let J := localMetric I L i j a x us β nn f
  let h := available I a x us β f
  have eq (v : V) : J.w v =
      if h v then (if assigned L i j v then (if f v then I.w v else 0) else 0) else 0 :=
    congrFun (common_profiles K (axis I a x f) x nn us).2 v
  have keep (v : V) (pos : 0 < J.w v) :
      h v ∧ assigned L i j v ∧ f v := by
    rw [eq] at pos
    split at pos
    · split at pos
      · split at pos
        · exact ⟨by assumption,by assumption,by assumption⟩
        exact False.elim (Rat.lt_irrefl pos)
      exact False.elim (Rat.lt_irrefl pos)
    exact False.elim (Rat.lt_irrefl pos)
  have idAt (v : V) (pos : 0 < J.w v) : restoreAt I a x us β f v = some v := by
    change some (retract x f (retract x h v)) = _
    simp only [retract,(keep v pos).1,(keep v pos).2.2,if_true]
  constructor
  · intro u v w z left right
    rw [← Option.some.inj left,← Option.some.inj right]
    exact lower_distance I L i j a x us nn f u v
  · intro v pos
    obtain ⟨m,own,hv⟩ := keep v pos
    refine ⟨v,idAt v pos,?_,of_decide_eq_true own⟩
    change J.w v ≤ I.w v
    rw [eq,if_pos m,if_pos own,if_pos hv]
    exact Rat.le_refl
  intro u v up vp same
  rw [idAt u up,idAt v vp] at same
  exact Option.some.inj same

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
