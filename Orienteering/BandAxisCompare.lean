import Orienteering.BandAxisOwnership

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

variable {f : V → Bool}

theorem same_comparison (nn : 0 ≤ β)
    (hit : Contacts I a R β us (route x y zs))
    (keep : ∀ v ∈ route x y zs, f v)
    (inside : ∀ v ∈ route x y zs, v ∉ L.past i ∧ v ∈ L.past j) :
    let J := localMetric I L i j a x us β nn f
    length J x y zs = length I x y zs ∧ reward J x y zs = reward I x y zs := by
  intro J
  let K := baseMetric I L i j x f
  constructor
  · rw [← Strip.route_length,← Strip.route_length]
    let E := focused K x (available I a x us β f)
    refine Eq.trans (hit.no_loss E nn (p := coord I a x us β f)
      (fun _ m => coord_eq hit keep m x)) ?_
    apply agrees_along
    intro u m v n
    change I.d (rep I a x us β f u) (rep I a x us β f v) = _
    rw [rep_eq hit keep m,rep_eq hit keep n]
  have ⟨verts,weights⟩ := common_profiles K (axis I a x f) x nn us
  unfold reward value
  rw [show J.vertices = I.vertices from verts]
  generalize I.vertices = ls
  induction ls with
  | nil => rfl
  | cons v ls ih =>
    rw [Orienteering.collect,Orienteering.collect,ih]
    by_cases m : v ∈ route x y zs
    · have own : assigned L i j v = true := decide_eq_true (inside v m)
      have hv : J.w v = I.w v := by
        refine Eq.trans (congrFun weights v) (Eq.trans (if_pos (retained hit keep m x)) ?_)
        change (if assigned L i j v then (if f v then I.w v else 0) else 0) = _
        rw [if_pos own,if_pos (keep v m)]
      rw [if_pos m,if_pos m,hv]
    rw [if_neg m,if_neg m]

theorem location (nn : 0 ≤ β)
    (hit : Contacts I a R β us (route x y zs))
    (keep : ∀ v ∈ route x y zs, f v)
    (bj : j ≤ ports.length+1)
    (fst : (labels I a b ports).vertex i = x)
    (nested : (labels I a b ports).past i ⊆ (labels I a b ports).past j)
    (sx : s.x = x) (sy : s.y = y) (w : Guess V) :
    let J := localMetric I (labels I a b ports) i j a x us β nn f
    Located J (plan s J w) I a b y (restoreAt I a x us β f) ports i j := by
  intro J
  refine ⟨ownership I _ _ _ _ _ _ _ _,?_,?_,bj,nested⟩
  · change some (rep I a x us β f s.x) = _
    rw [sx,rep_eq hit keep (.head _),fst]
  change some (rep I a x us β f s.y) = _
  have ymem : y ∈ route x y zs := by simp [route]
  rw [sy,rep_eq hit keep ymem]

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
