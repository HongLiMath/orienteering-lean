import Orienteering.BandSourceRoots

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

theorem names (J : Instance V) (pair : Paired ds ts) :
    let label := (seed J (arcs ts)).name
    ((ds.map Prod.fst).map label).Perm ((ds.map Prod.snd).map label) := by
  intro label
  have eq : (ts.map Trip.src).map label = (ts.map Trip.dst).map label := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro t m
    have path := (pair.paths _ m).1
    rcases finish_used path with e|h
    · simp only [Function.comp_apply,e]
    exact (Growth.Completion.along J path
      (fun e me => List.mem_flatMap.mpr ⟨_,m,me⟩) h).symm
  rw [← pair.froms,eq]
  exact pair.tos.map _

theorem request_counts (label : V → V) (x y : V) (qs : List (V × V)) (z : V) :
    ((requests x y qs).map Prod.fst |>.map label).count z =
      2*((qs.map Prod.snd).map label).count z + (if label x == z then 1 else 0) ∧
    ((requests x y qs).map Prod.snd |>.map label).count z =
      2*((qs.map Prod.fst).map label).count z + (if label y == z then 1 else 0) := by
  induction qs generalizing y with
  | nil => simp [requests,List.count_cons]
  | cons e qs ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨a,b⟩ := ih u
    simp only [requests,List.map_cons,List.count_cons,a,b]
    constructor <;> omega

/-- Every path component sees the same number of starts and ends
of reversed pieces. The two unpaired terminals are together. -/
theorem components (J : Instance V) (pair : Paired (requests x y qs) ts) :
    let label := (seed J (arcs ts)).name
    label x = label y ∧ ((qs.map Prod.snd).map label).Perm ((qs.map Prod.fst).map label) := by
  intro label
  have same (z : V) := List.perm_iff_count.mp (names J pair) z
  have eq : label x = label y := by
    by_cases e : label x = label y
    · exact e
    specialize same (label x)
    obtain ⟨a,b⟩ := request_counts label x y qs (label x)
    rw [a,b,if_pos (beq_self_eq_true _),if_neg (fun h => e (eq_of_beq h).symm)] at same
    omega
  refine ⟨eq,List.perm_iff_count.mpr (fun z => ?_)⟩
  specialize same z
  obtain ⟨a,b⟩ := request_counts label x y qs z
  rw [a,b,eq] at same
  omega

end Whole

end Orienteering.Discount.Carve.Band.Boundary
