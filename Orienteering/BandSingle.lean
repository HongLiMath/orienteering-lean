import Orienteering.BandTreeTests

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

variable {i j : V}

theorem pair_sides (J : Instance V) (pair : Paired (requests x y [(u,v)]) ts) :
    let f := (seed J (arcs ts)).name
    f x = f y ∧ f u = f v := by
  obtain ⟨eq,perm⟩ := components J pair
  have left := perm.symm.subset (List.Mem.head [])
  exact ⟨eq,List.mem_singleton.mp left⟩

theorem pair_outside (J : Instance V) (pair : Paired (requests x y [(u,v)]) ts)
    (apart : (seed J (arcs ts)).name v ≠ (seed J (arcs ts)).name x) :
    central J x y [(u,v)] (arcs ts) = [] := by
  obtain ⟨one,two⟩ := pair_sides J pair
  let H := arcs ts
  have same : Virtual.Same (seed J ((x,y)::(u,v)::H)) (seed J H) := by
    apply Virtual.same_of_cover
    · intro e m
      rcases List.mem_cons.mp m with rfl|m
      · exact one
      rcases List.mem_cons.mp m with rfl|m
      · exact two
      exact Wood.scan_covers J (Wood.empty V) m
    intro e m
    exact Wood.scan_covers J (Wood.empty V) (.tail _ (.tail _ m))
  have off : ¬ mainSide J x y [(u,v)] H u := fun yes =>
    apart (two.symm.trans (same.1 (of_decide_eq_true yes)))
  change ([(u,v)] : List (V × V)).filter (fun e => mainSide J x y [(u,v)] H e.1) = []
  simp [off]

theorem pair_cover (J : Instance V) (pair : Paired (requests x y [(u,v)]) ts)
    (hi : i = x ∨ i = y) (hj : j = u ∨ j = v) :
    let B := mark x y x y (requests x y [(u,v)])
    Covers J B (arcs ts) [j,i] ∧ TreeCost J B [j,i] (J.d i j) := by
  intro B
  have marks (w : V) : B w ↔ w = x ∨ w = y ∨ w = u ∨ w = v := by
    simp only [B,mark,requests,List.any_cons,List.any_nil,Bool.or_eq_true,
      decide_eq_true_eq,List.mem_cons,List.not_mem_nil]
    grind
  have pi := (marks i).2 (by grind)
  have pj := (marks j).2 (by grind)
  obtain ⟨first,last⟩ := pair_sides J pair
  constructor
  · intro w fixed
    have h := (marks w).1 fixed
    by_cases top : w = x ∨ w = y
    · exact ⟨i,.tail _ (.head _),pi,by grind⟩
    exact ⟨j,.head _,pj,by grind⟩
  simpa only [Rat.zero_add] using
    (TreeCost.attach (J:=J) (.start _ pi) (.head _) pj)

theorem pair_only (J : Instance V) (pair : Paired (requests x y [(u,v)]) ts)
    (same : (seed J (arcs ts)).name v = (seed J (arcs ts)).name x) :
    Covers J (mark x y x y (requests x y [(u,v)])) (arcs ts) [x] := by
  have r := cover_roots J pair
  have eq := one_component (x:=x) (y:=y) (qs:=[(u,v)]) J (arcs ts)
    (by intro z mz; simp [requests] at mz; grind)
  dsimp only at r
  rwa [eq] at r

end Whole

end Orienteering.Discount.Carve.Band.Boundary
