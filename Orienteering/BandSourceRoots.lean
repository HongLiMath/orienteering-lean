import Orienteering.BandSource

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

/-- The last source in each component represents every path in that
component. This changes only the analysis of the output forest. -/
def roots (J : Instance V) (H : List (V × V)) : List V → List V
  | [] => []
  | v::vs =>
    if vs.any (fun w => decide ((seed J H).name v = (seed J H).name w)) then roots J H vs
    else v::roots J H vs

theorem represent (J : Instance V) (H : List (V × V)) (m : z ∈ vs) :
    ∃ w ∈ roots J H vs, w ∈ vs ∧ (seed J H).name z = (seed J H).name w := by
  induction vs generalizing z with
  | nil => cases m
  | cons u vs ih =>
    rw [roots]
    split
    · next eq =>
      rcases List.mem_cons.mp m with rfl|mem
      · obtain ⟨v,mv,d⟩ := List.any_eq_true.mp eq
        obtain ⟨w,h,t,g⟩ := ih mv
        exact ⟨w,h,.tail _ t,(of_decide_eq_true d).trans g⟩
      obtain ⟨w,h,t,g⟩ := ih mem
      exact ⟨w,h,.tail _ t,g⟩
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨_,.head _,.head _,rfl⟩
    obtain ⟨w,h,t,g⟩ := ih mem
    exact ⟨w,.tail _ h,.tail _ t,g⟩

theorem one_component (J : Instance V) (H : List (V × V))
    (conn : ∀ z ∈ (requests x y qs).map Prod.fst, (seed J H).name z = (seed J H).name x) :
    roots J H ((requests x y qs).map Prod.fst) = [x] := by
  induction qs generalizing y with
  | nil => simp [roots,requests]
  | cons h qs ih =>
    obtain ⟨u,v⟩ := h
    have first := conn v (.head _)
    have last := (terminals x u qs).1
    have sub := ih (y:=u) (fun z m => conn z (.tail _ (.tail _ m)))
    simp only [requests,List.map_cons]
    rw [roots,if_pos (List.any_eq_true.mpr ⟨v,.head _,decide_eq_true rfl⟩),
      roots,if_pos (List.any_eq_true.mpr ⟨x,last,decide_eq_true first⟩)]
    exact sub

theorem anchored_roots (J : Instance V) (x y : V) (pair : Paired ds ts) :
    Anchored J (mark x y x y ds) (arcs ts) (roots J (arcs ts) (ds.map Prod.fst)) := by
  intro v used
  obtain ⟨u,m,_,eq⟩ := anchored_flow J x y x y pair v used
  obtain ⟨w,h,t,g⟩ := represent J (arcs ts) m
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp t
  refine ⟨_,h,?_,eq.trans g⟩
  exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨e,me,decide_eq_true (.inl rfl)⟩))

theorem terminal_use (J : Instance V) (pair : Paired (requests x y qs) ts)
    (pin : mark x y x y (requests x y qs) z) :
    z ∈ roots J (arcs ts) ((requests x y qs).map Prod.fst) ∨ onPath (arcs ts) z := by
  rcases marked pair pin with src|arc
  · obtain ⟨w,h,_,eq⟩ := represent J (arcs ts) src
    by_cases yes : z = w
    · exact .inl (yes.symm ▸ h)
    exact .inr (Virtual.incident eq yes)
  exact .inr arc

theorem singleton_price (hist : History J A lam fs s) (fixed : A x) :
    prices fs (met (members [x])) = time fs := by
  have eq : met (members [x]) = atPoint x := by
    funext D
    have eq : hits (members [x]) D ↔ D x := by
      constructor
      · rintro ⟨z,m,h⟩
        exact (List.mem_singleton.mp m) ▸ h
      exact fun a => ⟨x,.head _,a⟩
    unfold met atPoint
    split <;> split <;> grind
  rw [eq,hist.vertex_price,hist.clock fixed]

end Whole

end Orienteering.Discount.Carve.Band.Boundary
