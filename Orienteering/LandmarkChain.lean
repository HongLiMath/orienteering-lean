import Orienteering.LandmarkBlend

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]

variable {us vs : List (Trip V)} {pins : List V}

open Growth.Completion (onPath)


structure Row (Z : Zone V) (pins : List V) (u v : V) (qs : Pairs V) : Prop where
  path : Trail u v qs
  first : u ∈ pins
  left : Z.allowed u
  right : Z.allowed v
  starts : Starts Z pins qs
  cover : ∀ w ∈ pins, w = v ∨ ∃ a, (w,a) ∈ qs

theorem trace (good : ValidTrips Z ts) (chain : Trail u v (served ts)) :
    Trail u v (arcs ts) ∧ Z.Legal (arcs ts) ∧
      ∀ e ∈ served ts, e.1 = v ∨ onPath (arcs ts) e.1 := by
  induction ts generalizing u with
  | nil => exact ⟨chain,by simp [arcs,Zone.Legal],by simp [served]⟩
  | cons t ts ih =>
    change Trail u v ((t.src,t.dst)::served ts) at chain
    cases chain with
    | cons tail =>
      obtain ⟨route,legal,cover⟩ := ih (fun a m => good a (.tail _ m)) tail
      have cur := good t (.head _)
      refine ⟨cur.1.append route,legal_join cur.2 legal,?_⟩
      have lift (w : V) (h : w = v ∨ onPath (arcs ts) w) : w = v ∨ onPath (arcs (t::ts)) w := by
        rcases h with eq | ⟨d,m,r⟩
        · exact .inl eq
        exact .inr ⟨d,List.mem_append.mpr (.inr m),r⟩
      intro e m
      rcases List.mem_cons.mp m with rfl | m
      · change t.src = v ∨ onPath (t.arcs ++ arcs ts) t.src
        have hit : ∀ {x : V} {es}, Trail x v es → x = v ∨ onPath es x := by
          intro x es p
          cases p with
          | nil => exact .inl rfl
          | cons => exact .inr ⟨_,.head _,.inl rfl⟩
        exact hit (cur.1.append route)
      exact lift _ (cover _ m)

def tour (u v : V) (ts : List (Trip V)) : List (Trip V) :=
  [⟨u,u,arcs ts ++ [(v,u)]⟩]

theorem tour_arcs (u v : V) (ts : List (Trip V)) :
    arcs (tour u v ts) = arcs ts ++ [(v,u)] := by simp [tour,arcs]

theorem tour_spec (row : Row Z pins u v qs) (same : served ts = qs)
    (good : ValidTrips Z ts) :
    Rings Z pins (tour u v ts) ∧ ∀ w ∈ pins, onPath (arcs (tour u v ts)) w := by
  subst qs
  obtain ⟨route,legal,cover⟩ := trace good row.path
  constructor
  · intro t m
    obtain rfl := List.mem_singleton.mp m
    refine ⟨row.first,row.left,rfl,route.append (.cons (.nil _)),legal_join legal ?_⟩
    intro e m
    obtain rfl := List.mem_singleton.mp m
    exact Bool.and_eq_true_iff.mpr ⟨row.right,row.left⟩
  intro w m
  rw [tour_arcs]
  have last : onPath (arcs ts ++ [(v,u)]) v :=
    ⟨(v,u),List.mem_append.mpr (.inr (.head _)),.inl rfl⟩
  rcases row.cover _ m with rfl | ⟨a,ha⟩
  · exact last
  rcases cover _ ha with eq | ⟨e,k,mem⟩
  · exact (show w = v from eq).symm ▸ last
  exact ⟨e,List.mem_append.mpr (.inl k),mem⟩

end Orienteering.Discount.Landmark
