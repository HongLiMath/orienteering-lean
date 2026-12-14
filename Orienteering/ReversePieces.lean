import Orienteering.ReverseRequest

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


variable {l r a : V} {zs : List (V × V)} {ts : List (Trip V)} {p : Nat}

def backwards (es : List (V × V)) := es.reverse.map Prod.swap

omit [DecidableEq V]

theorem Trail.append {z : V} (u : Trail x y es) (v : Trail y z ds) : Trail x z (es ++ ds) := by
  induction u with
  | nil => exact v
  | cons _ ih => exact .cons (ih v)

theorem Trail.reverse (p : Trail x y es) : Trail y x (backwards es) := by
  induction p with
  | nil => exact .nil _
  | @cons v x y es p ih =>
    simp only [backwards,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,Prod.swap]
    exact ih.append (.cons (.nil x))

theorem backwards_sum (g : V × V → Rat) (sym : ∀ x y, g (x,y) = g (y,x))
    (es : List (V × V)) : total g (backwards es) = total g es := by
  unfold backwards
  induction es with
  | nil => rfl
  | cons a es ih =>
    obtain ⟨x,y⟩ := a
    rw [List.reverse_cons,List.map_append,total_append,ih,List.map_cons,List.map_nil,total,total,total]
    have eq : g (y,x) = g (x,y) := sym _ _
    simp only [Prod.swap]; grind

/-- Split the original comparison walk at the chosen deviations.
The decomposition is only used to prove the upper bound. -/
inductive Pieces (l : V) : V → List (V × V) → List (V × V) → Prop where
  | base {r es} : Trail l r es → Pieces l r [] es
  | step {u v r zs es mid tail} : Pieces l u zs es →
      Trail u v mid → Trail v r tail → Pieces l r ((u,v) :: zs) (es ++ mid ++ tail)

theorem Pieces.route (h : Pieces l r zs es) (le : es.length ≤ n) :
    ∃ ps, Routes n (requests l r zs) ps ∧
      ∀ g : V × V → Rat, (∀ x y, g (x,y) = g (y,x)) → total g ps = total g es := by
  induction h with
  | base p => exact ⟨_,.cons p le .nil,fun g _ => by simp⟩
  | @step u v r zs es mid tail pieces q t ih =>
    rw [List.length_append,List.length_append] at le
    obtain ⟨ps,routes,eq⟩ := ih (by omega)
    have len : (backwards mid).length ≤ n := by simp [backwards]; omega
    refine ⟨_,.cons t (by omega) (.cons q.reverse len routes),?_⟩
    intro g sym
    simp only [total_append,eq g sym,backwards_sum g sym]
    grind

theorem Pieces.comparison (I : Instance V) (bs : List (Block V))
    (h : Pieces l r zs es) (le : es.length ≤ n) :
    ∃ ps, Routes n (requests l r zs) ps ∧
      objective (metric I) bs 1 ps = objective (metric I) bs 1 es := by
  obtain ⟨ps,routes,eq⟩ := h.route le
  refine ⟨ps,routes,?_⟩
  have cut (b : Block V) : load b ps = load b es := by
    apply eq
    intro x y
    simp only [crosses]; grind
  simp only [objective,eq (metric I) I.symm,cut]

end Orienteering.Discount
