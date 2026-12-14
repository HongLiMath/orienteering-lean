import Orienteering.FillBalance

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Prune Growth.Param Growth.Param.Wood
variable {f : Wood V} {D : Region V} {b : Block V} {all top : List (Block V)}

variable {c r : Block V} {io : Bool} {xs : List V} {A : V × V → Rat}


/-- Residual costs of internal tree edges vanish in every eligible block. -/
structure Support (f : Wood V) (all : List (Block V)) (A : V × V → Rat) : Prop where
  tree : Tree f
  conn : ∀ b ∈ all, Connected f.graph full (accepts b.mask)
  zero : ∀ b ∈ all, ∀ e : V × V, f.graph.edge e.1 e.2 → b.mask e.1 → b.mask e.2 → A e = 0

def reopen (I : Instance V) (f : Wood V) (es : List (V × V)) :
    List (Block V) → List (V × V)
  | [] => es
  | b :: top =>
    match visits b false es, visits b true es with
    | [x], [y] => reopen I f (es ++ joinPath I f x y) top
    | _, _ => es

structure Restored (I : Instance V) (A : V × V → Rat) (all top : List (Block V))
    (qs es ds : List (V × V)) : Prop where
  bal : Balance id ds [] qs ones
  cost : total A ds = total A es
  size : ds.length ≤ es.length + top.length * I.vertices.length
  same : ∀ m : Block V, ConstantOn top m.mask → load m ds = load m es
  free : ∀ c ∈ all, ∀ b ∈ top, Within c b → load c ds ≤ 2

omit [DecidableEq V] in
theorem Flat.constant_sub (flat : Flat (b :: top)) (nb : b ∉ top) (inc : Within c b) :
    ConstantOn top c.mask := by
  intro r m x y mx my
  have sep := (flat.beside nb m).flip
  have l : ¬c.mask x := fun k => sep x mx (inc x k)
  have u : ¬c.mask y := fun k => sep y my (inc y k)
  grind

theorem Restored.prepend (s : Support f all A) (mb : b ∈ all)
    (flat : Flat (b :: top)) (nb : b ∉ top) (out : Outside id es (b :: top))
    (inp : visits b false es = [x]) (outp : visits b true es = [y]) (mx : b.mask x) (my : b.mask y)
    {ps : List (V × V)} (path : Spine I f y x ps)
    (h : Restored I A all top qs (es ++ ps) ds) :
    Restored I A all (b :: top) qs es ds := by
  have here := path.stays s.tree (s.conn _ mb) mx my
  refine ⟨h.bal,?_,?_,?_,?_⟩
  · have z : total A ps = 0 := by
      rw [← Prune.sum_zero ps]
      apply congr_total
      intro e m
      obtain ⟨edge,l,u⟩ := here _ m
      exact s.zero _ mb _ edge l u
    rw [h.cost,total_append,z,Rat.add_zero]
  · have ub := h.size
    have len := path.length s.tree s.tree.spanning trivial trivial
    have le : number I.vertices Prune.full ≤ I.vertices.length := List.length_filter_le ..
    rw [List.length_append] at ub
    rw [List.length_cons,Nat.succ_mul]
    omega
  · intro c ok
    have z : load c ps = 0 := by
      rw [← Prune.sum_zero ps]
      apply congr_total
      intro e m
      obtain ⟨_,l,u⟩ := here _ m
      exact if_pos (ok b List.mem_cons_self _ _ l u)
    rw [h.same c (fun a m => ok a (List.mem_cons_of_mem _ m))]
    unfold load at *
    rw [total_append,z,Rat.add_zero]
  · intro c mc r mr inc
    rcases List.mem_cons.mp mr with rfl | mr
    · rw [h.same _ (flat.constant_sub nb inc),show load c (es ++ ps) = load c es + load c ps
        from total_append _ _ _,load_external out List.mem_cons_self inc inp outp]
      have := path.crossings s.tree (s.conn _ mc)
      grind
    exact h.free _ mc _ mr inc

end Orienteering.Discount
