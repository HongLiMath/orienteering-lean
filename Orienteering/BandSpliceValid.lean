import Orienteering.BandSpliceTrace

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

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

variable {F G : Pairs V}

theorem edits_valid (par : Euler.Parity x y (es ++ (u,z)::ds))
    (paths : Anchored J A (es ++ (u,z)::ds) anchors)
    (m : (F,G) ∈ edits ds z es u vs) :
    Euler.Parity x y F ∧ Anchored J A F anchors ∧ ∃ i j, Insert J A F G i j := by
  refine ⟨?_,?_,edit_ok J A m⟩
  · clear paths
    induction vs generalizing es u with
    | nil => contradiction
    | cons v vs ih =>
      rw [edits,List.mem_cons] at m
      rcases m with a|a
      · rw [(Prod.mk.inj a).1]; exact par
      exact ih (by simp only [List.append_assoc,List.cons_append,List.nil_append]; exact parity par v) a
  clear par
  induction vs generalizing es u with
  | nil => contradiction
  | cons v vs ih =>
    rw [edits,List.mem_cons] at m
    rcases m with a|a
    · rw [(Prod.mk.inj a).1]; exact paths
    exact ih (by simp only [List.append_assoc,List.cons_append,List.nil_append]
                 exact splice_anchored paths v) a

theorem loop_valid (par : Euler.Parity x y H) (paths : Anchored J A H anchors)
    (base : A u) (rep : ∃ a ∈ anchors, A a ∧ (seed J H).name u = (seed J H).name a)
    (m : (F,G) ∈ loop H u vs) :
    Euler.Parity x y F ∧ Anchored J A F anchors ∧ ∃ i j, Insert J A F G i j := by
  cases vs with
  | nil => contradiction
  | cons v vs =>
    rw [loop,List.mem_cons] at m
    rcases m with a|a
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨par,paths,u,v,extend_insert J (.inl base) v⟩
    exact edits_valid (Euler.double par [(u,v)]) (extend_anchored paths rep (.inl base) v) a

omit [DecidableEq V] in
theorem edit_sub (es ds : Pairs V) (u z : V) (xs ys : List V) :
    edits ds z es u xs ⊆ edits ds z es u (xs ++ ys) := by
  induction xs generalizing es u with
  | nil => simp [edits]
  | cons v vs ih =>
    rw [List.cons_append,edits,edits]
    exact List.cons_subset_cons _ (ih _ _)

omit [DecidableEq V] in
theorem loop_sub (H : Pairs V) (u : V) (xs ys : List V) :
    loop H u xs ⊆ loop H u (xs ++ ys) := by
  cases xs with
  | nil => simp [loop]
  | cons v vs =>
    rw [List.cons_append,loop,loop]
    exact List.cons_subset_cons _ (edit_sub _ _ _ _ _ _)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
