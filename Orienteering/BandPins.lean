import Orienteering.BandMiddle

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion

variable [DecidableEq V]

def mark (x y u v : V) (ds : List (V × V)) (z : V) :=
  decide (z ∈ [x,y,u,v]) || ds.any (fun e => decide (z = e.1 ∨ z = e.2))

theorem mark_start (x y u v : V) (ds : List (V × V)) : mark x y u v ds x := by simp [mark]

theorem anchored_flow (J : Instance V) (x y u v : V) (paired : Paired ds ts) :
    Anchored J (mark x y u v ds) (arcs ts) (ds.map Prod.fst) := by
  rw [← paired.froms]
  apply anchored
  intro w m
  have l : w.src ∈ ds.map Prod.fst := paired.froms ▸ List.mem_map.mpr ⟨w,m,rfl⟩
  have r := paired.tos.subset (List.mem_map.mpr ⟨w,m,rfl⟩)
  obtain ⟨e,me,h⟩ := List.mem_map.mp l
  obtain ⟨f,mf,g⟩ := List.mem_map.mp r
  refine ⟨?_,?_,(paired.paths _ m).1⟩
  · apply Bool.or_eq_true _ _ |>.mpr
    exact .inr (List.any_eq_true.mpr ⟨e,me,decide_eq_true (.inl h.symm)⟩)
  apply Bool.or_eq_true _ _ |>.mpr
  exact .inr (List.any_eq_true.mpr ⟨f,mf,decide_eq_true (.inr g.symm)⟩)

omit [DecidableEq V] in
theorem request_members (l : u ∈ vs) (r : v ∈ vs)
    (deviations : ∀ e ∈ qs, e.1 ∈ vs ∧ e.2 ∈ vs) :
    ∀ e ∈ requests u v qs, e.1 ∈ vs ∧ e.2 ∈ vs := by
  induction qs generalizing v with
  | nil => exact List.forall_mem_cons.mpr ⟨⟨l,r⟩,by simp⟩
  | cons p qs ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨⟨ma,mb⟩,rest⟩ := List.forall_mem_cons.mp deviations
    rw [requests]
    exact List.forall_mem_cons.mpr ⟨⟨mb,r⟩,
      List.forall_mem_cons.mpr ⟨⟨mb,ma⟩,ih ma rest⟩⟩

theorem Interior.includes (d : Interior I a x y u v R t xs ys)
    (sel : Selection I a R (route u v ys) qs) :
    ∀ z, mark x y u v (requests u v qs) z → z ∈ route x y xs := by
  obtain ⟨l,r⟩ := Strip.endpoints (Strip.route_ends u v ys)
  obtain ⟨start,stop⟩ := Strip.endpoints (Strip.route_ends x y xs)
  intro z m
  simp only [mark,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at m
  rcases m with m|⟨e,me,c⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact start
    · exact stop
    · exact d.sub.sublist.subset l
    exact d.sub.sublist.subset r
  have both := request_members l r (fun p h => ends_mem (sel.mem p h)) e me
  exact d.sub.sublist.subset (c.elim (fun eq => eq.symm ▸ both.1) (fun eq => eq.symm ▸ both.2))

end Orienteering.Discount.Carve.Band.Boundary
