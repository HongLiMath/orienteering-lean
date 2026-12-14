import Orienteering.BandWholeBarrier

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

omit [DecidableEq V] in
theorem terminals (x y : V) (qs : List (V × V)) :
    x ∈ (requests x y qs).map Prod.fst ∧ y ∈ (requests x y qs).map Prod.snd := by
  induction qs generalizing y with
  | nil => simp [requests]
  | cons h qs ih =>
    obtain ⟨u,v⟩ := h
    exact ⟨.tail _ (.tail _ (ih u).1),.head _⟩

omit [DecidableEq V] in
theorem finish_used (path : Trail x y es) : y = x ∨ onPath es y := by
  induction path with
  | nil => exact .inl rfl
  | cons _ ih =>
    right
    rcases ih with eq|⟨e,m,v⟩
    · exact ⟨_,.head _,.inr eq⟩
    exact ⟨e,.tail _ m,v⟩

omit [DecidableEq V] in
theorem sink_used (pair : Paired ds ts) (dest : z ∈ ds.map Prod.snd) :
    z ∈ ds.map Prod.fst ∨ onPath (arcs ts) z := by
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp (pair.tos.symm.subset dest)
  rcases finish_used (pair.paths _ m).1 with eq|⟨e,h,w⟩
  · rw [eq,← pair.froms]
    exact .inl (List.mem_map.mpr ⟨t,m,rfl⟩)
  exact .inr ⟨e,List.mem_flatMap.mpr ⟨t,m,h⟩,w⟩

theorem marked (pair : Paired (requests x y qs) ts)
    (pin : mark x y x y (requests x y qs) z) :
    z ∈ (requests x y qs).map Prod.fst ∨ onPath (arcs ts) z := by
  obtain ⟨f,g⟩ := terminals x y qs
  have last := sink_used pair g
  simp only [mark,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.mem_cons,List.not_mem_nil,or_false] at pin
  rcases pin with pin|⟨e,m,eq⟩
  · grind
  rcases eq with eq|eq
  · exact .inl (List.mem_map.mpr ⟨e,m,eq.symm⟩)
  exact sink_used pair (List.mem_map.mpr ⟨e,m,eq.symm⟩)

theorem collapsed (hist : History (focused I x M) A lam fs s)
    (mem : b ∈ increments fs) (pos : 0 < b.weight) (off : ¬b.mask x)
    (yes : b.mask z) : M z := by
  by_cases inside : M z
  · exact inside
  have le := one_le (increments fs) (f:=fun d => d.weight * Discount.crosses d (z,x))
    (fun d _ => Rat.mul_nonneg d.pos (by unfold Discount.crosses; split <;> decide)) mem
  rw [incremental_price hist] at le
  have zero : (focused I x M).d z x = 0 := by
    change I.d (retract x M z) (retract x M x) = 0
    rw [retract_first,retract,if_neg inside,I.diag]
  have ub := hist.feasible z x
  have cross : Discount.crosses b (z,x) = 1 := by
    simp only [Discount.crosses,yes]
    split <;> grind
  dsimp only at le
  rw [cross] at le
  grind

theorem admitted (hist : History (focused I x M) (mark x y x y ds) lam fs s)
    (mem : b ∈ increments fs) (pos : 0 < b.weight)
    (off : ∀ z, b.mask z → ¬mark x y x y ds z) :
    Batch.acceptsPrice (focused I x M) ⟨zoneOf M (mark x y x y ds),ds⟩ b := by
  have nx : ¬b.mask x := fun m => off x m (mark_start ..)
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · apply Zone.accepts_iff.mpr
    intro v mv
    refine ⟨collapsed hist mem pos nx mv,?_,fun _ _ => rfl⟩
    simp [zoneOf,off v mv]
  apply free_iff.mpr
  intro e m
  constructor
  · exact fun me => off _ me (Bool.or_eq_true_iff.mpr (.inr
      (List.any_eq_true.mpr ⟨e,m,decide_eq_true (.inl rfl)⟩)))
  exact fun me => off _ me (Bool.or_eq_true_iff.mpr (.inr
    (List.any_eq_true.mpr ⟨e,m,decide_eq_true (.inr rfl)⟩)))

end Whole

end Orienteering.Discount.Carve.Band.Boundary
