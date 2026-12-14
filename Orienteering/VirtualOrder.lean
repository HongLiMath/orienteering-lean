import Orienteering.MarkedRules

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Virtual
variable {b : Wood V} {H' ds qs : Pairs V} {e : V × V} {u : V}


/-- Real edges taken in the order in which they are scanned. -/
def accepted (I : Instance V) (f : Wood V) : Pairs V → Pairs V
  | [] => []
  | (x,y) :: es =>
    if f.name x = f.name y then accepted I f es
    else (x,y) :: accepted I (Wood.add I f x y) es

def Coarser (f b : Wood V) := ∀ ⦃i j⦄, f.name i = f.name j → b.name i = b.name j

def Same (f b : Wood V) := Coarser f b ∧ Coarser b f

omit [DecidableEq V] in
theorem Same.iff (s : Same f b) (x y : V) :
    f.name x = f.name y ↔ b.name x = b.name y := ⟨fun e => s.1 e,fun e => s.2 e⟩

theorem scan_eq (I : Instance V) (f : Wood V) (es : Pairs V) :
    (Wood.scan I f es).links = (accepted I f es).reverse ++ f.links := by
  induction es generalizing f with
  | nil => simp [Wood.scan,accepted]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [Wood.scan,ih,accepted]
    by_cases yes : f.name a = f.name b
    · simp only [if_pos yes,Wood.add]
    rw [if_neg yes,List.reverse_cons,List.append_assoc]
    simp only [Wood.add,if_neg yes,List.singleton_append]

theorem Coarser.next (p : Coarser f b) (I : Instance V) (x y : V) :
    Coarser (Wood.add I f x y) (Wood.add I b x y) := by
  intro i j e
  rw [Wood.same] at e ⊢
  rcases e with h | ⟨h,k⟩ | ⟨h,k⟩
  · exact .inl (p h)
  · exact .inr (.inl ⟨p h,p k⟩)
  exact .inr (.inr ⟨p h,p k⟩)

theorem Same.next (p : Same f b) (I : Instance V) (x y : V) :
    Same (Wood.add I f x y) (Wood.add I b x y) := ⟨p.1.next I x y,p.2.next I x y⟩

theorem Same.scan (p : Same f b) (I : Instance V) (es : Pairs V) :
    accepted I f es = accepted I b es := by
  induction es generalizing f b with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rw [accepted,accepted,ih p,ih (p.next I u v)]
    by_cases eq : f.name u = f.name v
    · rw [if_pos eq,if_pos (p.1 eq)]
    rw [if_neg eq,if_neg (fun a => eq (p.2 a))]

theorem same_of_cover (left : ∀ e ∈ H, (seed I H').name e.1 = (seed I H').name e.2)
    (right : ∀ e ∈ H', (seed I H).name e.1 = (seed I H).name e.2) :
    Same (seed I H) (seed I H') := by
  have coarser (es ds : Pairs V)
      (link : ∀ e ∈ es, (seed I ds).name e.1 = (seed I ds).name e.2) :
      Coarser (seed I es) (seed I ds) := by
    intro i j a
    refine Wood.monochrome (seed_valid I es) _ ?_ a
    intro u v e
    rcases initial_edge e with m | m
    · exact link _ m
    exact (link _ m).symm
  exact ⟨coarser _ _ left,coarser _ _ right⟩

theorem old_skip (I : Instance V) (f : Wood V) (x y : V) :
    Coarser f (Wood.add I f x y) := fun _ _ e => (Wood.same I f x y _ _).mpr (.inl e)

theorem paid (m : e ∈ accepted I f es) : f.name e.1 ≠ f.name e.2 := by
  induction es generalizing f with
  | nil => contradiction
  | cons a es ih =>
    obtain ⟨u,v⟩ := a
    rw [accepted] at m
    split at m
    · exact ih m
    next ne =>
      rcases List.mem_cons.mp m with rfl | tail
      · exact ne
      exact fun eq => ih tail (old_skip I f u v eq)

theorem real_eq (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (xs : List V) :
    real I H fs xs =
      (accepted I (seed I H) (links fs)).reverse.filter
        (fun e => decide (e.1 ∈ xs ∧ e.2 ∈ xs)) := by
  rw [real,finish,scan_eq,List.filter_append]
  have zero : ((seed I H).links.filter (fun e => decide
      (e.1 ∈ xs ∧ e.2 ∈ xs ∧ (seed I H).name e.1 ≠ (seed I H).name e.2))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e m
    have eq : (seed I H).name e.1 = (seed I H).name e.2 :=
      (seed_valid I H).internal (.inl m)
    simp [eq]
  rw [zero,List.append_nil]
  apply List.filter_congr
  intro e m
  have ne := paid (List.mem_reverse.mp m)
  simp [ne]


end Virtual

end Orienteering.Growth.Completion
