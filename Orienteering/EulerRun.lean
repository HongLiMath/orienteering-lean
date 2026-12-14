import Orienteering.EulerParity

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Euler
variable {a b u v : V} {e : V × V} {xs ys : List V}


structure Result (V : Type) where
  visits : List V
  rest : List (V × V)
  calls : Nat

def other (x : V) (e : V × V) := if x = e.1 then e.2 else e.1

def join (x z : V) (p c : Result V) : Result V :=
  ⟨c.visits ++ x :: z :: p.visits,c.rest,1+p.calls+c.calls⟩

/-- First follow the chosen edge to finish the open trail. Any
remaining edges at x are traversed on a closed tour inserted before
that trail. The second recursive call only sees unused occurrences. -/
def follow (x : V) (es : List (V × V)) : Nat → Result V
  | 0 => ⟨[],es,1⟩
  | n+1 =>
    match es.find? (incident x) with
    | none => ⟨[],es,1⟩
    | some e =>
      let z := other x e
      let p := follow z (es.erase e) n
      join x z p (follow x p.rest n)

structure Done (I : Instance V) (x y : V) (es : List (V × V)) (p : Result V) : Prop where
  even : ∀ u, Parity u u p.rest
  sub : p.rest ⊆ es
  split : ∀ e ∈ es, e ∈ p.rest ∨ (e.1 ∈ x :: p.visits ∧ e.2 ∈ x :: p.visits)
  closed : ∀ u ∈ x :: p.visits, ∀ e ∈ p.rest, ¬ incident u e
  length_eq : length I x y p.visits + total (metric I) p.rest = total (metric I) es
  size : p.visits.length + 2*p.rest.length = 2*es.length
  work : p.calls + 2*p.rest.length = 2*es.length+1

theorem done_stop (I : Instance V) (h : Parity x y es) (none : ∀ e ∈ es, ¬ incident x e) :
    Done I x y es ⟨[],es,1⟩ := by
  have eq := exhausted h none
  subst y
  refine ⟨neutral h,fun _ m => m,fun _ m => .inl m,?_,?_,?_,?_⟩
  · intro u m
    obtain rfl := List.eq_of_mem_singleton m
    exact none
  · simp [length,I.diag,Rat.zero_add]
  · simp
  · dsimp; omega

theorem endpoints (hit : incident x e) :
    e = (x,other x e) ∨ e = (other x e,x) := by
  obtain ⟨u,v⟩ := e
  simp only [incident,decide_eq_true_eq] at hit
  simp only [other,Prod.mk.injEq]
  grind

variable {p c : Result V}

theorem joined (m : e ∈ es) (side : e = (x,z) ∨ e = (z,x))
    (path : Done I z y (es.erase e) p) (cycle : Done I x x p.rest c) :
    Done I x y es (join x z p c) := by
  have old : ∀ v, v ∈ x :: (join x z p c).visits ↔
      v ∈ x :: c.visits ∨ v ∈ z :: p.visits := by
    intro v
    simp only [join,List.mem_cons,List.mem_append]
    grind
  have er := List.perm_cons_erase m
  have size := er.length_eq
  rw [List.length_cons] at size
  refine ⟨cycle.even,?_,?_,?_,?_,?_,?_⟩
  · intro b k
    exact List.erase_subset (path.sub (cycle.sub k))
  · intro b k
    rcases List.mem_cons.mp (er.subset k) with rfl | rest
    · right
      simp only [old,List.mem_cons]
      grind
    rcases path.split b rest with unused | hit
    · rcases cycle.split b unused with used | hit
      · exact .inl used
      exact .inr ⟨(old _).mpr (.inl hit.1),(old _).mpr (.inl hit.2)⟩
    exact .inr ⟨(old _).mpr (.inr hit.1),(old _).mpr (.inr hit.2)⟩
  · intro u k b r
    rcases (old _).mp k with hit | hit
    · exact cycle.closed u hit b r
    exact path.closed u hit b (cycle.sub r)
  · have eq : metric I e = I.d x z := by
      rcases side with rfl | rfl
      · rfl
      exact I.symm _ _
    simp only [join,join_length,length]
    rw [perm_total er _,total,eq]
    have := path.length_eq
    have := cycle.length_eq
    grind
  · simp only [join,List.length_append,List.length_cons]
    have := path.size
    have := cycle.size
    omega
  · simp only [join]
    have := path.work
    have := cycle.work
    omega



theorem follow_spec (I : Instance V) (h : Parity x y es) (fuel : es.length ≤ n) :
    Done I x y es (follow x es n) := by
  induction n generalizing es x y with
  | zero =>
    have eq : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [follow]
    exact done_stop I h (by simp [eq])
  | succ n ih =>
    rw [follow]
    cases k : es.find? (incident x) with
    | none => exact done_stop I h (List.find?_eq_none.mp k)
    | some e =>
      have m := List.mem_of_find?_eq_some k
      have a := endpoints (x := x) (e := e) (List.find?_some k)
      have size := (List.perm_cons_erase m).length_eq
      rw [List.length_cons] at size
      have p := ih (consume h m a) (by omega)
      have := p.size
      exact joined m a p (ih (p.even x) (by omega))

end Euler

end Orienteering.Discount
