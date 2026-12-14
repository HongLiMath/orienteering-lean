import Orienteering.ByRecords

/-! A strip may consist of one vertex. Use lists including their endpoints
when cutting a route. This way a connector joins two disjoint lists. -/
namespace Orienteering.Strip
open Grid
variable {V : Type} {x y u v : V} {xs ys vs : List V}

def starts (x : V) (vs : List V) := ∃ xs, vs = x::xs
def ends (y : V) (vs : List V) := ∃ xs, vs = xs++[y]
def Ends (x y : V) (vs : List V) := starts x vs ∧ ends y vs

def along (f : V → V → Rat) : List V → Rat
  | [] => 0
  | [_] => 0
  | x::y::ys => f x y + along f (y::ys)

theorem route_ends (x y : V) (xs : List V) : Ends x y (route x y xs) :=
  ⟨⟨_,rfl⟩,⟨x::xs,rfl⟩⟩

theorem end_cons (e : ends v (x::y::ys)) : ends v (y::ys) := by
  obtain ⟨l,hl⟩ := e
  cases l with
  | nil => simp at hl
  | cons z zs => exact ⟨zs,(List.cons.inj hl).2⟩

theorem end_single (e : ends v [x]) : v = x := by
  obtain ⟨l,hl⟩ := e
  cases l with
  | nil => exact (List.cons.inj hl).1.symm
  | cons z zs => simp at hl

theorem endpoints (e : Ends x y vs) : x ∈ vs ∧ y ∈ vs := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := e
  exact ⟨by rw [hs]; simp,by rw [ht]; simp⟩

theorem restrict_ends (e : Ends x y ((xs++[u])++v::ys)) :
    Ends x u (xs++[u]) ∧ Ends v y (v::ys) := by
  obtain ⟨⟨s,hs⟩,h⟩ := e
  refine ⟨⟨?_,⟨_,rfl⟩⟩,⟨_,rfl⟩,?_⟩
  · cases xs with
    | nil => exact ⟨[],by rw [← (List.cons.inj hs).1]; rfl⟩
    | cons w ws => exact ⟨ws++[u],by rw [← (List.cons.inj hs).1]; rfl⟩
  · clear hs
    induction xs with
    | nil => exact end_cons h
    | cons w ws ih =>
      cases ws with
      | nil => exact ih (end_cons h)
      | cons z zs => exact ih (end_cons h)

theorem along_join (f : V → V → Rat) (xs : List V) (u v : V) (ys : List V) :
    along f ((xs++[u])++v::ys) = along f (xs++[u]) + f u v + along f (v::ys) := by
  induction xs with
  | nil => simp [along,Rat.zero_add]
  | cons w ws ih =>
    cases ws with
    | nil => simp [along,Rat.add_assoc,Rat.zero_add]
    | cons z zs =>
      simp only [List.cons_append,along] at ih ⊢
      grind

variable (I : Instance V)
theorem route_length (x y : V) (o : List V) : along I.d (route x y o) = length I x y o := by
  induction o generalizing x with
  | nil => simp [route,length,along,Rat.add_zero]
  | cons z zs ih =>
    change I.d x z + along I.d (route z y zs) = I.d x z + length I z y zs
    rw [ih]

theorem route_fees (a : V) (R : Rat) (x y : V) (o : List V) :
    along (fee I a R) (route x y o) = connectors I a R x y o := by
  induction o generalizing x with
  | nil => simp [route,connectors,along,Rat.add_zero]
  | cons z zs ih =>
    change fee I a R x z + along (fee I a R) (route z y zs) = _
    rw [ih,connectors]

/-- Convert either a singleton or a genuine strip back to internal vertices. -/
theorem as_route (e : Ends x y vs) :
    (∃ o, (∀ z, z ∈ route x y o ↔ z ∈ vs) ∧
      length I x y o = along I.d vs ∧ o.length ≤ vs.length ∧ o.Nodup) ∨
    ∃ o, vs = route x y o := by
  obtain ⟨⟨s,rfl⟩,t⟩ := e
  cases s with
  | nil =>
    have eq := end_single t
    subst y
    exact Or.inl ⟨[],by simp [route],by simp [length,along,I.diag],by simp,by simp⟩
  | cons w ws =>
    obtain ⟨o,ho⟩ := end_cons t
    exact .inr ⟨o,congrArg (List.cons x) ho⟩

theorem represent (e : Ends x y vs) (nd : vs.Nodup) :
    ∃ o, (∀ z, z ∈ route x y o ↔ z ∈ vs) ∧ length I x y o = along I.d vs ∧ o.Nodup := by
  rcases as_route I e with ⟨o,h,l,_,n⟩ | ⟨o,rfl⟩
  · exact ⟨o,h,l,n⟩
  · rw [route,List.nodup_cons,List.nodup_append] at nd
    exact ⟨o,fun _ => Iff.rfl,(route_length I x y o).symm,nd.2.1⟩

theorem direct (e : Ends x y vs) : I.d x y ≤ along I.d vs := by
  rcases as_route I e with ⟨o,_,l,_⟩ | ⟨o,rfl⟩
  · rw [← l]; exact direct_le I _ _ _
  · rw [route_length]; exact direct_le I _ _ _

theorem via (e : Ends x y vs) (m : v ∈ vs) :
    I.d x v + I.d v y ≤ along I.d vs := by
  obtain ⟨⟨s,rfl⟩,last⟩ := e
  induction s generalizing x with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    rw [I.diag,Rat.zero_add]
    exact direct I ⟨⟨_,rfl⟩,last⟩
  | cons w ws ih =>
    rcases List.mem_cons.mp m with rfl | h
    · rw [I.diag,Rat.zero_add]
      exact direct I ⟨⟨_,rfl⟩,last⟩
    have := ih h (end_cons last)
    have := I.triangle x w v
    rw [along]; grind

theorem via_pair (e : Ends x y vs) (m : (u,v) ∈ pairs vs) :
    I.d x u + I.d u v + I.d v y ≤ along I.d vs := by
  obtain ⟨⟨s,rfl⟩,last⟩ := e
  induction s generalizing x with
  | nil => simp [pairs] at m
  | cons w ws ih =>
    rw [pairs,List.mem_append,List.mem_map] at m
    have tail := end_cons last
    rw [along]
    rcases m with ⟨z,zm,eq⟩ | r
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have := via I (x := w) ⟨⟨_,rfl⟩,tail⟩ zm
      have := I.triangle x w z
      rw [I.diag]; grind
    · have := ih r tail
      have := I.triangle x w u
      grind

end Orienteering.Strip
