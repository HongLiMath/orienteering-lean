import Orienteering.ExtractTrail

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {src dst : List V} {v : V} {ps : List (V × V)}


def simple (x : V) (es : List (V × V)) := (x :: es.map Prod.snd).Nodup

def fromHere (v : V) (x : V) : List (V × V) → List (V × V)
  | [] => []
  | e :: es => if v = x then e :: es else fromHere v e.2 es

theorem fromHere_spec (h : Trail x y es) (s : simple x es) (m : v ∈ x :: es.map Prod.snd) :
    Trail v y (fromHere v x es) ∧ simple v (fromHere v x es) ∧
      (fromHere v x es).Sublist es := by
  induction h with
  | nil x =>
    have eq : v = x := by simpa using m
    subst v
    exact ⟨.nil _,s,.slnil⟩
  | @cons z x y es p ih =>
    rw [fromHere]
    split
    · next eq => subst v; exact ⟨.cons p,s,.refl _⟩
    next no =>
      obtain ⟨t,u,l⟩ := ih (List.nodup_cons.mp s).2 ((List.mem_cons.mp m).resolve_left no)
      exact ⟨t,u,l.cons _⟩

/-- Erase closed subwalks by keeping the suffix starting at the
last occurrence of the new initial vertex. -/
def simplify : List (V × V) → List (V × V)
  | [] => []
  | e :: es =>
    let ds := simplify es
    if e.1 ∈ e.2 :: ds.map Prod.snd then fromHere e.1 e.2 ds else e :: ds

theorem Trail.simplify (h : Trail x y es) :
    Trail x y (Discount.simplify es) ∧ simple x (Discount.simplify es) ∧
      (Discount.simplify es).Sublist es := by
  induction h with
  | nil x => exact ⟨.nil _,by simp [simple,Discount.simplify],.slnil⟩
  | @cons z x y es p ih =>
    obtain ⟨t,u,l⟩ := ih
    rw [Discount.simplify]
    split
    · next yes =>
      obtain ⟨p',s',sub⟩ := fromHere_spec t u yes
      exact ⟨p',s',(sub.trans l).cons _⟩
    next no =>
      exact ⟨.cons t,List.nodup_cons.mpr ⟨no,u⟩,l.cons₂ _⟩

def shorten (t : Trip V) := { t with arcs := simplify t.arcs }

def pairPaths (es qs : List (V × V)) :=
  (decompose es (qs.map Prod.snd) (qs.map Prod.fst)).map shorten

structure Paired (qs : List (V × V)) (ts : List (Trip V)) : Prop where
  froms : ts.map Trip.src = qs.map Prod.fst
  tos : (ts.map Trip.dst).Perm (qs.map Prod.snd)
  paths : ∀ t ∈ ts, Trail t.src t.dst t.arcs ∧ simple t.src t.arcs

theorem pair_spec (h : ∀ v, total (divergence v) es = total (divergence v) qs) :
    Paired qs (pairPaths es qs) ∧
    ∃ used left, (arcs (pairPaths es qs)).Sublist used ∧ (used ++ left).Perm es := by
  have r := assignment (request_units h) (by simp)
  obtain ⟨left,s⟩ := r.used
  unfold pairPaths
  refine ⟨⟨?_,?_,?_⟩,_,left,?_,s⟩
  · rw [List.map_map]; exact r.froms
  · rw [List.map_map]; exact r.tos
  · intro t m
    obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,ok,_⟩ := (r.paths u k).simplify
    exact ⟨p,ok⟩
  have aux (ts : List (Trip V)) (paths : ∀ t ∈ ts, Trail t.src t.dst t.arcs) :
      (arcs (ts.map shorten)).Sublist (arcs ts) := by
    induction ts with
    | nil => exact .slnil
    | cons t ts ih =>
      obtain ⟨p,k⟩ := List.forall_mem_cons.mp paths
      exact p.simplify.2.2.append (ih k)
  exact aux _ r.paths

end Orienteering.Discount
