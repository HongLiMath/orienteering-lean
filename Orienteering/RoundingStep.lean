import Orienteering.ShrinkBill

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all : List (Block V)} {I : Instance V} {qs : List (V × V)}

/-- Materialize the updated values before the next circulation search.
Only keys in es are queried in later steps, since contraction deletes arcs. -/
def cache (es : List E) (w : E → Rat) :=
  let table := es.map fun e => (e,w e)
  fun e => match table.find? (fun p => decide (p.1 = e)) with
    | some p => p.2
    | none => w e

omit [DecidableEq V] in
theorem cache_eq (es : List E) (w : E → Rat) : cache es w = w := by
  funext e
  unfold cache
  split
  · next p h =>
    have eq : p.1 = e := of_decide_eq_true (List.find?_some (p := fun p : E × Rat => decide (p.1 = e)) h)
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    exact congrArg w eq
  rfl

structure State (V E : Type) where
  es : List E
  bs : List (Block V)
  top : List (Block V)
  w : E → Rat

namespace State
variable {z : State V E}

def threshold (ends : E → V × V) (z : State V E) :=
  z.bs.find? (fun b => decide (mass ends z.es z.w b = 2))

def shrink (I : Instance V) (ends : E → V × V) (z : State V E) (r : Block V) : State V E :=
  ⟨z.es.filter (external ends r),z.bs.filter (keep I r),outer I z.top r,z.w⟩

def move (ends : E → V × V) (f : E → Rat) (z : State V E) (d : E → Rat) : State V E :=
  {z with w := cache z.es (pivot ends f z.es z.bs z.w d)}

def next (I : Instance V) (ends : E → V × V) (f : E → Rat) (z : State V E) :=
  match threshold ends z with
  | some r => some (shrink I ends z r)
  | none => (direction (wiring I z.top ends) z.es z.w).map (move ends f z)

def rank (ends : E → V × V) (z : State V E) :=
  2 * (z.bs.length + freeCount z.es z.w) + if (threshold ends z).isSome then 0 else 1

def cost (ends : E → V × V) (f : E → Rat) (z : State V E) := bill ends f z.es z.bs z.w

structure Valid (ends : E → V × V) (ds : List E) (all : List (Block V)) (qs : List (V × V))
    (z : State V E) : Prop where
  nd : z.es.Nodup
  keys : z.es ⊆ ds
  box : boxed z.es z.w
  bal : Balance ends z.es z.top qs z.w
  out : Outside ends z.es z.top
  nest : Nesting all z.bs z.top

section
omit [DecidableEq E] [DecidableEq V]

theorem rank_bound (ends : E → V × V) (z : State V E) :
    rank ends z ≤ 2 * (z.bs.length + z.es.length) + 1 := by
  have ub : freeCount z.es z.w ≤ z.es.length := List.length_filter_le ..
  unfold rank; split <;> omega

theorem rank_shrink {r : Block V} (m : r ∈ z.bs) (I : Instance V) (ends : E → V × V) :
    rank ends (shrink I ends z r) < rank ends z := by
  have len := keep_length m I
  have ub := free_shrink z.es z.w (external ends r)
  simp only [rank,shrink]
  split <;> split <;> omega

theorem rank_step (miss : threshold ends z = none)
    (ub : freeCount z.es d ≤ freeCount z.es z.w)
    (prog : freeCount z.es d < freeCount z.es z.w ∨ ∃ b ∈ z.bs, mass ends z.es d b = 2) :
    rank ends {z with w := d} < rank ends z := by
  simp only [rank,miss,Option.isSome_none,Bool.false_eq_true,if_false]
  split
  · omega
  next h =>
    rcases prog with lt | ⟨b,m,eq⟩
    · omega
    have no := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr h))
    exact False.elim (List.find?_eq_none.mp no b m (decide_eq_true eq))

end
end State

end Orienteering.Discount
