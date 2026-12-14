import Orienteering.BandSearchResolve

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {T : Type} (s : Settings V) (I : Instance V) (w : Guess V)
  (restore : V → Option T) (i j : Nat) (tip : T)

def request : Query T :=
  queryOf I w.fixed (plan s I w) (scheme s I w) (board s I w) s.n
    (Carve.Precision.rounds I.vertices.length s.m) restore i j tip

def queries :=
  (active s I).map fun u => request s I u restore i j tip

theorem request_mem (bound : Bounded s.M s.U w) (fixed : w.fixed s.x) :
    request s I w restore i j tip ∈ queries s I restore i j tip :=
  List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨(guess_mem I).mpr bound,fixed⟩,rfl⟩

theorem request_count :
    (queries s I restore i j tip).length ≤ guessesBound s.M s.U I.vertices.length := by
  rw [queries,List.length_map]
  exact active_count s I

/-- All the queries can join other intervals on a single grid. -/
def extend (book : Book T) : Book T :=
  {book with queries := book.queries ++ queries s I restore i j tip}

theorem task_append (book : Book T) :
    (extend s I restore i j tip book).tasks = book.tasks ++ taskList s I := by
  simp only [Book.tasks,extend,queries,List.map_append,List.map_map]
  rfl

theorem old_queries (book : Book T) :
    book.queries ⊆ (extend s I restore i j tip book).queries :=
  fun _ h => List.mem_append.mpr (.inl h)

theorem next_query (book : Book T)
    (bound : Bounded s.M s.U w) (fixed : w.fixed s.x) :
    request s I w restore i j tip ∈ (extend s I restore i j tip book).queries :=
  List.mem_append.mpr (.inr (request_mem s I w restore i j tip bound fixed))

def flags (jobs : List Job) (limit η : Rat) (m : Nat) :=
  (active s I).flatMap fun u => Cuts.catalog I u.fixed jobs limit η m

theorem flag_hit (jobs : List Job) (limit η : Rat) (m : Nat)
    (bound : Bounded s.M s.U w) (fixed : w.fixed s.x)
    (h : Cuts.Around I s.x s.y ρ zs qs (Cuts.catalog I w.fixed jobs limit η m)) :
    Cuts.Around I s.x s.y ρ zs qs (flags s I jobs limit η m) := by
  obtain ⟨f,m,ok⟩ := h
  have mem : w ∈ active s I := List.mem_filter.mpr ⟨(guess_mem I).mpr bound,fixed⟩
  exact ⟨f,List.mem_flatMap.mpr ⟨_,mem,m⟩,ok⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
