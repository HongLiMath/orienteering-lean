import Orienteering.ParallelStage

namespace Orienteering.Program.Parallel

open DP
variable {V : Type} {I : Instance V} {a b : V} {f : Nat → Nat}
    {s : Slot V} {e : Arc V} {l : Line V} {lam δ q x fee R : Rat}
    {slots : List (Slot V)} {z : Stage V} {ss : List (Stage V)}
    {N M : Network V} {i j n : Nat}

/-- The two arrays share their terminals. All other addresses are
distinguished by the residue modulo three. -/
def finish (N M : Network V) := 3*(N.sink+M.sink+1)

def index (d last sink i : Nat) :=
  if i = 0 then 0 else if i = last then sink else 3*i+d

def combine (N M : Network V) : Network V :=
  let t := finish N M
  ⟨t, N.arcs.map (arc (index 1 N.sink t)) ++ M.arcs.map (arc (index 2 M.sink t))⟩

theorem first_side (M : Network V) (pos : 0 < N.sink) :
    Embeds N (combine N M) (index 1 N.sink (finish N M)) := by
  refine ⟨rfl,by simp [index,show N.sink ≠ 0 by omega,combine],?_⟩
  exact fun e m => List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,m,rfl⟩))

theorem second_side (N : Network V) (pos : 0 < M.sink) :
    Embeds M (combine N M) (index 2 M.sink (finish N M)) := by
  refine ⟨rfl,by simp [index,show M.sink ≠ 0 by omega,combine],?_⟩
  exact fun e m => List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,m,rfl⟩))

theorem lengths (N M : Network V) :
    (combine N M).arcs.length = N.arcs.length + M.arcs.length := by
  simp [combine]

def decode {U : Type} (start stop : U) (left right : Nat → U) (sink i : Nat) :=
  if i = 0 then start else if i = sink then stop else
    if i%3 = 1 then left (i/3) else right (i/3)

theorem decode_left {U : Type} {start stop : U} {l r : Nat → U}
    (first : l 0 = start) (last : l N.sink = stop) (i : Nat) :
    decode start stop l r (finish N M) (index 1 N.sink (finish N M) i) = l i := by
  unfold decode index finish
  by_cases h : i = 0
  · subst i; simp [first]
  by_cases e : i = N.sink
  · subst i; rw [if_neg h,if_pos rfl,if_neg (by omega),if_pos rfl,last]
  rw [if_neg h,if_neg e,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

theorem decode_right {U : Type} {start stop : U} {l r : Nat → U}
    (first : r 0 = start) (last : r M.sink = stop) (i : Nat) :
    decode start stop l r (finish N M) (index 2 M.sink (finish N M) i) = r i := by
  unfold decode index finish
  by_cases h : i = 0
  · subst i; simp [first]
  by_cases e : i = M.sink
  · subst i; rw [if_neg h,if_pos rfl,if_neg (by omega),if_pos rfl,last]
  rw [if_neg h,if_neg e,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

end Orienteering.Program.Parallel
