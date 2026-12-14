import Orienteering.MixWalk

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

variable {τ W β : Rat} {zs ys rs : List V} {us : V → List (Atom V)}
  {L R : Discount.Gap.Slot V → Rat} {slot : DP.Slot V} {o : Plan V} {n : Nat}
  {g : Wood V} {anchors : List V} {Y : Region V}


/-- The list is shared by all comparison walks, rewards, and choices
of the auxiliary set Y. -/
def table (I : Instance V) (A : V → Bool) (o : Plan V) (l r η : Rat) (m : Nat) :=
  let h := run I A l
  (blockList I h.periods h.last).flatMap fun p => walk I A o l r η (inBlock I p) m

def bound (N h m : Nat) := (3*N+1)*N*countBound N h m

theorem table_size (I : Instance V) (A : V → Bool) (o : Plan V) (lo : 0 ≤ l)
    (order : l ≤ r) (η : Rat) (m : Nat) :
    (table I A o l r η m).length ≤ bound I.vertices.length o.H.length m := by
  unfold table bound
  refine Nat.le_trans (flat_bound (fun p _ => walk_size I A o lo order η (inBlock I p) m)) ?_
  rw [blockList_size]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (length_bound I A lo) 1))

theorem series_safe (I : Instance V) (A : V → Bool) (o : Plan V) (l r : Rat) (rs : List V)
    (b f : Wood V) (es : Pairs V) :
    ∀ e ∈ series I A o l r rs b f es, e.credit ≤ value I (e.emit ++ [o.y]) := by
  induction es generalizing f with
  | nil => simp [series]
  | cons edge es ih =>
    obtain ⟨i,j⟩ := edge
    intro e m
    rw [series] at m
    rcases List.mem_append.mp m with m | m
    · unfold oneStep at m
      split at m
      · obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take m)
        exact o.valid I _ _
      contradiction
    exact ih _ e m

theorem table_safe (I : Instance V) (A : V → Bool) (o : Plan V) (l r η : Rat) (m : Nat) :
    ∀ e ∈ table I A o l r η m, e.credit ≤ value I (e.emit ++ [o.y]) := by
  intro e mem
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp mem
  clear mem
  induction m with
  | zero => contradiction
  | succ k ih =>
    rw [walk] at h
    rcases List.mem_append.mp h with a | a
    · exact series_safe I A o l r _ _ _ _ e a
    exact ih a



end Mix

end Orienteering.Growth.Completion
