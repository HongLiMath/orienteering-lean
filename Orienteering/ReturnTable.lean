import Orienteering.ReturnCommon

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Return
open Virtual Addition
variable {l r limit η τ : Rat} {K : Region V} {qs : List (V → Bool)}
  {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V}


def released (I : Instance V) (A : V → Bool) (b : Plan V) (l r : Rat) :=
  let f := run I A l
  let g := run I A r
  (blockList I f.periods f.last).flatMap fun c =>
    release I b g.periods g.last (inBlock I c) (jointRules I A l r)

def table (I : Instance V) (A : V → Bool) (b : Plan V) (l r η : Rat) (m : Nat) :=
  let f := run I A l
  let g := run I A r
  expansions I b f.periods f.last ++ Mix.table I A b l r η m ++
    released I A b l r ++ expansions I b g.periods g.last

def blockBound (n : Nat) := (3*n+1)*n
def expansionBound (n : Nat) := blockBound n * (blockBound n * n)
def tableBound (n h m : Nat) := expansionBound n + Mix.bound n h m + expansionBound n + expansionBound n

theorem bound_blocks (h : History I A lam fs s) :
    (blockList I fs s).length ≤ blockBound I.vertices.length := by
  rw [blockList_size,blockBound]
  have := h.rank
  exact Nat.mul_le_mul_right _ (by omega)

theorem branch_size (h : History I A lam fs s) (b : Plan V) :
    (expansions I b fs s).length ≤ expansionBound I.vertices.length ∧
      ∀ e ∈ expansions I b fs s, e.credit ≤ value I (e.emit ++ [b.y]) := by
  have sz (c p : V → Bool) : (release I b fs s (inBlock I c) [p]).length ≤ I.vertices.length :=
    by simpa using (release_size I b fs s (inBlock I c) [p]).1
  constructor
  · have k := bound_blocks h
    refine Nat.le_trans (flat_bound (fun c _ => flat_bound (fun p _ => sz c p))) ?_
    exact Nat.mul_le_mul k (Nat.mul_le_mul_right _ k)
  intro e m
  obtain ⟨c,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp m
  exact (release_size I b fs s (inBlock I c) [p]).2 e m

theorem table_size (I : Instance V) (A : V → Bool) (b : Plan V) (lo : 0 ≤ l) (order : l ≤ r)
    (η : Rat) (m : Nat) :
    (table I A b l r η m).length ≤ tableBound I.vertices.length b.H.length m ∧
      ∀ e ∈ table I A b l r η m, e.credit ≤ value I (e.emit ++ [b.y]) := by
  have a := (record I A lo).1
  have pos := Rat.le_trans lo order
  have g := (record I A pos).1
  have count : (jointRules I A l r).length ≤ blockBound I.vertices.length :=
    Nat.le_trans (commonRules_size ..)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (length_bound I A pos)))
  have bound : (released I A b l r).length ≤ expansionBound I.vertices.length := by
    refine Nat.le_trans (flat_bound (fun c _ => (release_size I b (run I A r).periods
      (run I A r).last (inBlock I c) (jointRules I A l r)).1)) ?_
    exact Nat.mul_le_mul (bound_blocks a) (Nat.mul_le_mul_right _ count)
  have first := branch_size a b
  have last := branch_size g b
  constructor
  · simp only [table,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add first.1 (Mix.table_size I A b lo order η m)) bound) last.1
  intro e me
  simp only [table,List.mem_append] at me
  rcases me with ((m' | m') | m') | m'
  · exact first.2 e m'
  · exact Mix.table_safe I A b l r η m e m'
  · obtain ⟨c,_,m'⟩ := List.mem_flatMap.mp m'
    exact (release_size I b _ _ _ _).2 e m'
  exact last.2 e m'


end Return

end Restricted

end Orienteering.Growth.Completion
