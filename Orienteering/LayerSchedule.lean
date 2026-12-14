import Orienteering.Layer

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

variable {es ds : Pairs V} {D B : Region V} {gs : List (Frame V)} {q : State V} {l h : Rat}


/-- At each stage scan the edges of the current tree internal to a
cell of the reference partition. Repeated edges do not merge cells. -/
def bucket (w : Wood V) (s : State V) :=
  w.links.filter fun e => decide (s.rep e.1 = s.rep e.2)

def through (w : Wood V) (fs : List (Frame V)) (s : State V) :=
  (fs.map Frame.before ++ [s]).flatMap w.bucket

theorem through_next (w : Wood V) (fs : List (Frame V)) (s : State V) (o : Offer V)
    (q : State V) : through w (fs ++ [⟨s,o⟩]) q = through w fs s ++ bucket w q := by
  simp [through]

theorem through_size (w : Wood V) (fs : List (Frame V)) (s : State V) :
    (through w fs s).length ≤ (fs.length+1)*w.links.length := by
  simpa only [List.length_append,List.length_map,List.length_singleton] using
    many_bound (fs.map Frame.before ++ [s]) w.bucket (n := w.links.length)
      (fun _ _ => List.length_filter_le ..)

theorem through_subset (w : Wood V) (fs : List (Frame V)) (s : State V) :
    through w fs s ⊆ w.links := by
  intro e a
  obtain ⟨_,_,b⟩ := List.mem_flatMap.mp a
  exact (List.mem_filter.mp b).1

theorem through_internal (hist : History I A l fs s) (e : (u,v) ∈ through w fs s) :
    s.rep u = s.rep v := by
  induction hist with
  | beginRun =>
    simp only [through,List.map_nil,List.nil_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,bucket,List.mem_filter,decide_eq_true_eq] at e
    exact e.2
  | @event fs s o h ok ih =>
    rw [through_next] at e
    rcases List.mem_append.mp e with a | b
    · exact coarser I s o (ih a)
    exact of_decide_eq_true (List.mem_filter.mp b).2

theorem through_cell (hist : History I A l fs s) (c : Connected w.graph full (s.cell x)) :
    s.cell x = (phase I (through w fs s)).part x := by
  let k := phase I (through w fs s)
  have take (i j : V) (e : (i,j) ∈ w.links) (eq : s.rep i = s.rep j) :
      k.name i = k.name j :=
    scan_covers I (empty V) (List.mem_flatMap.mpr
      ⟨s,List.mem_append.mpr (.inr (by simp)),List.mem_filter.mpr ⟨e,decide_eq_true eq⟩⟩)
  funext z
  apply propext
  constructor
  · intro a
    by_cases b : k.name z = k.name x
    · exact b
    obtain ⟨i,j,⟨_,_,hi,hj,e⟩,ci,cj⟩ := c (k.part x) x z trivial rfl trivial a rfl b
    have eq : s.rep i = s.rep j := Eq.trans ci (Eq.symm cj)
    have ij := e.elim (fun m => take i j m eq) (fun m => (take j i m eq.symm).symm)
    exact (hj (ij.symm.trans hi)).elim
  apply monochrome ((valid_empty V).scan I (through w fs s)) s.rep
  intro i j e
  rcases origins e with bad | m | m
  · simp [empty,graph] at bad
  · exact through_internal hist m
  exact (through_internal hist m).symm

theorem through_block (hist : History I A l fs s) (d : Block fs s D)
    (c : Connected w.graph full D) : Layer I (through w fs s) D := by
  induction hist with
  | beginRun pos =>
    rcases d with bad | ⟨z,rfl⟩
    · simp [Before] at bad
    exact ⟨_,List.prefix_rfl,z,through_cell (.beginRun pos) c⟩
  | event prev ok ih =>
    rcases d with b | ⟨z,rfl⟩
    · rw [through_next]
      exact layer_sub (List.prefix_append ..) (ih ((before_next ..).mp b))
    exact ⟨_,List.prefix_rfl,z,through_cell (.event prev ok) c⟩

end Wood

end Orienteering.Growth.Param
