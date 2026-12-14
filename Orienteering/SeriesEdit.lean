import Orienteering.SeriesQuota
import Orienteering.GroupBound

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

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}


/-- Insertions are proved with the surrounding paths left arbitrary.
This lets us change just one trip of one group in a window. -/
def Edit (I : Instance V) (A : V → Bool) (κ : Rat) (H H' : Pairs V) :=
  (∀ es ds : Pairs V, ∃ x y, Insert I A (es ++ H ++ ds) (es ++ H' ++ ds) x y) ∧
  total (metric I) H' ≤ total (metric I) H + κ

theorem Edit.global (d : Edit I A κ H H') : ∃ x y, Insert I A H H' x y := by
  simpa using d.1 [] []

theorem Edit.left (d : Edit I A κ H H') (qs : Pairs V) : Edit I A κ (qs ++ H) (qs ++ H') := by
  constructor
  · intro es ds; simpa only [List.append_assoc] using d.1 (es ++ qs) ds
  rw [total_append,total_append]
  have := d.2
  grind

theorem Edit.right (d : Edit I A κ H H') (qs : Pairs V) : Edit I A κ (H ++ qs) (H' ++ qs) := by
  constructor
  · intro es ds; simpa only [List.append_assoc] using d.1 es (qs ++ ds)
  rw [total_append,total_append]
  have := d.2
  grind

theorem Edit.split (I : Instance V) (A : V → Bool) (z : V) (dist : 2*I.d x y ≤ κ) :
    Edit I A κ [(x,z)] [(x,y),(y,z)] := by
  constructor
  · intro es ds
    refine ⟨x,y,?_⟩
    simpa using splice I A es ds x y z
  simpa using Rat.le_trans (splice_length I [] [] x y z) (Rat.add_le_add_left.mpr dist)

theorem Edit.same (I : Instance V) (pin : A a) (pos : 0 ≤ κ) (perm : H.Perm H') :
    Edit I A κ H H' := by
  constructor
  · intro es ds
    have p := (perm.append_left es).append_right ds
    refine ⟨a,a,.inl pin,?_,?_⟩
    · simp only [Wood.add,if_true]
      exact same_of_cover (fun e m => Virtual.covers I (p.mem_iff.mpr m))
        (fun e m => Virtual.covers I (p.mem_iff.mp m))
    intro v
    simp only [onPath,← p.mem_iff]
    grind
  rw [perm_total perm]
  grind

theorem Edit.detour (I : Instance V) (pin : A x) (dist : 2*I.d x h ≤ κ) :
    Edit I A κ [] [(x,h),(h,x)] := by
  constructor
  · intro es ds
    have ins := splice I A es ds x h x
    have eq : Same (seed I (es ++ (x,x)::ds)) (seed I (es ++ ds)) := by
      apply same_of_cover
      · intro e me
        rcases List.mem_append.mp me with m | m
        · exact Virtual.covers I (List.mem_append.mpr (.inl m))
        rcases List.mem_cons.mp m with rfl | m
        · rfl
        exact Virtual.covers I (List.mem_append.mpr (.inr m))
      intro e me
      apply Virtual.covers
      simp at me ⊢
      grind
    simp only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
    refine ⟨x,h,.inl pin,ins.eq.trans (eq.next I x h),?_⟩
    intro v
    simp [onPath,or_and_right,exists_or]
    grind
  simp only [total,metric]
  rw [I.symm h x]
  grind

def lifted (f : Pairs V → Pairs V) (ms : Moves V) : Moves V :=
  ms.map fun e => (f e.1,f e.2)

omit [DecidableEq V] in
theorem Through.lifted {P Q : Pairs V → Pairs V → Prop} (d : Through P ms H H')
    (f : Pairs V → Pairs V) (go : ∀ h k, P h k → Q (f h) (f k)) :
    Through Q (Series.lifted f ms) (f H) (f H') :=
  d.map f (fun h k m p => ⟨List.mem_map.mpr ⟨(h,k),m,rfl⟩,go h k p⟩)


end Series

end Restricted

end Orienteering.Growth.Completion
