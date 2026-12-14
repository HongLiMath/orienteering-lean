import Orienteering.GapPattern
import Orienteering.GapExpand

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}

variable {gs : List (Slot V)} {save : Slot V → Rat}

variable {allowed : V × V → Bool} {β W : Rat} {L R : Slot V → Rat} {G : Prune.Graph V}


theorem linked (I : Instance V) (h : Trail x y es) (sub : es ⊆ ds) :
    Link I ds x y := by
  induction h with
  | nil => rfl
  | @cons v x y es _ ih =>
    have first := at_edge I (e := (x,v)) (sub (.head _))
    exact first.trans (ih (fun _ m => sub (.tail _ m)))

theorem expanded (I : Instance V) (allowed : V × V → Bool) (n : Nat)
    (h : Link I (H ++ es) x y) : Link I (H ++ expand I allowed n es) x y := by
  apply lift h
  intro e m
  rcases List.mem_append.mp m with virt | real
  · exact at_edge I (List.mem_append.mpr (.inl virt))
  have path : Trail e.1 e.2 (routeEdge I allowed n e) := (solve_spec ..).1
  exact linked I path (fun _ m =>
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,real,m⟩)))

structure Spans (G : Prune.Graph V) (xs : List V) (es : Pairs V) : Prop where
  whole : Connected G (members xs) full
  edges : ∀ u ∈ xs, ∀ v ∈ xs, G.edge u v → (u,v) ∈ es ∨ (v,u) ∈ es

theorem Spans.link (h : Spans G xs es) (I : Instance V) (left : x ∈ xs) (right : y ∈ xs) :
    Link I es x y := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨u,v,⟨a,b,m,no,e⟩,_⟩ := h.whole (fun z => Link I es x z)
    x y left trivial right trivial rfl fail
  apply no
  rcases h.edges u a v b e with uv | vu
  · exact Eq.trans m (at_edge I (e := (u,v)) uv)
  exact Eq.trans m (Eq.symm (at_edge I (e := (v,u)) vu))

def corrected (I : Instance V) (allowed : V × V → Bool) (n : Nat)
    (H es : Pairs V) (gs : List (Slot V)) :=
  H ++ es ++ repair I (expand I allowed n es) gs

def walk (I : Instance V) (allowed : V × V → Bool) (n : Nat)
    (x y : V) (H es : Pairs V) (gs : List (Slot V)) :=
  Euler.walk x y (corrected I allowed n H es gs)

theorem size_bound (I : Instance V) (allowed : V × V → Bool) (n : Nat)
    (H es : Pairs V) (gs : List (Slot V)) :
    (corrected I allowed n H es gs).length ≤ H.length + es.length*(n+2) + 2*gs.length := by
  have le := expand_size I allowed n es
  have count := repair_size I (expand I allowed n es) gs
  rw [corrected,List.length_append,List.length_append,Nat.mul_succ]
  omega


end Gap

end Orienteering.Discount
