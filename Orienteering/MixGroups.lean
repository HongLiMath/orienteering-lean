import Orienteering.RestrictedQuota
import Orienteering.VirtualSplice
import Orienteering.TimedSwitch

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


/-- Take the equivalence relation generated jointly by current growth
blocks and virtual edges. The characterization by colorings will let
us identify groups even when the two trees use different names. -/
def Respects (H : Pairs V) (q : State V) (c : V → V) :=
  (∀ ⦃i j⦄, q.rep i = q.rep j → c i = c j) ∧ ∀ e ∈ H, c e.1 = c e.2

def Groups (H : Pairs V) (q : State V) (w : Wood V) :=
  Respects H q w.name ∧ ∀ c, Respects H q c → ∀ ⦃i j⦄, w.name i = w.name j → c i = c j

structure Aligned (I : Instance V) (H : Pairs V) (q : State V) (f : Wood V) : Prop where
  here : ∃ w, Groups H q w ∧
    (∀ x, Connected f.graph full (w.part x)) ∧
    (∀ ⦃u v⦄, f.graph.edge u v → (seed I H).name u ≠ (seed I H).name v →
      q.rep u ≠ q.rep v → w.name u ≠ w.name v)

omit [DecidableEq V] in
theorem Groups.same (h : Groups H q f) (g : Groups H q b) :
    Virtual.Same f b := ⟨h.2 _ g.1,g.2 _ h.1⟩

theorem Aligned.at_groups (h : Aligned I H q f) (g : Groups H q w) :
    (∀ x, Connected f.graph full (w.part x)) ∧
    (∀ ⦃u v⦄, f.graph.edge u v → (seed I H).name u ≠ (seed I H).name v →
      q.rep u ≠ q.rep v → w.name u ≠ w.name v) := by
  obtain ⟨b,a,c,d⟩ := h.here
  have eq := g.same a
  constructor
  · intro x
    have same : w.part x = b.part x := funext fun u => propext (eq.iff u x)
    rw [same]
    exact c x
  exact fun _ _ e diff cross m => d e diff cross (eq.1 m)

theorem along (h : Aligned I H q f) (g : Aligned I H q b) (p : Wood.Between f b w) :
    Aligned I H q w := by
  obtain ⟨a,d,c,k⟩ := h.here
  obtain ⟨other,t⟩ := g.at_groups d
  refine ⟨a,d,fun v => p.block (c v) (other v),?_⟩
  intro i j e
  exact (p.origin e).elim (fun old => k old) (fun other => t other)

theorem alignment (I : Instance V) (H : Pairs V)
    (cell : ∀ ⦃i j⦄, q.rep i = q.rep j → (finish I H pre).name i = (finish I H pre).name j)
    (internal : ∀ ⦃i j⦄, (graph pre).edge i j → q.rep i = q.rep j)
    (post : List (Frame V)) :
    Aligned I H q (finish I H (pre ++ post)) := by
  have grouped : Groups H q (finish I H pre) := by
    refine ⟨⟨cell,fun e m => Wood.scan_unites I _ (Virtual.covers I m)⟩,?_⟩
    intro c r i j eq
    refine Wood.monochrome (valid I H pre) _ ?_ eq
    intro x y e
    rcases Wood.origins e with old | link
    · rcases initial_edge old with m | m
      · exact r.2 _ m
      exact (r.2 _ m).symm
    exact r.1 (internal link)
  refine ⟨finish I H pre,grouped,persists I H pre post,?_⟩
  intro i j e distinct cross same
  rw [extend] at e
  rcases Wood.origins (skipped same e) with virt | link
  · exact distinct ((seed_valid I H).internal virt)
  exact cross (internal link)

theorem added (p : History I A lam pre q) (H : Pairs V)
    (small : ∀ ⦃i j⦄, (graph fs).edge i j → q.rep i = q.rep j) :
    Aligned I H q (finish I H (fs ++ pre ++ post)) := by
  apply alignment
  · intro i j e
    refine Wood.monochrome (from_history p) _ ?_ e
    intro u v edge
    unfold finish
    have eq : links (fs ++ pre) = links fs ++ links pre := List.filterMap_append
    rw [eq]
    rcases edge with m | m
    · exact Wood.scan_covers _ _ (List.mem_append.mpr (.inr m))
    exact (Wood.scan_covers _ _ (List.mem_append.mpr (.inr m))).symm
  intro i j e
  have either : (graph fs).edge i j ∨ (graph pre).edge i j := by
    simp only [graph,links,List.filterMap_append,List.mem_append] at e ⊢
    grind
  exact either.elim (fun e => small e) (fun e => p.internal_edge e)


end Mix

end Orienteering.Growth.Completion
