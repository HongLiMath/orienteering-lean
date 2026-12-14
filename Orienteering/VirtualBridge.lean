import Orienteering.VirtualPrice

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

namespace Virtual
variable {H' : Pairs V} {u : V} {X : Region V} {c δ δ' a d e : Rat}

theorem pending_entry (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (suit : Suitable I A b β W L R) (span : ∀ u, s.rep u = s.rep b.x)
    (paths : Anchored I A b.H anchors) (early : Deadline A b.H fs u t)
    (allocation : Allocation I T (vertices b.x b.y zs) rows μ err)
    (trace : Blocks T (finish I b.H fs).graph full M)
    (mid : Pending I A b.H fs xs v u)
    (pt : Point T (finish I b.H fs).graph (finish I b.H fs).graph M (members xs) S v) :
    (b.entry I fs xs).credit = rewardSet I (members xs) ∧
    (b.entry I fs xs).cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
      4*μ*(rewardSet I (rest (members xs) (one v)) - reward I b.x b.y zs) +
      extra b I fs rows zs anchors W L R err + 2*t := by
  have supports : Discount.Gap.Spans (finish I b.H fs).graph xs
      (b.H ++ real I b.H fs xs) :=
    ⟨mid.pres _ (tree hist b.H span).spanning,fun _ a _ c e => Discount.Window.all_edges a c e⟩
  obtain ⟨credit,le⟩ := suit.price mid.pins supports
  have bill := pending_comparison hist l mid early suit.fixed span paths b.y zs allocation trace pt
  refine ⟨credit,?_⟩
  unfold Plan.entry extra
  grind

theorem pending_bridge (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (suit : Suitable I A b β W L R) (span : ∀ u, s.rep u = s.rep b.x)
    (paths : Anchored I A b.H anchors) (early : Deadline A b.H fs u t)
    (allocation : Allocation I T (vertices b.x b.y zs) rows μ err)
    (trace : Blocks T (finish I b.H fs).graph full (members ys))
    (ord : Wood.Order (Charged T (finish I b.H fs).graph (finish I b.H fs).graph (members ys))
      (members ys) Z vs)
    (mid : ∀ xs v, (members xs,v) ∈ Wood.states (members ys) vs → Pending I A b.H fs xs v u)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : b.entries I fs ys vs ⊆ slot.menu) :
    Bridge slot (4*μ) (extra b I fs rows zs anchors W L R err + 2*t)
      (rewardSet I Z) (value I ys) := by
  rw [Strip.same_value]
  apply trace_bridge ord.trace
  rintro ⟨F,v⟩ mem
  obtain ⟨_,_,S,pt⟩ := ord.stage (f := finish I b.H fs)
    (trace.connected (tree hist b.H span).spanning) mem
  have found := mem
  rw [← Wood.views_eq] at found
  obtain ⟨⟨xs,w⟩,m,eq⟩ := List.mem_map.mp found
  cases eq
  obtain ⟨k,le⟩ := pending_entry hist l suit span paths early allocation trace (mid xs w mem) pt
  refine ⟨b.entry I fs xs,items (List.mem_map.mpr ⟨_,m,rfl⟩),by rw [k]; exact Rat.le_refl,?_⟩
  rw [target,base]
  grind


omit [DecidableEq V] in
theorem join_bridges (h : Bridge slot c δ a d) (k : Bridge slot c δ d e) :
    Bridge slot c δ a e := by
  induction h with
  | stop => exact k
  | decrease l _ ih => exact .decrease l (ih k)
  | jump z m l p _ ih => exact .jump z m l p (ih k)

omit [DecidableEq V] in
theorem raise (h : Bridge slot c δ a d) (le : δ ≤ δ') :
    Bridge slot c δ' a d := by
  induction h with
  | stop => exact .stop _
  | decrease l _ ih => exact .decrease l ih
  | jump z m l p _ ih => exact .jump z m l (by grind) ih

theorem pending (h : History I A lam fs s) (span : ∀ j, s.rep j = s.rep x)
    (tr : Blocks (protect (guarded h.hierarchy H) u) (finish I H fs).graph full M)
    (ord : Wood.Order (Charged (protect (guarded h.hierarchy H) u) (finish I H fs).graph
        (finish I H fs).graph M) M Z vs)
    (done : Blocks (guarded h.hierarchy H) (finish I H fs).graph full Z)
    (mem : (members xs,v) ∈ Wood.states M vs) : Pending I A H fs xs v u := by
  obtain ⟨_,sub,S,pt⟩ := ord.stage (f := finish I H fs)
    (tr.connected (tree h H span).spanning) mem
  refine ⟨fun _ a => sub (done.root (fun _ r => h.safe a r.1) trivial),
    fun _ a => sub (done.root (fun _ r d => r.2 ⟨_,a,d⟩) trivial),
    fun D c => (preserve ord mem).2 D (tr.connected c),?_⟩
  intro D rule no leaf
  by_cases inside : D u
  · exact .inr inside
  exact .inl (pt.allMarks ⟨⟨rule,no⟩,inside⟩ leaf)

omit [DecidableEq V] in
theorem protected_allocation (alloc : Allocation I T X rows μ err) (u : V) :
    Allocation I (protect T u) X rows μ err :=
  ⟨alloc.error,alloc.owner,alloc.cap,fun _ r => alloc.rule r.1⟩


end Virtual

end Orienteering.Growth.Completion
