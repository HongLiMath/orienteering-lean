import Orienteering.MarkedPlan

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


def Plan.entry (b : Plan V) (I : Instance V) (fs : List (Frame V)) (xs : List V) :=
  b.offer I xs (real I b.H fs xs)

def Plan.entries (b : Plan V) (I : Instance V) (fs : List (Frame V)) (ys vs : List V) :=
  (Wood.views ys vs).map fun z => b.entry I fs z.1

theorem Plan.entries_size (b : Plan V) (I : Instance V) (fs : List (Frame V)) (ys vs : List V) :
    (b.entries I fs ys vs).length = vs.length ∧
    ∀ e ∈ b.entries I fs ys vs, e.credit ≤ value I (e.emit ++ [b.y]) ∧
      e.emit.length ≤ 2*(b.H.length + (b.H.length+fs.length)*(b.n+2) + 2*b.gaps.length)+1 := by
  refine ⟨by rw [Plan.entries,List.length_map,Wood.views_size],?_⟩
  intro e m
  obtain ⟨⟨ls,v⟩,_,rfl⟩ := List.mem_map.mp m
  refine ⟨b.valid I _ _,Nat.le_trans (b.size I ls (real I b.H fs ls)) ?_⟩
  have := Nat.mul_le_mul_right (b.n+2) (real_bound I b.H fs ls)
  omega

noncomputable def extra (b : Plan V) (I : Instance V) (fs : List (Frame V))
    (rows : V → List (Atom V)) (zs anchors : List V) (W : Rat)
    (L R : Discount.Gap.Slot V → Rat) (err : Rat) :=
  surcharge I rows fs b.x b.y zs + b.change I W L R - 4*prices fs (unit b.H anchors) +
    4*((I.vertices.length : Rat)*err)

theorem entry_bound (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (suit : Suitable I A b β W L R) (span : ∀ u, s.rep u = s.rep b.x)
    (paths : Anchored I A b.H anchors)
    (allocation : Allocation I T (vertices b.x b.y zs) rows μ err)
    (trace : Blocks T (finish I b.H fs).graph full M)
    (mid : During I A b.H fs xs v)
    (pt : Point T (finish I b.H fs).graph (finish I b.H fs).graph M (members xs) S v) :
    (b.entry I fs xs).credit = rewardSet I (members xs) ∧
    (b.entry I fs xs).cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
      4*μ*(rewardSet I (rest (members xs) (one v)) - reward I b.x b.y zs) +
      extra b I fs rows zs anchors W L R err := by
  have supports : Discount.Gap.Spans (finish I b.H fs).graph xs
      (b.H ++ real I b.H fs xs) :=
    ⟨mid.pres _ (tree hist b.H span).spanning,fun _ a _ c e => Discount.Window.all_edges a c e⟩
  obtain ⟨credit,le⟩ := suit.price mid.pins supports
  have bill := marked_comparison hist l mid suit.fixed span paths b.y zs allocation trace pt
  refine ⟨credit,?_⟩
  unfold Plan.entry extra
  grind

theorem bridge (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (suit : Suitable I A b β W L R) (span : ∀ u, s.rep u = s.rep b.x)
    (paths : Anchored I A b.H anchors)
    (allocation : Allocation I T (vertices b.x b.y zs) rows μ err)
    (trace : Blocks T (finish I b.H fs).graph full (members ys))
    (ord : Wood.Order (Charged T (finish I b.H fs).graph (finish I b.H fs).graph (members ys))
      (members ys) Z vs)
    (mid : ∀ xs v, (members xs,v) ∈ Wood.states (members ys) vs → During I A b.H fs xs v)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : b.entries I fs ys vs ⊆ slot.menu) :
    Bridge slot (4*μ) (extra b I fs rows zs anchors W L R err)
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
  obtain ⟨k,le⟩ := entry_bound hist l suit span paths allocation trace (mid xs w mem) pt
  refine ⟨b.entry I fs xs,items (List.mem_map.mpr ⟨_,m,rfl⟩),by rw [k]; exact Rat.le_refl,?_⟩
  rw [target,base]
  exact le

end Orienteering.Growth.Completion
