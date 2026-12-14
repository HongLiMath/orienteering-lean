import Orienteering.JointIntegral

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

namespace Joint
open Classical Virtual
noncomputable section
variable {H' K : Pairs V} {ls ms vs' : List V} {δ : Rat}
  {h : History I A lam fs s} {P : Region V → Prop}

def bill (b : Plan V) (I : Instance V) (fs : List (Frame V)) (rows : V → List (Atom V))
    (zs : List V) (P : Region V → Prop) (W : Rat) (L R : Discount.Gap.Slot V → Rat) (err ε t : Rat) :=
  2*prices fs (across b.x b.y) - 2*slack I.d (I.vertices.flatMap rows) b.x b.y zs +
    b.change I W L R - 4*prices fs (amount P) + 4*((I.vertices.length : Rat)*err) +
    4*ε + 6*t

theorem entry (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (suit : Priced I A b β W L R) (span : ∀ u, s.rep u = s.rep b.x)
    (paths : Claim I A b.H P) (on : OnTime A b.H q u)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (dom : Domain A q b.H (vertices b.x b.y zs) C)
    (cut : Truncation J (enlarge A q (vertices b.x b.y zs)) B)
    (sub : Prune.Sub C B) (cl : Clock fs q t)
    (loss : prices fs (weightOf (Param.lost J)) ≤ ε)
    (bl : T.block C) (safe : Safe T b.x)
    (allocation : Allocation I T (vertices b.x b.y zs) rows μ err)
    (trace : Blocks T (finish I b.H fs).graph C M)
    (mid : Pending I A b.H fs xs v u)
    (pt : Point T (finish I b.H fs).graph (finish I b.H fs).graph M (members xs) S v) :
    (b.entry I fs xs).credit = rewardSet I (members xs) ∧
    (b.entry I fs xs).cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
      4*μ*(rewardSet I (rest (members xs) (one v)) - reward I b.x b.y zs) +
      bill b I fs rows zs P W L R err ε t := by
  have supports : Discount.Gap.Spans (finish I b.H fs).graph xs
      (b.H ++ real I b.H fs xs) :=
    ⟨mid.pres _ (tree hist b.H span).spanning,fun _ a _ c e => Discount.Window.all_edges a c e⟩
  obtain ⟨credit,le⟩ := suit.price mid.pins supports
  have charge := comparison hist l suit.fixed span paths incl dom cut sub cl mid on allocation bl safe trace pt
  refine ⟨credit,?_⟩
  unfold Plan.entry bill
  grind

theorem bridge (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (suit : Priced I A b β W L R) (span : ∀ u, s.rep u = s.rep b.x)
    (paths : Claim I A b.H P) (on : OnTime A b.H q u)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (dom : Domain A q b.H (vertices b.x b.y zs) C)
    (cut : Truncation J (enlarge A q (vertices b.x b.y zs)) B)
    (sub : Prune.Sub C B) (cl : Clock fs q t)
    (loss : prices fs (weightOf (Param.lost J)) ≤ ε)
    (bl : T.block C) (safe : Safe T b.x)
    (allocation : Allocation I T (vertices b.x b.y zs) rows μ err)
    (cb : Block fs s C)
    (trace : Blocks T (finish I b.H fs).graph C (members ys))
    (ord : Wood.Order (Charged T (finish I b.H fs).graph (finish I b.H fs).graph (members ys))
      (members ys) Z vs)
    (mid : ∀ xs v, (members xs,v) ∈ Wood.states (members ys) vs → Pending I A b.H fs xs v u)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : b.entries I fs ys vs ⊆ slot.menu) :
    Bridge slot (4*μ) (bill b I fs rows zs P W L R err ε t)
      (rewardSet I Z) (value I ys) := by
  rw [Strip.same_value]
  apply trace_bridge ord.trace
  rintro ⟨F,v⟩ mem
  obtain ⟨_,_,S,pt⟩ := ord.stage (f := finish I b.H fs)
    (trace.connected (conn hist dom cb)) mem
  have found := mem
  rw [← Wood.views_eq] at found
  obtain ⟨⟨xs,w⟩,m,eq⟩ := List.mem_map.mp found
  cases eq
  obtain ⟨k,le⟩ := entry hist l suit span paths on incl dom cut sub cl loss bl safe allocation trace (mid xs w mem) pt
  refine ⟨b.entry I fs xs,items (List.mem_map.mpr ⟨_,m,rfl⟩),by rw [k]; exact Rat.le_refl,?_⟩
  rw [target,base]
  exact le

end
end Joint

end Restricted

end Orienteering.Growth.Completion
