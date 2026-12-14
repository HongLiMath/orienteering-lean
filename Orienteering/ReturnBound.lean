import Orienteering.ReturnRules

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


/-- B controls the last time for which an edge may still be charged.
A smaller subtree C only needs to contain the comparison walk and H. -/
structure Context (I : Instance V) (A : V → Bool) (b : Plan V)
    (fs : List (Frame V)) (s q : State V) (J : Region V → Prop) (B : Region V)
    (t ε : Rat) (anchors zs : List V) (β W : Rat) (L R : Discount.Gap.Slot V → Rat) : Prop where
  span : ∀ v, s.rep v = s.rep b.x
  incl : ∀ z, A z = true → z ∈ route b.x b.y zs
  paths : Anchored I A b.H anchors
  suit : Priced I A b β W L R
  clock : Clock fs q t
  merged : Merged q b.H
  cut : Truncation J (enlarge A q (vertices b.x b.y zs)) B
  loss : prices fs (weightOf (Param.lost J)) ≤ ε

structure Inside (b : Plan V) (fs : List (Frame V)) (s : State V) (zs : List V)
    (B C : Region V) : Prop where
  block : Block fs s C
  holds : Prune.Sub (vertices b.x b.y zs) C
  used : Prune.Sub (onPath b.H) C
  sub : Prune.Sub C B

omit [DecidableEq V] in
theorem Inside.root (k : Inside b fs s zs B C) : C b.x := k.holds (.head _)

variable (a₀ : Allowed I A lam μ err fs s us (vertices b.x b.y zs) ps)
  (c₀ : Context I A b fs s q J B t ε anchors zs β W L R)


include c₀ in
theorem Allowed.compatible (k : Inside b fs s zs B C) :
    Compatible (a₀.hierarchy b.H) (finish I b.H fs).graph C := by
  intro D E r d sub
  exact intersection I (tree a₀.hist b.H c₀.span) (contains a₀.hist k.block k.used)
    (untouched a₀.hist d (fun ⟨u,m,e⟩ => r.2 ⟨u,m,sub e⟩))

include c₀ in
theorem Allowed.entry (k : Inside b fs s zs B C)
    (trace : Blocks (a₀.hierarchy b.H) (finish I b.H fs).graph C M)
    (mid : Pending I A b.H fs xs v b.x)
    (pt : Point (a₀.hierarchy b.H) (finish I b.H fs).graph (finish I b.H fs).graph
      M (members xs) S v) :
    (b.entry I fs xs).credit = rewardSet I (members xs) ∧
    (b.entry I fs xs).cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
      4*μ*(rewardSet I (rest (members xs) (one v)) - reward I b.x b.y zs) +
      bill b I fs us zs anchors W L R err ε t := by
  have root := c₀.suit.fixed
  have supports : Discount.Gap.Spans (finish I b.H fs).graph xs
      (b.H ++ real I b.H fs xs) :=
    ⟨mid.pres _ (tree a₀.hist b.H c₀.span).spanning,fun _ a _ c e => Discount.Window.all_edges a c e⟩
  obtain ⟨credit,le⟩ := c₀.suit.price mid.pins supports
  have safe := a₀.fixed b.H root
  have dual := (a₀.ledger.comparison a₀.hist b.x b.y zs (List.nil_sublist _)).spec.1
  have on : OnTime A b.H q b.x := ⟨b.x,.inl root,rfl⟩
  have deg := integral (X := vertices b.x b.y zs) a₀.hist a₀.ledger root c₀.span c₀.paths c₀.incl c₀.merged c₀.cut
    ((pt.retained.trans trace.sub).trans k.sub) mid on pt.live (safe pt.rule) c₀.clock
  have pay := local_payment (a₀.allocation b.H) k.block k.holds
    (.head _) safe trace pt
  have loss := c₀.loss
  refine ⟨credit,?_⟩
  unfold Plan.entry bill
  rw [Strip.actual,Rat.mul_assoc 4 μ]
  grind


end Return

end Restricted

end Orienteering.Growth.Completion
