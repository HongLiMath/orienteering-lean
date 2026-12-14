import Orienteering.ReturnBridge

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


/-- With a fixed choice of prescribed paths, cover every reward jump
between the ordinary solutions on the actual minimal endpoint blocks.
The mask, the walks in the menu and their declared credits are computed
without the comparison path or the quota. -/
theorem fixed_paths (a : Mix.Grid I A b.x l r η limit m js)
    (pos : 0 ≤ t) (merged : Merged (sample I A l t) b.H)
    (suit : Suitable I A b β W L R) (paths : Anchored I A b.H anchors) :
    let menu := table I A b l r η m
    menu.length ≤ tableBound I.vertices.length b.H.length m ∧
    ∃ us ws,
      Ledger I A l (run I A l).periods (run I A l).last us ∧
      Ledger I A r (run I A r).periods (run I A r).last ws ∧
      ∀ zs, (∀ z, A z = true → z ∈ route b.x b.y zs) →
        ∃ xs ys, minimalAt I A b l t zs xs ∧ minimalAt I A b r t zs ys ∧
        ∀ q, ordinaryAt I A b l xs < q → q ≤ ordinaryAt I A b r ys →
          ∃ e ∈ menu, q ≤ e.credit ∧ e.credit ≤ value I (e.emit ++ [b.y]) ∧
            e.cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
              4*l*(q - reward I b.x b.y zs) + budget I A b l r η t us ws anchors zs W L R := by
  obtain ⟨lo,ord,hi⟩ := a.sides
  have f := (record I A lo).1
  have g := (record I A hi).1
  obtain ⟨us,u⟩ := f.ledger
  obtain ⟨ws,w⟩ := g.ledger
  have results := table_size I A b lo ord η m
  refine ⟨results.1,us,ws,u,w,?_⟩
  intro zs incl
  have h : Pair I A b l r η limit t m js us ws anchors zs β W L R :=
    ⟨a,u,w,pos,merged,paths,suit.priced,incl⟩
  obtain ⟨p,_,start⟩ := selected f (Growth.connected I lo suit.fixed) suit.fixed
    (sample I A l t) (vertices b.x b.y zs)
  obtain ⟨r₁,_,stop⟩ := selected g (Growth.connected I hi suit.fixed) suit.fixed
    (sample I A r t) (vertices b.x b.y zs)
  refine ⟨_,_,start,stop,?_⟩
  let empty : DP.Arc V := ⟨b.i,b.j,[],0,0,0⟩
  let slot : DP.Slot V := ⟨reward I b.x b.y zs,
    2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)),empty,empty,table I A b l r η m⟩
  have br := h.bridge (slot := slot) start stop rfl rfl (fun _ e => e)
  intro q low high
  obtain ⟨e,me,credit,cost⟩ := br.cross (Rat.mul_nonneg (by decide) lo) low high
  exact ⟨e,me,credit,results.2 e me,cost⟩


end Return

end Restricted

end Orienteering.Growth.Completion
