import Orienteering.SeriesStage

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


variable {ms : Moves V}

theorem bridge (a : Pair I A (reroute b H') l r η limit t m js us ws anchors zs β W L R)
    (d : Through (Paid I A b l t us anchors zs β W L R τ) ms H H')
    (bound : Return.budget I A (reroute b H') l r η t us ws anchors zs W L R ≤ τ)
    (listed : p ∈ blockList I (run I A l).periods (run I A l).last)
    (left : minimalAt I A b l t zs (inBlock I p)) (right : minimalAt I A b r t zs ys)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : menu I A b l r η m ms H' ⊆ slot.menu) :
    Bridge slot (4*l) τ (atPlan I A b l p H) (ordinaryAt I A (reroute b H') r ys) := by
  have stage : Stage I A b l t us zs p ms slot :=
    ⟨a.grid.sides.1,a.pos,a.lo,a.incl,listed,left,target,base,
      fun _ e => items (List.mem_append.mpr (.inl e))⟩
  have last := a.bridge left right target base (fun _ e => items (List.mem_append.mpr (.inr e)))
  exact (stage.bridge d).1.append
    (raise_price last (fun _ e => e) rfl (Rat.add_le_add_left.mpr bound))

/-- One menu covers changes of the prescribed paths as well as the
change of multiplier. All intermediate paths are charged at the left
record. The same upper bound is used on all changes, without summing it. -/
theorem moving_quota (a : Mix.Grid I A b.x l r η limit m js) (pos : 0 ≤ t)
    (ready : Ready I A b (sample I A l t) anchors β W L R H') (H : Pairs V) (ms : Moves V) :
    let out := menu I A b l r η m ms H'
    out.length ≤ ms.length*cap I.vertices.length + tableBound I.vertices.length H'.length m ∧
    ∃ us ws,
      Ledger I A l (run I A l).periods (run I A l).last us ∧
      Ledger I A r (run I A r).periods (run I A r).last ws ∧
      ∀ zs, (∀ z, A z = true → z ∈ route b.x b.y zs) →
        ∃ xs ys, minimalAt I A b l t zs xs ∧ minimalAt I A b r t zs ys ∧
        ∀ τ, Through (Paid I A b l t us anchors zs β W L R τ) ms H H' →
          Return.budget I A (reroute b H') l r η t us ws anchors zs W L R ≤ τ →
          ∀ q, ordinaryAt I A (reroute b H) l xs < q → q ≤ ordinaryAt I A (reroute b H') r ys →
            ∃ e ∈ out, q ≤ e.credit ∧ e.credit ≤ value I (e.emit ++ [b.y]) ∧
              e.cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
                4*l*(q - reward I b.x b.y zs) + τ := by
  obtain ⟨lo,ord,hi⟩ := a.sides
  have f := (record I A lo).1
  have g := (record I A hi).1
  obtain ⟨us,u⟩ := f.ledger
  obtain ⟨ws,w⟩ := g.ledger
  have results := menu_size I A b lo ord η m ms H'
  refine ⟨results.1,us,ws,u,w,?_⟩
  intro zs incl
  have h : Pair I A (reroute b H') l r η limit t m js us ws anchors zs β W L R :=
    ⟨a,u,w,pos,ready.merged,ready.paths,ready.suit.priced,incl⟩
  have fixed : A b.x = true := ready.suit.fixed
  obtain ⟨p,mem,start⟩ := selected f (Growth.connected I lo fixed) fixed
    (sample I A l t) (vertices b.x b.y zs)
  obtain ⟨p',_,stop⟩ := selected g (Growth.connected I hi fixed) fixed
    (sample I A r t) (vertices b.x b.y zs)
  refine ⟨_,_,start,stop,?_⟩
  let empty : DP.Arc V := ⟨b.i,b.j,[],0,0,0⟩
  let slot : DP.Slot V := ⟨reward I b.x b.y zs,
    2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)),empty,empty,
      menu I A b l r η m ms H'⟩
  intro τ d bound q low high
  have br := bridge (slot := slot) h d bound mem start stop rfl rfl (fun _ e => e)
  obtain ⟨e,me,credit,cost⟩ := br.cross (Rat.mul_nonneg (by decide) lo) low high
  exact ⟨e,me,credit,results.2 e me,cost⟩


end Series

end Restricted

end Orienteering.Growth.Completion
