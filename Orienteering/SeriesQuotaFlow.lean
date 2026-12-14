import Orienteering.SeriesSolve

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

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

variable {cash : Rat}

variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)


def referenceCost (I : Instance V) (A : V → Bool) (l η limit : Rat) (d : Layout V)
    (p₀ : Nat) (walks : Group V → Pairs V) :=
  let fs := (run I A l).periods
  objective (metric I) (increments fs) 1 (d.groups.flatMap walks) +
    Batch.missed I fs d.groups walks + precision I d.groups η limit p₀

include c in
theorem Data.bound :
    total (pricesAt I A l r η p₀ walks) d₀.groups ≤ referenceCost I A l η limit d₀ p₀ walks :=
  quote_sum c.grid c.pp c.sep walks

include c in
theorem Data.bridge (amount : total (pricesAt I A l r η p₀ walks) d₀.groups ≤ cash)
    (lo : Ledger I A l (run I A l).periods (run I A l).last us)
    (hi : Ledger I A r (run I A r).periods (run I A r).last ws)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (listed : p ∈ blockList I (run I A l).periods (run I A l).last)
    (left : minimalAt I A b l t zs (inBlock I p)) (right : minimalAt I A b r t zs ys)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : candidates I A b l r η limit m n p₀ d₀ ⊆ slot.menu) :
    let H := runPaths I A l limit n p₀ d₀
    let H' := runPaths I A r limit n p₀ d₀
    Bridge slot (4*l) (estimate b I A l r η t us ws zs L R d₀ cash α κ H'.length)
      (atPlan I A b l p H) (ordinaryAt I A (reroute b H') r ys) := by
  let H' := runPaths I A r limit n p₀ d₀
  obtain ⟨_,d,steps⟩ := c.construct
  have ok := d.ready c.ready
  have a : Pair I A (reroute b H') l r η limit t m js us ws anchors zs β (d₀.width I b.a) L R :=
    ⟨c.grid,lo,hi,c.pos,ok.merged,ok.paths,ok.suit.priced,incl⟩
  have f := c.account amount
  exact Series.bridge a (steps.map id fun _ _ m u => ⟨m,f.change u us ws zs H'.length⟩)
    (f.fixed d us ws zs α) listed left right target base items

/- The list is shared by all comparison paths and all targets.
The excess in this local inequality is measured relative to the
projection, so these base terms telescope over adjacent intervals. -/
include c in
theorem flow_quota :
    let H := runPaths I A l limit n p₀ d₀
    let H' := runPaths I A r limit n p₀ d₀
    let ms := runChanges I A b.x l r limit n p₀ d₀
    let out := candidates I A b l r η limit m n p₀ d₀
    out.length ≤ ms.length*cap I.vertices.length + tableBound I.vertices.length H'.length m ∧
    ∃ us ws,
      Ledger I A l (run I A l).periods (run I A l).last us ∧
      Ledger I A r (run I A r).periods (run I A r).last ws ∧
      ∀ zs, (∀ z, A z = true → z ∈ route b.x b.y zs) →
        ∃ xs ys, minimalAt I A b l t zs xs ∧ minimalAt I A b r t zs ys ∧
          ∀ q, ordinaryAt I A (reroute b H) l xs < q → q ≤ ordinaryAt I A (reroute b H') r ys →
            ∃ e ∈ out, q ≤ e.credit ∧ e.credit ≤ value I (e.emit ++ [b.y]) ∧
              e.cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
                4*l*(q - reward I b.x b.y zs) + estimate b I A l r η t us ws zs L R d₀
                  (referenceCost I A l η limit d₀ p₀ walks) α κ H'.length := by
  let H' := runPaths I A r limit n p₀ d₀
  let ms := runChanges I A b.x l r limit n p₀ d₀
  obtain ⟨low,ord,high⟩ := c.grid.sides
  have results := menu_size I A b low ord η m ms H'
  have f := (record I A low).1
  have g := (record I A high).1
  obtain ⟨us,u⟩ := f.ledger
  obtain ⟨ws,w⟩ := g.ledger
  refine ⟨results.1,us,ws,u,w,?_⟩
  intro zs incl
  have fixed := c.grid.fixed
  obtain ⟨p,mem,start⟩ := selected f (Growth.connected I low fixed) fixed
    (sample I A l t) (vertices b.x b.y zs)
  obtain ⟨p',_,stop⟩ := selected g (Growth.connected I high fixed) fixed
    (sample I A r t) (vertices b.x b.y zs)
  refine ⟨_,_,start,stop,?_⟩
  let empty : DP.Arc V := ⟨b.i,b.j,[],0,0,0⟩
  let slot : DP.Slot V := ⟨reward I b.x b.y zs,
    2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)),empty,empty,menu I A b l r η m ms H'⟩
  have br := c.bridge (slot := slot) c.bound u w incl mem start stop rfl rfl (fun _ e => e)
  intro q below above
  obtain ⟨e,me,credit,cost⟩ := br.cross (Rat.mul_nonneg (by decide) low) below above
  exact ⟨e,me,credit,results.2 e me,cost⟩


end Series

end Restricted

end Orienteering.Growth.Completion
